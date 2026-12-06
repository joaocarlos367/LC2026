#!/usr/bin/env python
# coding: utf-8

# ## 1. CFA do programa

# In[1]:


import z3
from pysmt.shortcuts import *
from pysmt.typing import BOOL, BVType, FunctionType

from IPython.display import Markdown, display


# In[2]:


def criar_cfa_int(w, mostrar=False):
    int_t = INT
    M = Int(1 << w)

    suf = f"_int{w}"
    B, n, r, s, t = [Symbol(v + suf, int_t) for v in ('B', 'n', 'r', 's', 't')]
    B_p, n_p, r_p, s_p, t_p = [Symbol(v + suf, int_t) for v in ('B_p', 'n_p', 'r_p', 's_p', 't_p')]

    # Locais
    locais = ['L0', 'L1', 'L2', 'L3', 'L4', 'L5', 'L6', 'L7', 'L_stop', 'L_error']
    loc_c = Symbol('loc_c', BVType(4))
    loc_p = Symbol('loc_p', BVType(4))
    loc_id = {name: BV(i, 4) for i, name in enumerate(locais)}

    atual = lambda name: Equals(loc_c, loc_id[name])
    prox  = lambda name: Equals(loc_p, loc_id[name])

    # Guardas principais
    guarda_assume = And(GE(n, Int(0)), LT(n, B))
    guarda_ciclo  = LE(s, n)
    guarda_saida  = GT(s, n)
    guarda_assert = And(
        LE(Times(r, r), n),
        LT(n, Times(Plus(r, Int(1)), Plus(r, Int(1))))
    )

    no_overflow = LT(Plus(s, t), M)
    overflow    = GE(Plus(s, t), M)

    # Relação de transição do CFA
    transicoes = {
        ('L0', 'L1'):      And(atual('L0'), prox('L1'), Equals(r, r_p), Equals(s, s_p), Equals(t, t_p)),
        ('L1', 'L2'):      And(atual('L1'), prox('L2'), guarda_assume, Equals(n_p, n), Equals(r, r_p), Equals(s, s_p), Equals(t, t_p)),
        ('L2', 'L3'):      And(atual('L2'), prox('L3'), Equals(n_p, n), Equals(r_p, Int(0)), Equals(s_p, Int(1)), Equals(t_p, Int(1))),
        ('L3', 'L4'):      And(atual('L3'), prox('L4'), guarda_ciclo, Equals(n_p, n), Equals(r, r_p), Equals(s, s_p), Equals(t, t_p)),
        ('L3', 'L6'):      And(atual('L3'), prox('L6'), guarda_saida, Equals(n_p, n), Equals(r, r_p), Equals(s, s_p), Equals(t, t_p)),
        ('L4', 'L5'):      And(atual('L4'), prox('L5'), Equals(n_p, n), Equals(r_p, Plus(r, Int(1))), Equals(s_p, s), Equals(t_p, Plus(t, Int(2)))),
        ('L5', 'L3'):      And(atual('L5'), prox('L3'), no_overflow, Equals(n_p, n), Equals(r_p, r), Equals(s_p, Plus(s, t)), Equals(t_p, t)),
        ('L5', 'L_error'): And(atual('L5'), prox('L_error'), overflow, Equals(n_p, n), Equals(r_p, r), Equals(s_p, Plus(s, t)), Equals(t_p, t)),
        ('L6', 'L7'):      And(atual('L6'), prox('L7'), Equals(n_p, n), Equals(r_p, r), Equals(s_p, s), Equals(t_p, t)),
        ('L7', 'L_stop'):  And(atual('L7'), prox('L_stop'), guarda_assert, Equals(n_p, n), Equals(r_p, r), Equals(s_p, s), Equals(t_p, t)),
        ('L7', 'L_error'): And(atual('L7'), prox('L_error'), Not(guarda_assert), Equals(n_p, n), Equals(r_p, r), Equals(s_p, s), Equals(t_p, t))
    }

    if mostrar:
        linhas = "\n".join(f"    {u} --> {v}" for u, v in transicoes)
        display(Markdown(f"```mermaid\ngraph TD\n{linhas}\n```"))

    return {
        "tipo": int_t,
        "transicoes": transicoes,
        "locais": locais,
        "loc_id": loc_id,
        "vars_c": [B, n, r, s, t],
        "vars_p": [B_p, n_p, r_p, s_p, t_p],
        "loc_c": loc_c,
        "loc_p": loc_p,
        "guardas": {
            "assume": guarda_assume,
            "ciclo": guarda_ciclo,
            "saida": guarda_saida,
            "assert": guarda_assert,
            "no_overflow": no_overflow,
            "overflow": overflow
        },
        "const": lambda val: Int(val),
        "add": Plus
    }


# In[3]:


def criar_cfa_bv(w, mostrar=False):
    bv_t = BVType(w)
    U_val = (1 << w) - 1

    suf = f"_bv{w}"
    B, n, r, s, t = [Symbol(v + suf, bv_t) for v in ('B', 'n', 'r', 's', 't')]
    B_p, n_p, r_p, s_p, t_p = [Symbol(v + suf, bv_t) for v in ('B_p', 'n_p', 'r_p', 's_p', 't_p')]
    U_ext = BV(U_val, w + 1)

    # locais
    locais = ['L0', 'L1', 'L2', 'L3', 'L4', 'L5', 'L6', 'L7', 'L_stop', 'L_error']
    loc_c = Symbol('loc_c', BVType(4))
    loc_p = Symbol('loc_p', BVType(4))
    loc_id = {name: BV(i, 4) for i, name in enumerate(locais)}

    # verifica se o nodo analisado (name) é o atual e proximo
    def atual(name):
        return Equals(loc_c, loc_id[name])

    def prox(name):
        return Equals(loc_p, loc_id[name])

    # Guardas principais
    guarda_assume = BVUGT(B, n)          # 0 <= n < B (em unsigned, 0 <= n é sempre verdade)
    guarda_ciclo  = BVULE(s, n)          # s <= n
    guarda_saida  = BVUGT(s, n)          # s > n

    n_w2 = BVZExt(n, w)
    r_w2 = BVZExt(r, w)
    r1_w2 = BVAdd(r_w2, BV(1, 2 * w))
    guarda_assert = And(                   # r^2 <= n < (r+1)^2
        BVULE(BVMul(r_w2, r_w2), n_w2),
        BVULT(n_w2, BVMul(r1_w2, r1_w2))
    )

    no_overflow   = BVULE(BVAdd(BVZExt(s, 1), BVZExt(t, 1)), U_ext) # s + t <= 2^w - 1
    overflow      = BVUGT(BVAdd(BVZExt(s, 1), BVZExt(t, 1)), U_ext)

    # Relação de transição do CFA
    transicoes = {
        # INPUT n
        ('L0', 'L1'):      And(atual('L0'), prox('L1'), Equals(r, r_p), Equals(s, s_p), Equals(t, t_p)),
        # assume 0 <= n < B
        ('L1', 'L2'):      And(atual('L1'), prox('L2'), guarda_assume, Equals(n_p, n), Equals(r, r_p), Equals(s, s_p), Equals(t, t_p)),
        # r, s, t = 0, 1, 1
        ('L2', 'L3'):      And(atual('L2'), prox('L3'), Equals(n_p, n), Equals(r_p, BV(0, w)), Equals(s_p, BV(1, w)), Equals(t_p, BV(1, w))),
        # while s <= n:
        ('L3', 'L4'):      And(atual('L3'), prox('L4'), guarda_ciclo, Equals(n_p, n), Equals(r, r_p), Equals(s, s_p), Equals(t, t_p)),
        # salta o while
        ('L3', 'L6'):      And(atual('L3'), prox('L6'), guarda_saida, Equals(n_p, n), Equals(r, r_p), Equals(s, s_p), Equals(t, t_p)),
        #     r, t = r + 1, t + 2
        ('L4', 'L5'):      And(atual('L4'), prox('L5'), Equals(n_p, n), Equals(r_p, BVAdd(r, BV(1, w))), Equals(s_p, s), Equals(t_p, BVAdd(t, BV(2, w)))),
        #     s = s + t (reinicia o ciclo - sem overflow)
        ('L5', 'L3'):      And(atual('L5'), prox('L3'), no_overflow, Equals(n_p, n), Equals(r_p, r), Equals(s_p, BVAdd(s, t)), Equals(t_p, t)),
        # s + t > 2^w - 1 (deu overflow)
        ('L5', 'L_error'): And(atual('L5'), prox('L_error'), overflow, Equals(n_p, n), Equals(r_p, r), Equals(s_p, BVAdd(s, t)), Equals(t_p, t)),
        # OUTPUT r
        ('L6', 'L7'):      And(atual('L6'), prox('L7'), Equals(n_p, n), Equals(r_p, r), Equals(s_p, s), Equals(t_p, t)),
        # assert r^2 <= n < (r+1)^2 - parou corretamente
        ('L7', 'L_stop'):  And(atual('L7'), prox('L_stop'), guarda_assert, Equals(n_p, n), Equals(r_p, r), Equals(s_p, s), Equals(t_p, t)),
        # r^2 > n ou n >= (r+1)^2
        ('L7', 'L_error'): And(atual('L7'), prox('L_error'), Not(guarda_assert), Equals(n_p, n), Equals(r_p, r), Equals(s_p, s), Equals(t_p, t))
    }

    if mostrar:
        linhas = "\n".join(f"    {u} --> {v}" for u, v in transicoes)
        display(Markdown(f"```mermaid\ngraph TD\n{linhas}\n```"))

    return {
        "tipo": bv_t,
        "transicoes": transicoes,
        "locais": locais,
        "loc_id": loc_id,
        "vars_c": [B, n, r, s, t],
        "vars_p": [B_p, n_p, r_p, s_p, t_p],
        "loc_c": loc_c,
        "loc_p": loc_p,
        "guardas": {
            "assume": guarda_assume,
            "ciclo": guarda_ciclo,
            "saida": guarda_saida,
            "assert": guarda_assert,
            "no_overflow": no_overflow,
            "overflow": overflow
        },
        "const": lambda val: BV(val, w),
        "add": BVAdd
    }


cfa_8 = criar_cfa_bv(8, mostrar=True)


# In[4]:


def criar_wp(cfa):
    t_var = cfa["tipo"]
    B, n, r, s, t = cfa["vars_c"]
    g = cfa["guardas"]
    const = cfa["const"]
    add = cfa["add"]

    # Transformador Weakest Pre-condition (wp) para todos os locais
    def wp_L0(Q1):
        n_novo = Symbol('n_novo', t_var)
        return ForAll([n_novo], substitute(Q1, {n: n_novo}))

    def wp_L1(Q2):
        return Implies(g["assume"], Q2)

    def wp_L2(Q3):
        return substitute(Q3, {r: const(0), s: const(1), t: const(1)})

    def wp_L3(Q4, Q6):
        return And(Implies(g["ciclo"], Q4), Implies(g["saida"], Q6))

    def wp_L4(Q5):
        return substitute(Q5, {r: add(r, const(1)), t: add(t, const(2))})

    def wp_L5(Q3, Q_err=FALSE()):
        return And(
            Implies(g["no_overflow"], substitute(Q3, {s: add(s, t)})),
            Implies(g["overflow"], Q_err)
        )

    def wp_L6(Q7):
        return Q7

    def wp_L7(Q_stop=TRUE(), Q_err=FALSE()):
        return And(
            Implies(g["assert"], Q_stop),
            Implies(Not(g["assert"]), Q_err)
        )

    def wp_stop():
        return TRUE()

    def wp_error():
        return FALSE()

    return {
        "L0": wp_L0, "L1": wp_L1, "L2": wp_L2, "L3": wp_L3,
        "L4": wp_L4, "L5": wp_L5, "L6": wp_L6, "L7": wp_L7,
        "L_stop": wp_stop, "L_error": wp_error
    }



# ## 2. Sistemas de CHCs e Spacer

# Para testarmos se o programa é seguro ou inseguro para um determinado valor de B, usamos CHCs. Para isso criamos um P para cada local do CFA que representa os estados q conseguem chegar a esse ponto. Depois definimos 3 regras; garantimos q no estado inicial se B == B_val ent P['L0'] é válido depois garantimos q se um estado chega ao local u e repeita a transicao v, mantendo B igual, ent tb chega a v e por fim exigimos q o estado de erro nunca é atingido. entregamos estas regras ao Z3: se devolver sat, encontrou invariantes que garantem que o erro é inalcançável (seguro); se devolver unsat, encontrou um caminho até ao erro, o que prova que é inseguro.

# In[5]:


def resolver_pos(cfa, B_val, tag):
    B, n, r, s, t = cfa["vars_c"]
    B_p, n_p, r_p, s_p, t_p = cfa["vars_p"]
    todas_vars = cfa["vars_c"] + cfa["vars_p"]

    loc_c = cfa["loc_c"]
    loc_p = cfa["loc_p"]
    loc_id = cfa["loc_id"]

    # Criar os predicados P_L0, P_L1, ...
    tipo_pred = FunctionType(BOOL, [cfa["tipo"]] * 5)
    P = {}
    for loc in cfa["locais"]:
        P[loc] = Symbol("P_" + loc + "_" + tag, tipo_pred)

    regras = []

    # 1. Estado inicial em L0
    cond_B = Equals(B, cfa["const"](B_val))
    regras.append(ForAll(cfa["vars_c"], Implies(cond_B, P['L0'](B, n, r, s, t))))

    # 2. Transições (forward)
    for (u, v), trans in cfa["transicoes"].items():
        T = substitute(trans, {loc_c: loc_id[u], loc_p: loc_id[v]})
        corpo = And(P[u](B, n, r, s, t), T, Equals(B_p, B))
        regras.append(ForAll(todas_vars, Implies(corpo, P[v](B_p, n_p, r_p, s_p, t_p))))

    # 3. L_error não pode ser atingido
    regras.append(ForAll(cfa["vars_c"], Implies(P['L_error'](B, n, r, s, t), FALSE())))

    # Resolver com o Spacer
    conv = Solver(name="z3").converter
    solver = z3.SolverFor("HORN")
    solver.set("timeout", 5000)
    for regra in regras:
        solver.add(conv.convert(regra))

    return solver.check()


# Aqui também criamos um predicado U para cada local do CFA só que aqui representa os estados inseguros que conseguem chegar ao erro. Depois definimos três regras: primeiro começamos por marcar todos os estados no local de erro (L_error) como pertencentes a U['L_error']; segundo andamos para trás, garantindo que se um estado em v leva ao erro e existe uma transição válida de u para v (mantendo o B igual), então o estado em u também leva ao erro; e por fim exigimos que nenhum estado inicial em L0 (com B == B_val) pertença a U['L0']. Assim, entregamos estas regras ao Z3: se devolver sat, o erro não consegue alcançar o início (seguro); se devolver unsat, existe um caminho do início até ao erro, o que prova que é inseguro.

# In[6]:


def resolver_pre(cfa, B_val, tag):
    B, n, r, s, t = cfa["vars_c"]
    B_p, n_p, r_p, s_p, t_p = cfa["vars_p"]
    todas_vars = cfa["vars_c"] + cfa["vars_p"]

    loc_c = cfa["loc_c"]
    loc_p = cfa["loc_p"]
    loc_id = cfa["loc_id"]

    # Criar os predicados U_L0, U_L1, ...
    tipo_pred = FunctionType(BOOL, [cfa["tipo"]] * 5)
    U = {}
    for loc in cfa["locais"]:
        U[loc] = Symbol("U_" + loc + "_" + tag, tipo_pred)

    regras = []

    # 1. Começar em L_error
    regras.append(ForAll(cfa["vars_c"], Implies(TRUE(), U['L_error'](B, n, r, s, t))))

    # 2. Transições ao contrário (backward)
    for (u, v), trans in cfa["transicoes"].items():
        T = substitute(trans, {loc_c: loc_id[u], loc_p: loc_id[v]})
        corpo = And(U[v](B_p, n_p, r_p, s_p, t_p), T, Equals(B_p, B))
        regras.append(ForAll(todas_vars, Implies(corpo, U[u](B, n, r, s, t))))
    
    # 3. Nenhum estado inicial em L0 chega ao erro
    cond_B = Equals(B, cfa["const"](B_val))
    regras.append(ForAll(cfa["vars_c"], Implies(And(cond_B, U['L0'](B, n, r, s, t)), FALSE())))

    # Resolver com o Spacer
    conv = Solver(name="z3").converter
    solver = z3.SolverFor("HORN")
    solver.set("timeout", 5000)
    for regra in regras:
        solver.add(conv.convert(regra))

    return solver.check()


# Destes resultados concluímos que, sempre que o Z3 termina dentro do tempo limite, ambas as abordagens concordam com a teoria. Nos inteiros , o método pre resolve todos os casos sem falhar, enquanto o pos atinge frequentemente o timeout por ter dificuldade em deduzir invariantes não-lineares sozinho. Já nos vetores de bits, o aumento de $w$ torna a aritmética muito mais pesada e provoca timeouts em ambos os métodos, mostrando que a verificação automática via CHCs não escala tão bem como a prova indutiva manual.

# In[7]:


print("--- Testes em BitVec ---")
for w in [2, 4, 6, 8]:
    cfa = criar_cfa_bv(w)
    
    # Caso sem overflow (B = 1)
    r_pos = resolver_pos(cfa, 1, f"bv{w}")
    r_pre = resolver_pre(cfa, 1, f"bv{w}")
    print(f"w={w} (B=1) -> pos: {r_pos}, pre: {r_pre}")
    
    # Caso com overflow (B = 2^w - 1)
    B_grande = (1 << w) - 1
    r_pos = resolver_pos(cfa, B_grande, f"bv{w}")
    r_pre = resolver_pre(cfa, B_grande, f"bv{w}")
    print(f"w={w} (B={B_grande}) -> pos: {r_pos}, pre: {r_pre}")


print("\n--- Testes em Int ---")
for w in [2, 4, 6, 8]:
    cfa = criar_cfa_int(w)
    
    # Caso sem overflow (B = 1)
    r_pos = resolver_pos(cfa, 1, f"int{w}")
    r_pre = resolver_pre(cfa, 1, f"int{w}")
    print(f"w={w} (B=1) -> pos: {r_pos}, pre: {r_pre}")
    
    # Caso com overflow (B = 2^w - 1)
    B_grande = (1 << w) - 1
    r_pos = resolver_pos(cfa, B_grande, f"int{w}")
    r_pre = resolver_pre(cfa, B_grande, f"int{w}")
    print(f"w={w} (B={B_grande}) -> pos: {r_pos}, pre: {r_pre}")


# ## 3. Maior `B` para o qual `error` é inacessível

# Primeiramente queremos testar se o $B$ que deduzimos é seguro usando uma prova indutiva. Para tal, criamos uma função valido que nega a fórmula e devolve True (unsat) se o Z3 não encontrar nenhum contraexemplo. Depois aplicamos o método indutivo com uma inv que proíbe o estado de erro (loc == 9): primeiro garantimos que no estado inicial a inv é válida, e no passo indutivo garantimos que, se a inv de c for válida e a transição entre c e p também for, então a inv de p continua válida.

# In[8]:


def valido(formula):
    sol = z3.Solver()
    sol.add(z3.Not(formula))
    return sol.check() == z3.unsat

def provar_seguranca(w):
    assert w % 2 == 0, "w tem de ser par"
    M = 1 << w
    h = (1 << (w // 2)) - 1
    B = h * h                                 

    def estado(suf):
        return {v: z3.Int(f"{v}_{suf}") for v in ('loc', 'n', 'r', 's', 't')}

    def inicial(st):
        return st['loc'] == 0

    def trans(c, p):
        loc, n, r, s, t = c['loc'], c['n'], c['r'], c['s'], c['t']
        loc_p, n_p, r_p, s_p, t_p = p['loc'], p['n'], p['r'], p['s'], p['t']
        mantem = z3.And(n_p == n, r_p == r, s_p == s, t_p == t)
        assert_ok = z3.And(r * r <= n, n < (r + 1) * (r + 1))

        return z3.Or(
            z3.And(loc == 0, loc_p == 1, r_p == r, s_p == s, t_p == t),
            z3.And(loc == 1, loc_p == 2, 0 <= n, n < B, mantem),
            z3.And(loc == 2, loc_p == 3, n_p == n, r_p == 0, s_p == 1, t_p == 1),
            z3.And(loc == 3, loc_p == 4, s <= n, mantem),
            z3.And(loc == 3, loc_p == 6, s > n, mantem),
            z3.And(loc == 4, loc_p == 5, n_p == n, r_p == r + 1, s_p == s, t_p == t + 2),
            z3.And(loc == 5, loc_p == 3, s + t < M, n_p == n, r_p == r, s_p == s + t, t_p == t),
            z3.And(loc == 5, loc_p == 9, s + t >= M, n_p == n, r_p == r, s_p == s + t, t_p == t),
            z3.And(loc == 6, loc_p == 7, mantem),
            z3.And(loc == 7, loc_p == 8, assert_ok, mantem),
            z3.And(loc == 7, loc_p == 9, z3.Not(assert_ok), mantem),
            z3.And(loc == 8, loc_p == 8, mantem),
            z3.And(loc == 9, loc_p == 9, mantem),
        )

    def inv(st):
        loc, n, r, s, t = st['loc'], st['n'], st['r'], st['s'], st['t']
        in_range = z3.And(0 <= n, n < B)
        return z3.And(
            #formulas q sao verdade em cada estado
            0 <= loc, loc <= 8,
            z3.Implies(loc == 2, in_range),
            z3.Implies(loc == 3, z3.And(in_range, r >= 0, r * r <= n, s == (r + 1) * (r + 1), t == 2 * r + 1)),
            z3.Implies(loc == 4, z3.And(in_range, r >= 0, s <= n, s == (r + 1) * (r + 1), t == 2 * r + 1)),
            z3.Implies(loc == 5, z3.And(in_range, r >= 1, r * r <= n, s == r * r, t == 2 * r + 1)),
            z3.Implies(loc == 6, z3.And(in_range, r >= 0, r * r <= n, s > n, s == (r + 1) * (r + 1))),
            z3.Implies(loc == 7, z3.And(in_range, r >= 0, r * r <= n, n < (r + 1) * (r + 1))),
        )

    c, p = estado('c'), estado('p')
    base  = valido(z3.Implies(inicial(c), inv(c)))
    passo = valido(z3.Implies(z3.And(inv(c), trans(c, p)), inv(p)))

    ok = base and passo
    print(f"w={w:2d} (B={B}) -> Base: {base}, Passo: {passo} => {'SEGURO' if ok else 'FALHOU'}")



# ### 3.1 Prova para `w` arbitrário — inseguro para `B_max + 1`

# Para provarmos agora que o $B+1$ dá overflow, usamos BMC: criamos uma lista est com os estados de 0 a N, definimos que est[0] é o estado inicial, garantimos que cada passo respeita as transições de trans e exigimos que est[N] seja o estado de erro (loc == 9). Assim, o Z3 procura valores para os estados que tornem tudo isto verdade; se encontrar (sat), encontrou um caminho até ao erro, o que prova que $B+1$ é inseguro.

# In[12]:


def provar_inseguro(w):
    assert w % 2 == 0, "w tem de ser par"
    M = 1 << w
    h = (1 << (w // 2)) - 1
    B = h * h + 1                              # B+1 do enunciado
    N = 3 + 3 * h                              # passos até ao error

    def estado(i):
        return {v: z3.Int(f"{v}_{i}") for v in ('loc', 'n', 'r', 's', 't')}

    
    def trans(c, p):
        loc, n, r, s, t = c['loc'], c['n'], c['r'], c['s'], c['t']
        loc_p, n_p, r_p, s_p, t_p = p['loc'], p['n'], p['r'], p['s'], p['t']
        mantem = z3.And(n_p == n, r_p == r, s_p == s, t_p == t)
        assert_ok = z3.And(r * r <= n, n < (r + 1) * (r + 1))

        return z3.Or(
            z3.And(loc == 0, loc_p == 1, r_p == r, s_p == s, t_p == t),
            z3.And(loc == 1, loc_p == 2, 0 <= n, n < B, mantem),
            z3.And(loc == 2, loc_p == 3, n_p == n, r_p == 0, s_p == 1, t_p == 1),
            z3.And(loc == 3, loc_p == 4, s <= n, mantem),
            z3.And(loc == 3, loc_p == 6, s > n, mantem),
            z3.And(loc == 4, loc_p == 5, n_p == n, r_p == r + 1, s_p == s, t_p == t + 2),
            z3.And(loc == 5, loc_p == 3, s + t < M, n_p == n, r_p == r, s_p == s + t, t_p == t),
            z3.And(loc == 5, loc_p == 9, s + t >= M, n_p == n, r_p == r, s_p == s + t, t_p == t),
            z3.And(loc == 6, loc_p == 7, mantem),
            z3.And(loc == 7, loc_p == 8, assert_ok, mantem),
            z3.And(loc == 7, loc_p == 9, z3.Not(assert_ok), mantem),
            z3.And(loc == 8, loc_p == 8, mantem),
            z3.And(loc == 9, loc_p == 9, mantem),
        )

    est = [estado(i) for i in range(N + 1)]
    sol = z3.Solver()
    sol.add(est[0]['loc'] == 0)
    for i in range(N):
        sol.add(trans(est[i], est[i + 1]))
        
    sol.add(est[N]['loc'] == 9)

    if sol.check() == z3.sat:
        print(f"w={w:2d} (B+1={B}) -> error alcançável => INSEGURO")
    else:
        print(f"w={w:2d} (B+1={B}) -> FALHOU")

for v in [2,4,6,8,10]:
    provar_seguranca(v)
    provar_inseguro(v)


# ## 4. Terminação
# Na alínea 4 queremos provar que o programa termina, ou seja, que para qualquer n válido (entre 0 e U) conseguimos chegar a um s tal que s > n, saindo assim do ciclo while.
# 
# Para isso, usamos o conceito de CHC dado na aula: definimos o limite U, as variáveis do programa, a incógnita Inv, o contador e o passo (que representa uma transição do ciclo sem dar overflow). De seguida, definimos as regras para o estado inicial, para as transições entre estados e para o contador — garantindo que cont diminui a cada volta e que, enquanto o ciclo corre, é maior que 0. Como cont é um inteiro sempre a decrescer, acaba por chegar a 0 ou negativo, o que obriga o programa a sair do while.
# 
# Por fim, o Z3 descobre a fórmula para o Inv que torna todas as regras verdadeiras em simultâneo e devolve sat. 
# Para maior rigor, criamos ainda um CHC semelhante com uma condição impossível para confirmar que o solver devolve unsat e validar a autenticidade dos sats retornados anteriormente.

# In[ ]:


def termina_chc(w, timeout_ms=20000):
    U = (1 << w) - 1
    n, r, s, t = z3.Ints('n r s t')
    Inv = z3.Function('Inv', *[z3.IntSort()] * 4, z3.BoolSort())
    cont = lambda n, s: n - s + 1
    passo = z3.And(s <= n, s + (t + 2) <= U)      # corpo do ciclo, sem overflow

    regras = [
        z3.ForAll([n], z3.Implies(z3.And(0 <= n, n <= U), Inv(n, 0, 1, 1))),
        z3.ForAll([n, r, s, t], z3.Implies(z3.And(Inv(n, r, s, t), passo), Inv(n, r + 1, s + (t + 2), t + 2))), #condição definida no while

        
        z3.ForAll([n, r, s, t], z3.Implies(z3.And(Inv(n, r, s, t), s <= n), cont(n, s) > 0)), # garante q o cont chega a 0
        z3.ForAll([n, r, s, t], z3.Implies(z3.And(Inv(n, r, s, t), passo), cont(n, s + (t + 2)) < cont(n, s))), #obriga o cont a descer
    ]
    sol = z3.SolverFor('HORN'); sol.set('engine', 'spacer'); sol.set('timeout', timeout_ms)
    sol.add(regras)
    return sol.check()

def termina_chc_errado(w, timeout_ms=20000):
    U = (1 << w) - 1
    n, r, s, t = z3.Ints('n r s t')
    Inv = z3.Function('Inv', *[z3.IntSort()] * 4, z3.BoolSort())
    passo = z3.And(s <= n, s + (t + 2) <= U)
    
    regras = [
        z3.ForAll([n], z3.Implies(z3.And(0 <= n, n < U + 1), Inv(n, 0, 1, 1))),
        z3.ForAll([n, r, s, t], z3.Implies(z3.And(Inv(n, r, s, t), passo), Inv(n, r + 1, s + (t + 2), t + 2))), #condição do while
        
        z3.ForAll([n, r, s, t], z3.Implies(z3.And(Inv(n, r, s, t), passo), (n - (s + t + 2) + 1) < (n - s + 1) - 5000)), 
    ]
    sol = z3.SolverFor('HORN'); sol.set('engine', 'spacer'); sol.set('timeout', timeout_ms)
    sol.add(regras)
    return sol.check()

for w in [4, 8, 16, 32, 64]:
    print(f"w={w:2d}: termina_chc -> {termina_chc(w)}   (sat = ranking válido ⇒ termina)")
print("controlo negativo (ranking falso), w=4 ->", termina_chc_errado(4), "(esperado: unsat)")


# In[ ]:





# In[ ]:





# In[ ]:





# In[ ]:




