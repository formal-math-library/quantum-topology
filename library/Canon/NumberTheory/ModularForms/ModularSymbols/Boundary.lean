import Canon.NumberTheory.ModularForms.ModularSymbols.Manin

open Matrix Complex
open scoped MatrixGroups

noncomputable section

/-- The relations of `B̄_k(Γ)`: `[γ v] - χ(γ) [v]` (`γ ∈ Γ`) and `[t v] - sign(t)^k [v]` (`t ∈ ℚ`).
See more: Stein, *Modular Forms: A Computational Approach*, §8.4.1, unnumbered, p. 134.
Catalogue: nt-def-equivalence-relation-r-on-gamma-q-2-and-the-space-b-bar-k-ga. -/
def VectorBoundarySymbols.relations (K : Type*) [Field K] (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (χ : Γ →* Kˣ) : Submodule K ({v : Fin 2 → ℚ // v ≠ 0} →₀ K) :=
  Submodule.span K ({x | ∃ (γ : Γ) (v w : {v : Fin 2 → ℚ // v ≠ 0}),
      ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) *ᵥ v.1 = w.1 ∧
        x = Finsupp.single w 1 - ((χ γ : Kˣ) : K) • Finsupp.single v 1} ∪
    {x | ∃ (t : ℚ) (v w : {v : Fin 2 → ℚ // v ≠ 0}), t • v.1 = w.1 ∧
        x = Finsupp.single w 1 - ((SignType.sign t : K)) ^ k • Finsupp.single v 1})

/-- `B̄_k(Γ)`: the `K`-vector space on the classes `[Γ v]`, `v ∈ ℚ² \ {0}`, modulo the relation `R`,
`[Γ (t u; t v)] = sign(t)^k [Γ (u; v)]` (and `[Γ γ v] = χ(γ) [Γ v]` for a character `χ`).
See more: Stein, *Modular Forms: A Computational Approach*, §8.4.1, unnumbered, p. 134.
Catalogue: nt-def-equivalence-relation-r-on-gamma-q-2-and-the-space-b-bar-k-ga. -/
abbrev VectorBoundarySymbols (K : Type*) [Field K] (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (χ : Γ →* Kˣ) : Type _ :=
  ({v : Fin 2 → ℚ // v ≠ 0} →₀ K) ⧸ VectorBoundarySymbols.relations K k Γ χ

namespace VectorBoundarySymbols

/-- The class `[Γ v] ∈ B̄_k(Γ)` of a nonzero `v = (u; v) ∈ ℚ²`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.4.1, unnumbered, p. 134.
Catalogue: nt-def-equivalence-relation-r-on-gamma-q-2-and-the-space-b-bar-k-ga. -/
def mk (K : Type*) [Field K] (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (χ : Γ →* Kˣ)
    (v : {v : Fin 2 → ℚ // v ≠ 0}) : VectorBoundarySymbols K k Γ χ :=
  Submodule.Quotient.mk (Finsupp.single v 1)

/-- The sign quotient `B̄_k(Γ)^s`: `B̄_k(Γ)` modulo the further relations `[(-u; v)] = s [(u; v)]`.
See more: Stein, *Modular Forms: A Computational Approach*, Remark 8.24, p. 142.
Catalogue: nt-con-computing-the-boundary-map-in-the-1-quotient. -/
abbrev SignQuotient (K : Type*) [Field K] (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (χ : Γ →* Kˣ) (s : K) :
    Type _ :=
  ({v : Fin 2 → ℚ // v ≠ 0} →₀ K) ⧸ (relations K k Γ χ ⊔ Submodule.span K
    {x | ∃ v w : {v : Fin 2 → ℚ // v ≠ 0}, w.1 = ![-v.1 0, v.1 1] ∧
      x = Finsupp.single w 1 - s • Finsupp.single v 1})

/-- Algorithm 8.12 (Cusp Representation): given the running list `L` of cusps found so far (each
flagged if it is `0`) and a cusp `x`, return `(i, α)` with `[x] = α [L_i]` (positions from `1`;
`(1, 0)` if `[x] = 0`) and the updated list. `equiv x y = some α` is the test of Proposition 3.21
(`[x] = α [y]`, e.g. `CongruenceSubgroup.gamma1CuspEquiv`), `vanishes` that of Proposition 8.16.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 8.12, p. 135.
Catalogue: nt-con-algorithm-for-representing-a-boundary-manin-symbol. -/
def cuspRepresentation {K : Type*} [Zero K] [One K] (equiv : ℤ × ℤ → ℤ × ℤ → Option K)
    (vanishes : ℤ × ℤ → Bool) (L : List ((ℤ × ℤ) × Bool)) (x : ℤ × ℤ) :
    (ℕ × K) × List ((ℤ × ℤ) × Bool) :=
  match L.zipIdx.findSome? fun p =>
      (equiv x p.1.1).map fun α => if p.1.2 then ((1 : ℕ), (0 : K)) else (p.2 + 1, α) with
  | some r => (r, L)
  | none =>
    if vanishes x then ((1, 0), L ++ [(x, true)]) else ((L.length + 1, 1), L ++ [(x, false)])

/-- Remark 8.24: whether the relation `[(-u; v)] = s [(u; v)]` kills the class of `x = (u; v)`:
with `(i₁, α₁)`, `(i₂, α₂)` from Algorithm 8.12 for `(u; v)` then `(-u; v)`, iff `i₁ = i₂` and
`α₂ ≠ s α₁` (from `[(-u; v)] = s [x]`; for `s = ±1` this is the source's `α₁ ≠ s α₂`).
See more: Stein, *Modular Forms: A Computational Approach*, Remark 8.24, p. 142.
Catalogue: nt-con-computing-the-boundary-map-in-the-1-quotient. -/
def signKills {K : Type*} [Zero K] [One K] [Mul K] [DecidableEq K] (s : K)
    (equiv : ℤ × ℤ → ℤ × ℤ → Option K) (vanishes : ℤ × ℤ → Bool) (L : List ((ℤ × ℤ) × Bool))
    (x : ℤ × ℤ) : Bool :=
  let r₁ := cuspRepresentation equiv vanishes L x
  let r₂ := cuspRepresentation equiv vanishes r₁.2 (-x.1, x.2)
  decide (r₁.1.1 = r₂.1.1 ∧ r₂.1.2 ≠ s * r₁.1.2)

end VectorBoundarySymbols

namespace CongruenceSubgroup

/-- Proposition 3.21 (2) as the test of Algorithm 8.12 for `Γ₁(N)` in weight `k`: `some 1` if
`(u₂; v₂) ∈ Γ₁(N) (u₁; v₁)` (`v₂ ≡ v₁ mod N`, `u₂ ≡ u₁ mod gcd(v₁, N)`), `some (-1)^k` if
`(-u₂; -v₂)` is, else `none`; for coprime coordinates, `[x] = α [y]` in `B̄_k(Γ₁(N))`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 8.12, p. 135.
Catalogue: nt-con-algorithm-for-representing-a-boundary-manin-symbol. -/
def gamma1CuspEquiv (K : Type*) [Ring K] (N k : ℕ) (x y : ℤ × ℤ) : Option K :=
  if y.2 ≡ x.2 [ZMOD N] ∧ y.1 ≡ x.1 [ZMOD (Int.gcd x.2 N)] then some 1
  else if -y.2 ≡ x.2 [ZMOD N] ∧ -y.1 ≡ x.1 [ZMOD (Int.gcd x.2 N)] then some ((-1) ^ k)
  else none

/-- Algorithm 8.14 (Explicit Cusp Equivalence): `s_i u_i - r_i v_i = 1` (Bézout), `x₀ v₁ v₂ + y₀ N
= gcd(v₁ v₂, N)`, `x = -x₀ (s₁ v₂ - s₂ v₁) / gcd(v₁ v₂, N)`, `s₁' = s₁ + x v₁`, `r₁' = r₁ + x u₁`,
and `g = (u₂ r₂; v₂ s₂) (u₁ r₁'; v₁ s₁')⁻¹`, the inverse taken as the adjugate (determinant `1`).
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 8.14, p. 135.
Catalogue: nt-con-algorithm-for-an-explicit-matrix-realizing-cusp-equivalence. -/
def gamma0CuspEquivMatrix (N : ℕ) (u₁ v₁ u₂ v₂ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let s₁ := Int.gcdA u₁ v₁
  let r₁ := -Int.gcdB u₁ v₁
  let s₂ := Int.gcdA u₂ v₂
  let r₂ := -Int.gcdB u₂ v₂
  let x := -Int.gcdA (v₁ * v₂) N * ((s₁ * v₂ - s₂ * v₁) / (Int.gcd (v₁ * v₂) N : ℤ))
  !![u₂, r₂; v₂, s₂] * !![s₁ + x * v₁, -(r₁ + x * u₁); -v₁, u₁]

end CongruenceSubgroup

namespace ModularSymbols

/-- The inner loop of Algorithm 3.16 from `(a, b, x₁, x₂, y₁, y₂)`, with `fuel` bounding the steps.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 3.16, p. 48.
Catalogue: nt-con-cremona-s-heilbronn-matrices. -/
def heilbronnCremonaAux : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → List (Matrix (Fin 2) (Fin 2) ℤ)
  | 0, _ => []
  | fuel + 1, (a, b, x₁, x₂, y₁, y₂) =>
    if b = 0 then [] else
      let q : ℤ := Int.sign (a * b) * ((2 * a.natAbs + b.natAbs) / (2 * b.natAbs) : ℕ)
      !![x₂, q * x₂ - x₁; y₂, q * y₂ - y₁] ::
        heilbronnCremonaAux fuel (-b, a - b * q, x₂, q * x₂ - x₁, y₂, q * y₂ - y₁)

/-- Algorithm 3.16, Cremona's Heilbronn matrices `C_p`: `(1 0; 0 p)`, then for each `r` with
`-⌊p/2⌋ ≤ r ≤ ⌊(p-1)/2⌋` (a residue system mod `p`) the matrices of the nearest-integer
continued fraction loop from `(p -r; 0 1)`, `q` the integer nearest `a / b` (ties away from `0`).
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 3.16, p. 48.
Catalogue: nt-con-cremona-s-heilbronn-matrices. -/
def heilbronnCremona (p : ℕ) : List (Matrix (Fin 2) (Fin 2) ℤ) :=
  !![1, 0; 0, (p : ℤ)] :: (List.range p).flatMap fun i =>
    let r : ℤ := i - (p / 2 : ℕ)
    !![(p : ℤ), -r; 0, 1] :: heilbronnCremonaAux p (-p, r, p, -r, 0, 1)

end ModularSymbols

namespace ModularForm

/-- Algorithm 2.37: the matrix of `T_n` on `M_k` acting from the right on the basis `f₀, …, f_d`
given by `q`-expansion coefficients `f i m = a_m(f_i)` (the Miller basis): row `i` is
`a_0(T_n f_i), …, a_d(T_n f_i)`, `a_j(T_n f) = ∑_{e ∣ gcd(j, n)} e^{k-1} a_{jn/e²}(f)`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 2.37, p. 26.
Catalogue: nt-con-algorithm-to-compute-the-matrix-of-the-hecke-operator-t-n-on. -/
def heckeMatrixMiller {R : Type*} [CommRing R] (k n d : ℕ) (f : Fin (d + 1) → ℕ → R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j => ∑ e ∈ (Nat.gcd j n).divisors, (e : R) ^ (k - 1) * f i (j * n / e ^ 2)

/-- Remark 2.25: the upper triangular, non-echelon basis `g_j = Δ^j F₆^{2(d-j)+a} F₄^b`,
`0 ≤ j ≤ d = dim S_k`, of `M_k` (indexed by `Fin (dim M_k)`, empty for odd `k` and `k = 2`), as
integral `q`-expansions: `F₄ = 1 + 240 ∑ σ₃(n) qⁿ`, `F₆ = 1 - 504 ∑ σ₅(n) qⁿ`,
`Δ = (F₄³ - F₆²)/1728`, `6a + 4b = k - 12d` with `a ∈ {0, 1}`.
See more: Stein, *Modular Forms: A Computational Approach*, Remark 2.25, p. 22.
Catalogue: nt-con-upper-triangular-non-echelon-basis-for-efficient-polynomial. -/
def upperTriangularBasis (k : ℕ)
    (j : Fin (if k % 2 = 1 then 0 else if k % 12 = 2 then k / 12 else k / 12 + 1)) : ℕ → ℤ :=
  let mul : (ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℤ := fun f g n => ∑ i ∈ Finset.range (n + 1), f i * g (n - i)
  let pow : (ℕ → ℤ) → ℕ → ℕ → ℤ := fun f m => (mul f)^[m] fun n => if n = 0 then 1 else 0
  let F₄ : ℕ → ℤ := fun n => if n = 0 then 1 else 240 * ∑ e ∈ n.divisors, (e : ℤ) ^ 3
  let F₆ : ℕ → ℤ := fun n => if n = 0 then 1 else -504 * ∑ e ∈ n.divisors, (e : ℤ) ^ 5
  let Δ : ℕ → ℤ := fun n => (mul (mul F₄ F₄) F₄ n - mul F₆ F₆ n) / 1728
  let d := if k % 12 = 2 then k / 12 - 1 else k / 12
  let a := if (k - 12 * d) % 4 = 2 then 1 else 0
  mul (mul (pow Δ j) (pow F₆ (2 * (d - j) + a))) (pow F₄ ((k - 12 * d - 6 * a) / 4))

/-- Lemma 10.4's closed form of `∫_α^{i∞} e^{2πinz} z^m dz` (`Im α > 0`, `n ≥ 1`):
`-e^{2πinα} ∑_{s=0}^m (-1)^s α^{m-s} m!/(m-s)! / (2πin)^{s+1}`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 10.6, p. 181.
Catalogue: nt-con-algorithm-for-approximating-the-period-integral-f-p-infinity. -/
def periodMoment (n m : ℕ) (α : ℂ) : ℂ :=
  -(exp (2 * Real.pi * I * n * α) * ∑ s ∈ Finset.range (m + 1),
    (-1) ^ s * α ^ (m - s) / (2 * Real.pi * I * n) ^ (s + 1) * (m.descFactorial s : ℂ))

/-- Algorithm 10.6 (Period Integrals): for `γ = (a b; cN d) ∈ Γ₀(N)`, replaced by `-γ` so `cN > 0`,
`α = (-d + i)/(cN)`, `γ α = (a + i)/(cN)`, the approximation with `a_1, …, a_M` of `f` of
`⟨f, P{∞, γ∞}⟩ = ε(d) ⟨f, (γ⁻¹P){α, ∞}⟩ - ⟨f, P{γα, ∞}⟩`, `(γ⁻¹P)(z, 1) = P(az + b, cNz + d)`,
`⟨f, z^m{β, ∞}⟩ = ∑ a_n periodMoment n m β`; it is `0` if `cN = 0` (then `γ∞ = ∞`).
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 10.6, p. 181.
Catalogue: nt-con-algorithm-for-approximating-the-period-integral-f-p-infinity. -/
def periodApprox (N : ℕ) (ε : DirichletCharacter ℂ N) (γ : Matrix (Fin 2) (Fin 2) ℤ)
    (P : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (M : ℕ) : ℂ :=
  let g := if 0 < γ 1 0 then γ else -γ
  let pair : Polynomial ℂ → ℂ → ℂ := fun Q β =>
    ∑ n ∈ Finset.Icc 1 M, a n * Q.sum fun m c => c * periodMoment n m β
  if γ 1 0 = 0 then 0 else
    ε (g 1 1 : ZMod N) * pair (MvPolynomial.aeval ![(g 0 0 : ℂ) • Polynomial.X +
      Polynomial.C (g 0 1 : ℂ), (g 1 0 : ℂ) • Polynomial.X + Polynomial.C (g 1 1 : ℂ)] P)
        ((-(g 1 1 : ℂ) + I) / (g 1 0 : ℂ)) -
      pair (MvPolynomial.aeval ![Polynomial.X, 1] P) (((g 0 0 : ℂ) + I) / (g 1 0 : ℂ))

end ModularForm
