import Canon.NumberTheory.ModularForms.Nebentypus
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

open scoped MatrixGroups ModularForm

open UpperHalfPlane CongruenceSubgroup PowerSeries

noncomputable section

namespace DirichletCharacter

variable {N : ℕ}

/-- The generalized Bernoulli numbers `B_{k,ε}`, `k ≥ 0`, of a Dirichlet character `ε` mod `N`:
`Σ_{a=1}^{N} ε(a) x e^{ax} / (e^{Nx} - 1) = Σ_{k ≥ 0} B_{k,ε} x^k / k!`, read in `ℂ⟦x⟧` as
`(Σ_{a=1}^{N} ε(a) e^{ax}) · ((e^{Nx} - 1)/x)⁻¹`. For `ε = 1` mod `1` this is `x e^x/(e^x - 1)`, so
`B_{1,1} = +1/2` (Mathlib's `bernoulli'`). For `N = 0` there is no such series
(`(e^{0·x} - 1)/x = 0`) and Mathlib's `0⁻¹ = 0` makes every `B_{k,ε} = 0`.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 5.1, p. 83.
Catalogue: nt-def-generalized-bernoulli-numbers-2. -/
def bernoulli (ε : DirichletCharacter ℂ N) (k : ℕ) : ℂ :=
  k.factorial * coeff k ((∑ a ∈ Finset.range N, ε ((a + 1 : ℕ) : ZMod N) •
      rescale ((a + 1 : ℕ) : ℂ) (exp ℂ)) *
    (mk fun n ↦ (N : ℂ) ^ (n + 1) / (n + 1).factorial)⁻¹)

/-- Algorithm 5.2: the list `B_{0,ε}, …, B_{k,ε}` computed in `ℚ[[x]]`. (1) `g = x/(e^{Nx} - 1)`,
the inverse of `(e^{Nx} - 1)/x`, to precision `O(x^{k+1})`; (2) `f_a = g · e^{ax}` to precision
`O(x^{k+1})` for `a = 1, …, N`; (3) `B_{j,ε} = j! Σ_{a=1}^{N} ε(a) c_j(f_a)`, `c_j` the coefficient
of `x^j`. The power series work is over `ℚ`; the character values enter only in step (3).
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 5.2, p. 84.
Catalogue: nt-con-algorithm-to-compute-generalized-bernoulli-numbers. -/
def bernoulliUpTo (ε : DirichletCharacter ℂ N) (k : ℕ) (j : Fin (k + 1)) : ℂ :=
  let g : ℚ⟦X⟧ := (mk fun n ↦ coeff (n + 1) (rescale (N : ℚ) (exp ℚ)))⁻¹
  (j : ℕ).factorial * ∑ a ∈ Finset.range N, ε ((a + 1 : ℕ) : ZMod N) *
    (((trunc (k + 1) (g * rescale ((a + 1 : ℕ) : ℚ) (exp ℚ))).coeff j : ℚ) : ℂ)

end DirichletCharacter

namespace EisensteinSeries

/-- The Eisenstein series `E_{k,χ,ψ}(q) = c₀ + Σ_{m ≥ 1} (Σ_{n ∣ m} ψ(n) χ(m/n) n^{k-1}) q^m` for
Dirichlet characters `χ` mod `L` and `ψ` mod `R` (the source takes them primitive, of conductors
`L`, `R`, and `k ≥ 1`), with `c₀ = 0` if `L ≠ 1` and `c₀ = -B_{k,ψ}/(2k)` if `L = 1`. For
`χ = ψ = 1` mod `1` it is `-B_k/(2k) + Σ σ_{k-1}(m) q^m`, the normalised `E_k`.
For `k = 1`, `L ≠ 1` and `R = 1` the constant term `0` of the source is not that of a modular form,
which has `-B_{1,χ}/2`, as `E_{1,ψ,χ}` has.
See more: Stein, *Modular Forms: A Computational Approach*, equation (5.3.1), p. 88.
Catalogue: nt-def-eisenstein-series-e-k-q-attached-to-a-pair-of-dirichlet-char. -/
def charPairQExpansion {L R : ℕ} (k : ℕ) (χ : DirichletCharacter ℂ L)
    (ψ : DirichletCharacter ℂ R) : ℂ⟦X⟧ :=
  mk fun m ↦ if m = 0 then (if L = 1 then -ψ.bernoulli k / (2 * k) else 0)
    else ∑ n ∈ m.divisors, ψ (n : ZMod R) * χ ((m / n : ℕ) : ZMod L) * (n : ℂ) ^ (k - 1)

variable {N : ℕ}

open scoped Classical in
/-- Algorithm 5.11, the parameters `(χ, t)` of the output series: none if `ε(-1) ≠ (-1)^k`;
otherwise the `χ ∈ D(N, ℚ(ζₙ))` with `cond(χ) · cond(ψ) ∣ N`, `ψ = ε/χ` (so that `χψ = ε`), and the
divisors `t` of `N/(cond(χ) cond(ψ))`, without `χ = ψ = 1`, `t = 1` if `k = 2`, as `E₂` is not
modular. Conductors are Mathlib's `conductor`.
The printed algorithm gives no basis in two cases, in which the list differs from it here.
For `k = 2` and `ε = 1` step (1) names the `(1, t)`, `t ∣ N`, `t ≠ 1`, alone. Theorem 5.9 also has
the `E_{2,χ,ψ}(q^t)` with `χψ = 1`, `χ ≠ 1`, without which the output is no basis (for `N = 9` it
has `2` series instead of `3`), so they are here too.
For `k = 1` the printed list has both `(χ, t)` and `(ψ, t)`. Their series agree up to the constant
term, and the one of an odd `χ` and `ψ = 1` is not modular, since equation (5.3.1) gives it the
constant term `0`. As `χψ` is odd, one of the two characters is even: here `χ` is.
See more: Stein, *Modular Forms: A Computational Approach*, Theorem 5.9 and Algorithm 5.11, p. 88.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
def eisensteinBasisParams (k : ℕ) (ε : DirichletCharacter ℂ N) :
    Set (DirichletCharacter ℂ N × ℕ+) :=
  if ε (-1) ≠ (-1) ^ k then ∅
  else {p | p.1.conductor * (ε * p.1⁻¹).conductor * p.2 ∣ N ∧ ¬(k = 2 ∧ ε = 1 ∧ p = (1, 1)) ∧
    (k = 1 → p.1.Even)}

open scoped Classical in
/-- Algorithm 5.11, step (1) and (6): the series output for the parameter `(χ, t)`, mod `q^r`:
`E₂(q) - t E₂(q^t)` if `k = 2` and `χ = ε = 1` (`E₂ = E_{2,1,1}`), and otherwise `E_{k,χ₀,ψ₀}(q^t)`
for the primitive characters `χ₀`, `ψ₀` inducing `χ` and `ψ = ε/χ`. The output of the algorithm
is this family over `eisensteinBasisParams k ε`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 5.11, p. 88.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
def eisensteinBasisSeries (k r : ℕ) (ε : DirichletCharacter ℂ N)
    (p : DirichletCharacter ℂ N × ℕ+) : Polynomial ℂ :=
  let E₂ := charPairQExpansion 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
  trunc r <| if k = 2 ∧ ε = 1 ∧ p.1 = 1 then E₂ - (p.2 : ℂ) • expand p.2 p.2.ne_zero E₂
    else expand p.2 p.2.ne_zero
      (charPairQExpansion k p.1.primitiveCharacter (ε * p.1⁻¹).primitiveCharacter)

end EisensteinSeries

namespace ModularForm

variable (N : ℕ) (k : ℤ)

/-- The Eisenstein subspace `E_k(Γ₁(N))`: the `𝕋`-stable complement `W` of the cusp forms,
`M_k(Γ₁(N)) = E_k(Γ₁(N)) ⊕ S_k(Γ₁(N))`, taken as the supremum of all such `W` (there is exactly
one, which is then its value). `𝕋`-stability is stability under the diamond operators
`f ↦ f ∣[k] γ`, `γ ∈ Γ₀(N)`, and, on each `W ∩ M_k(N, ε)`, under every `Tₙ`, which on `M_k(N, ε)`
is `heckeOperatorChar ε k n`. Its intersections with `M_k(Γ₀(N)) = M_k(N, 1)` and with
`M_k(N, ε)` are `E_k(Γ₀(N))` and `E_k(N, ε)`.
See more: Stein, *Modular Forms: A Computational Approach*, §5.1, p. 83, unnumbered.
Catalogue: nt-def-eisenstein-subspace. -/
def eisensteinSubspace : Submodule ℂ (ModularForm (Gamma1 N) k) :=
  sSup {W | W ⊓ cuspFormSubmodule (Gamma1 N) k = ⊥ ∧ W ⊔ cuspFormSubmodule (Gamma1 N) k = ⊤ ∧
    (∀ γ ∈ Gamma0 N, ∀ f ∈ W, ∃ g ∈ W, ⇑g = ⇑f ∣[k] γ) ∧
    ∀ (ε : DirichletCharacter ℂ N) (n : ℕ), ∀ f ∈ W ⊓ withCharacter N k ε,
      ∃ g ∈ W, ⇑g = heckeOperatorChar ε k n ⇑f}

end ModularForm
