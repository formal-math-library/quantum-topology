import Canon.RingTheory.ClusterAlgebra.ExchangePattern
import Mathlib.Tactic.FinCases

/-!
# Exchange patterns of rank two

The coefficient-free exchange patterns of rank two, with exchange relations
`y_{m-1} y_{m+1} = y_m^b + 1` and `y_m^c + 1` in turn (type `A₂` for `b = c = 1`), built on the
`2`-regular tree with every axiom of an exchange pattern proved. They serve as worked examples
for the notions built on exchange patterns.
-/

namespace GeometricA2Example

open MvPolynomial ClusterAlgebra

/-- Crossing an edge of `𝕋_2` changes the parity of the distance from the base vertex `t₀`. -/
theorem bodd_length_step (k : Fin 2) (t : RegularTree (Fin 2)) :
    (t.step k).1.length.bodd = !t.1.length.bodd := by
  obtain ⟨_ | ⟨a, w⟩, h⟩ := t
  · simp [RegularTree.step]
  · by_cases ha : a = k
    · simp [RegularTree.step, ha]
    · simp [RegularTree.step, ha]

section Pattern

variable (P : Type*) [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)]

/-- The exchange monomials of type `A₂` with trivial coefficients: `M_j(t) = x_{1-j}` when the
distance of `t` from `t₀` is odd for `j = 0` and even for `j = 1`, and `M_j(t) = 1` otherwise.
So `M_0(t₀) = 1`, `M_1(t₀) = x_0`, and the two monomials of each edge are `1` and `x_{1-j}`. -/
noncomputable def a₂Mono : RegularTree (Fin 2) → Fin 2 → ExchangeMonomial P (Fin 2) :=
  fun t j => ⟨1, if t.1.length.bodd = decide (j = 0) then Finsupp.single (1 - j) 1 else 0⟩

/-- The coefficient-free exchange pattern of type `A₂`: exchange polynomials `1 + x_{1-j}` on
every `j`-edge, all coefficients `1`. Every axiom (2.4)-(2.7) is proved; (2.7) reads
`x_j / 1 = 1 / x_j⁻¹` or `1 / x_j = x_j⁻¹ / 1`, according to the parity of `t₁`. -/
noncomputable def a₂Pattern : ExchangePattern P (Fin 2) where
  mono := a₂Mono P
  exp_self t j := by
    fin_cases j <;> simp [a₂Mono] <;> split_ifs <;> simp
  exp_step t j i h := by
    cases hb : t.1.length.bodd <;> fin_cases j <;> fin_cases i <;>
      simp_all [a₂Mono, bodd_length_step]
  exp_iff t i j := by
    cases hb : t.1.length.bodd <;> fin_cases i <;> fin_cases j <;>
      simp_all [a₂Mono, bodd_length_step]
  ratio t₁ i j hij := by
    have hx : ∀ k : Fin 2, (AmbientField.var k : AmbientField P (Fin 2)) ≠ 0 := fun k =>
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero k)
    have h0 := hx 0
    have h1 := hx 1
    cases hb : t₁.1.length.bodd <;> fin_cases i <;> fin_cases j <;>
      simp_all [a₂Mono, bodd_length_step, ExchangeMonomial.toMvPolynomial,
        ← MonoidAlgebra.one_def, aeval_monomial, Finsupp.prod_single_index]

end Pattern

section RankTwo

variable (P : Type*) [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)] (b c : ℕ)

/-- The coefficient-free exchange monomials of rank two with exponents `b, c`:
`M_1(t) = x_0^b` at even distance from `t₀`, `M_0(t) = x_1^c` at odd distance, and `1`
otherwise. For `b = c = 1` these are the monomials of type `A₂`. -/
noncomputable def rankTwoMono : RegularTree (Fin 2) → Fin 2 → ExchangeMonomial P (Fin 2) :=
  fun t j => ⟨1, if t.1.length.bodd = decide (j = 0) then
    Finsupp.single (1 - j) (if j = 0 then c else b) else 0⟩

/-- The coefficient-free exchange pattern of rank two with exchange relations
`y_{m-1} y_{m+1} = y_m^b + 1` and `y_m^c + 1` in turn, for `b, c ≥ 1`. -/
noncomputable def rankTwoPattern (hb : 0 < b) (hc : 0 < c) : ExchangePattern P (Fin 2) where
  mono := rankTwoMono P b c
  exp_self t j := by
    fin_cases j <;> simp [rankTwoMono] <;> split_ifs <;> simp
  exp_step t j i h := by
    cases hb : t.1.length.bodd <;> fin_cases j <;> fin_cases i <;>
      simp_all [rankTwoMono, bodd_length_step]
  exp_iff t i j := by
    have hb' := hb.ne'
    have hc' := hc.ne'
    cases hb : t.1.length.bodd <;> fin_cases i <;> fin_cases j <;>
      simp_all [rankTwoMono, bodd_length_step]
  ratio t₁ i j hij := by
    have hx : ∀ k : Fin 2, (AmbientField.var k : AmbientField P (Fin 2)) ≠ 0 := fun k =>
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero k)
    have h0 := hx 0
    have h1 := hx 1
    have hb' := hb.ne'
    have hc' := hc.ne'
    cases hb : t₁.1.length.bodd <;> fin_cases i <;> fin_cases j <;>
      simp_all [rankTwoMono, bodd_length_step, ExchangeMonomial.toMvPolynomial,
        ← MonoidAlgebra.one_def, aeval_monomial, Finsupp.prod_single_index]

end RankTwo

end GeometricA2Example
