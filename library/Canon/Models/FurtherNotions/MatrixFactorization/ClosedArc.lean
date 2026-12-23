import Canon.Algebra.Homology.MatrixFactorization.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.LinearCombination

/-!
# The factorization of an arc whose ends are joined
-/

open MvPolynomial

namespace MatrixFactorization.Models

/-- The grading of `ℚ[x₁, …, x_m]` with every variable in degree `2`. -/
noncomputable abbrev evenGrading (m : ℕ) : ℤ → Submodule ℚ (MvPolynomial (Fin m) ℚ) :=
  weightedHomogeneousSubmodule ℚ fun _ => 2

/-- The polynomial `π = ∑ xᵃ yⁿ⁻ᵃ`, the quotient of `xⁿ⁺¹ - yⁿ⁺¹` by `x - y`. -/
noncomputable abbrev arcQuotient (n : ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ a ∈ Finset.range (n + 1), X 0 ^ a * X 1 ^ (n - a)

/-- `π` has degree `2n`. -/
theorem arcQuotient_mem (n : ℕ) :
    arcQuotient n ∈ evenGrading 2 ((n + 1 : ℤ) - (1 - n)) := by
  refine Submodule.sum_mem _ fun a ha => (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_
  convert ((isWeightedHomogeneous_X ℚ (fun _ : Fin 2 => (2 : ℤ)) 0).pow a).mul
    ((isWeightedHomogeneous_X ℚ (fun _ : Fin 2 => (2 : ℤ)) 1).pow (n - a)) using 1
  have := Finset.mem_range.1 ha
  simp only [nsmul_eq_mul]
  omega

/-- `x - y` has degree `2`. -/
theorem sub_mem_evenGrading (n : ℕ) :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℚ) ∈ evenGrading 2 ((1 - n : ℤ) + (n + 1)) := by
  rw [show (1 - n : ℤ) + (n + 1) = 2 by ring]
  exact sub_mem (isWeightedHomogeneous_X ℚ _ 0) (isWeightedHomogeneous_X ℚ _ 1)

/-- The map `ℚ[x, y] → ℚ[x]` that identifies the two ends of an arc. -/
noncomputable abbrev joinEnds : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 1) ℚ :=
  (rename fun _ => 0 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) ℚ).toRingHom

/-- `joinEnds` keeps degrees. -/
theorem joinEnds_mem (j : ℤ) (p : MvPolynomial (Fin 2) ℚ) (hp : p ∈ evenGrading 2 j) :
    joinEnds p ∈ evenGrading 1 j := by
  refine (mem_weightedHomogeneousSubmodule _ _ _ _).2 fun d hd => ?_
  obtain ⟨e, rfl, he⟩ := coeff_rename_ne_zero _ p d hd
  rw [← (mem_weightedHomogeneousSubmodule _ _ _ _).1 hp he, Finsupp.weight_apply,
    Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_smul ℕ (2 : ℤ)) fun _ _ _ => add_smul _ _ _

/-- An arc with the ends `y` and `x`, closed up: the base change of
`ℚ[x, y] --π--> ℚ[x, y]{1 - n} --(x - y)--> ℚ[x, y]` along `joinEnds`. -/
noncomputable abbrev closedArc (n : ℕ) :
    _root_.GradedFactorization (evenGrading 1) (n + 1)
      (joinEnds (arcQuotient n * (X 0 - X 1))) :=
  (_root_.GradedFactorization.rankOne (arcQuotient n) (X 0 - X 1) (1 - n) (arcQuotient_mem n)
    (sub_mem_evenGrading n)).map joinEnds joinEnds_mem

/-- The differential of the closed arc takes `(f, g)` to `(0, (n + 1) xⁿ f)`. -/
theorem closedArc_mulVec (n : ℕ) (v : Fin 2 → MvPolynomial (Fin 1) ℚ) :
    (closedArc n).d.mulVec v = ![0, C (n + 1 : ℚ) * X 0 ^ n * v 0] := by
  have hd : (closedArc n).d = (!![0, 0; C (n + 1 : ℚ) * X 0 ^ n, 0] :
      Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) ℚ)) := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact map_zero joinEnds
    · show joinEnds (X 0 - X 1) = 0
      simp [joinEnds]
    · show joinEnds (arcQuotient n) = C (n + 1 : ℚ) * X 0 ^ n
      have : ∀ a ∈ Finset.range (n + 1), joinEnds (X 0 ^ a * X 1 ^ (n - a)) = X 0 ^ n := by
        intro a ha
        have h := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        simp [joinEnds, ← pow_add, Nat.add_sub_of_le h]
      rw [arcQuotient, map_sum, Finset.sum_congr rfl this]
      simp
    · exact map_zero joinEnds
  rw [hd]
  change (!![0, 0; C (n + 1 : ℚ) * X 0 ^ n, 0] :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) ℚ)).mulVec v = _
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `(0, q)` is a boundary exactly when `xⁿ` divides `q`. -/
theorem exists_closedArc_mulVec_eq_iff (n : ℕ) (q : MvPolynomial (Fin 1) ℚ) :
    (∃ u : Fin 2 → MvPolynomial (Fin 1) ℚ, (closedArc n).d.mulVec u =
      (![0, q] : Fin 2 → MvPolynomial (Fin 1) ℚ)) ↔
      ∀ b < n, coeff (Finsupp.single 0 b) q = 0 := by
  have hX : (X 0 ^ n : MvPolynomial (Fin 1) ℚ) = monomial (Finsupp.single 0 n) 1 :=
    X_pow_eq_monomial
  constructor
  · rintro ⟨u, hu⟩ b hb
    rw [closedArc_mulVec] at hu
    rw [← show C (n + 1 : ℚ) * X 0 ^ n * u 0 = q from congrFun hu (1 : Fin 2), mul_assoc,
      coeff_C_mul, hX, coeff_monomial_mul', if_neg, mul_zero]
    intro h
    have := h 0
    simp only [Finsupp.single_eq_same] at this
    omega
  · intro h
    obtain ⟨r, hr⟩ : monomial (Finsupp.single 0 n) 1 ∣ q := by
      rw [monomial_one_dvd_iff_modMonomial_eq_zero]
      ext s
      rw [coeff_zero]
      by_cases hs : Finsupp.single 0 n ≤ s
      · exact coeff_modMonomial_of_le q hs
      · rw [coeff_modMonomial_of_not_le q hs]
        have e : s = Finsupp.single 0 (s 0) := Finsupp.unique_single s
        rw [e]
        refine h _ (not_le.1 fun h' => hs ?_)
        rw [e]
        exact Finsupp.single_mono h'
    refine ⟨![C (n + 1 : ℚ)⁻¹ * r, 0], ?_⟩
    rw [closedArc_mulVec, hr, hX]
    have hn' : (n + 1 : ℚ) ≠ 0 := by positivity
    have e : C (n + 1 : ℚ) * monomial (Finsupp.single 0 n) 1 * (C (n + 1 : ℚ)⁻¹ * r) =
        monomial (Finsupp.single 0 n) 1 * r := by
      have : (C (n + 1 : ℚ) * C (n + 1 : ℚ)⁻¹ : MvPolynomial (Fin 1) ℚ) = 1 := by
        rw [← C_mul, mul_inv_cancel₀ hn', C_1]
      linear_combination monomial (Finsupp.single 0 n) 1 * r * this
    exact congrArg (fun q => (![0, q] : Fin 2 → MvPolynomial (Fin 1) ℚ)) e

end MatrixFactorization.Models
