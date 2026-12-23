import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.Perm
import Canon.Lemmas.NilHecke.DotSquare

/-!
# The augmentation ideal of polynomials under `x ↦ x²`

For the derivation `D` with `D (X i) = X i ^ 2` there is an operator `L` of degree `-1` with
`D L - L D = 1 - ε`, where `ε` is the constant term
(`MvPolynomial.exists_commutator_eq_sub_constantCoeff`): on a monomial whose first variable `X t`
has exponent `m`, `L` is `-(X t)⁻¹` if `m ≥ 2` and `0` if `m = 1`. When the order of a group of
permutations of the variables is invertible, `L` can be made to commute with the group
(`MvPolynomial.exists_invariant_commutator_eq_sub_constantCoeff`). By the contraction of
`PComplex.sum_homotopy_of_commutator_eq_one` the constants are then homotopy equivalent, as a
`p`-complex, to the polynomials and to the invariant polynomials.
-/

open Finset

namespace MvPolynomial

variable {R σ : Type*} [CommRing R]

/-- The derivation that squares every variable on a monomial. -/
theorem derivation_monomial_of_sq [Fintype σ]
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} (hD : ∀ i, D (X i) = X i ^ 2)
    (m : σ →₀ ℕ) :
    D (monomial m 1) = ∑ i, m i • monomial (m + Finsupp.single i 1) 1 := by
  classical
  induction m using Finsupp.induction with
  | zero => simp [← C_apply]
  | single_add a b f ha _ ih =>
    have hone : ∀ b : ℕ, D (monomial (Finsupp.single a b) 1) =
        b • monomial (Finsupp.single a b + Finsupp.single a 1) 1 := by
      intro b
      rw [← X_pow_eq_monomial, Derivation.leibniz_pow, hD, ← Finsupp.single_add,
        ← X_pow_eq_monomial]
      rcases b with _ | b
      · simp
      · rw [smul_eq_mul, ← pow_add, Nat.add_sub_cancel]
    rw [← one_mul (1 : R), ← monomial_mul, Derivation.leibniz, ih, hone, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum, mul_one]
    simp only [mul_smul_comm, monomial_mul, mul_one, Finsupp.add_apply, add_smul,
      Finset.sum_add_distrib]
    rw [add_comm (Finset.sum _ _) _]
    congr 1
    · rw [Finset.sum_eq_single a]
      · rw [Finsupp.single_eq_same]
        congr 2
        abel_nf
      · intro i _ hi
        simp [Finsupp.single_eq_of_ne hi]
      · simp
    · exact Finset.sum_congr rfl fun i _ => by rw [add_assoc]

variable [Fintype σ] [LinearOrder σ]

/-- For the derivation `D` that squares every variable there is `L` of degree `-1` with
`D L - L D = 1 - ε`, `ε` the constant term, and `L` zero on constants. -/
theorem exists_commutator_eq_sub_constantCoeff
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} (hD : ∀ i, D (X i) = X i ^ 2) :
    ∃ L : MvPolynomial σ R →ₗ[R] MvPolynomial σ R,
      (∀ P, D (L P) - L (D P) = P - C (constantCoeff P)) ∧ L 1 = 0 ∧
        ∀ d, ∀ P ∈ homogeneousSubmodule σ R d, L P ∈ homogeneousSubmodule σ R (d - 1) := by
  classical
  let φ : (σ →₀ ℕ) → MvPolynomial σ R := fun m => if h : m.support.Nonempty then
    (if m (m.support.min' h) = 1 then 0
      else -monomial (m - Finsupp.single (m.support.min' h) 1) 1) else 0
  let L := (basisMonomials σ R).constr R φ
  have hL (m : σ →₀ ℕ) : L (monomial m 1) = φ m := by
    rw [← congrFun (coe_basisMonomials σ R) m]
    exact Module.Basis.constr_basis _ _ _ _
  refine ⟨L, fun P => ?_, ?_, fun d P hP => ?_⟩
  · suffices h : D.toLinearMap.comp L - L.comp D.toLinearMap =
        LinearMap.id - (Algebra.linearMap R (MvPolynomial σ R)).comp (lcoeff R 0) by
      simpa [constantCoeff_eq, algebraMap_eq] using LinearMap.congr_fun h P
    refine (basisMonomials σ R).ext fun m => ?_
    simp only [coe_basisMonomials, LinearMap.sub_apply, LinearMap.comp_apply,
      Derivation.coeFn_coe, LinearMap.id_apply, lcoeff_apply,
      coeff_monomial, Algebra.linearMap_apply, algebraMap_eq]
    rw [derivation_monomial_of_sq hD m, map_sum, hL]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [φ]
    have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm
    rw [if_neg hm, C_0, sub_zero]
    set t := m.support.min' hne with ht
    have hmt : m t ≠ 0 := Finsupp.mem_support_iff.mp (m.support.min'_mem hne)
    have hlow : ∀ i, m i ≠ 0 → t ≤ i := fun i hi =>
      m.support.min'_le i (Finsupp.mem_support_iff.mpr hi)
    have hval : φ m = if m t = 1 then 0 else -monomial (m - Finsupp.single t 1) 1 := by
      exact dif_pos hne
    have hval' : ∀ i, m i ≠ 0 → φ (m + Finsupp.single i 1) =
        if (m + Finsupp.single i 1 : σ →₀ ℕ) t = 1 then 0
          else -monomial (m + Finsupp.single i 1 - Finsupp.single t 1) 1 := by
      intro i hi
      have hne' : (m + Finsupp.single i 1).support.Nonempty := ⟨t, by simp [hmt]⟩
      have ht' : (m + Finsupp.single i 1).support.min' hne' = t := by
        refine le_antisymm (Finset.min'_le _ _ (by simp [hmt]))
          (Finset.le_min' _ _ _ fun y hy => ?_)
        rcases eq_or_ne y i with rfl | hy'
        · exact hlow y hi
        · exact hlow y (by simpa [Finsupp.single_eq_of_ne hy'] using hy)
      exact (dif_pos hne').trans (by rw [ht'])
    have hterm : ∀ i, L (m i • monomial (m + Finsupp.single i 1) 1) =
        if i = t then -(m t • monomial m 1) else if m t = 1 then 0
          else -(m i • monomial (m - Finsupp.single t 1 + Finsupp.single i 1) 1) := by
      intro i
      rw [map_nsmul, hL]
      rcases eq_or_ne (m i) 0 with hi | hi
      · rcases eq_or_ne i t with rfl | hit
        · exact absurd hi hmt
        · simp [hi, hit]
      rw [hval' i hi]
      rcases eq_or_ne i t with rfl | hit
      · rw [Finsupp.add_apply, Finsupp.single_eq_same, if_neg (by omega), if_pos rfl,
          add_tsub_cancel_right, smul_neg]
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hit.symm, add_zero, if_neg hit]
        split_ifs with h1
        · rw [smul_zero]
        · rw [smul_neg, tsub_add_eq_add_tsub (Finsupp.single_le_iff.mpr (by omega))]
    rw [Finset.sum_congr rfl fun i _ => hterm i, hval, ← Finset.add_sum_erase _ _ (mem_univ t),
      if_pos rfl, Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1]
    split_ifs with h1
    · rw [h1]
      simp
    · rw [map_neg, derivation_monomial_of_sq hD, ← Finset.add_sum_erase _ _ (mem_univ t),
        Finset.sum_neg_distrib]
      have hrest : ∀ i ∈ univ.erase t, (m - Finsupp.single t 1 : σ →₀ ℕ) i = m i := fun i hi => by
        simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl fun i hi => by rw [hrest i hi],
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega)), Finsupp.tsub_apply,
        Finsupp.single_eq_same]
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m t by omega)
      rw [hc, Nat.add_sub_cancel_left, add_smul, one_smul]
      abel
  · rw [← C_1, C_apply, hL]
    simp [φ]
  · rw [P.as_sum, map_sum]
    refine sum_mem fun m hmP => ?_
    rw [← mul_one (coeff m P), ← smul_eq_mul, ← smul_monomial, map_smul, hL]
    refine Submodule.smul_mem _ _ ?_
    simp only [φ]
    split_ifs with h h1
    · exact zero_mem _
    · refine neg_mem ?_
      rw [mem_homogeneousSubmodule]
      refine isHomogeneous_monomial _ ?_
      have hle : Finsupp.single (m.support.min' h) 1 ≤ m := Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (m.support.min'_mem h)))
      have hdeg := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add, Finsupp.degree_single] at hdeg
      have : m.degree = d := by
        rw [hP.degree_eq_sum_deg_support hmP, Finsupp.degree_apply]
      omega
    · exact zero_mem _

/-- If the order of a group `G` of permutations of the variables is invertible, the operator `L`
with `D L - L D = 1 - ε` can be chosen to commute with `G`. -/
theorem exists_invariant_commutator_eq_sub_constantCoeff
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} (hD : ∀ i, D (X i) = X i ^ 2)
    (G : Subgroup (Equiv.Perm σ)) [Fintype G] (hG : IsUnit (Fintype.card G : R)) :
    ∃ L : MvPolynomial σ R →ₗ[R] MvPolynomial σ R,
      (∀ P, D (L P) - L (D P) = P - C (constantCoeff P)) ∧ L 1 = 0 ∧
        (∀ d, ∀ P ∈ homogeneousSubmodule σ R d, L P ∈ homogeneousSubmodule σ R (d - 1)) ∧
          ∀ g ∈ G, ∀ P, L (rename g P) = rename g (L P) := by
  obtain ⟨L, hL, hL1, hLd⟩ := exists_commutator_eq_sub_constantCoeff hD
  obtain ⟨u, hu⟩ := hG
  let M : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
    (↑u⁻¹ : R) • ∑ g : G, (rename (g : Equiv.Perm σ)).toLinearMap.comp
      (L.comp (rename ((g⁻¹ : G) : Equiv.Perm σ)).toLinearMap)
  have hM (P : MvPolynomial σ R) : M P = (↑u⁻¹ : R) •
      ∑ g : G, rename (g : Equiv.Perm σ) (L (rename ((g⁻¹ : G) : Equiv.Perm σ) P)) := by
    simp [M]
  have hren (g : G) (P : MvPolynomial σ R) :
      rename (g : Equiv.Perm σ) (rename ((g⁻¹ : G) : Equiv.Perm σ) P) = P := by
    rw [rename_rename, ← Equiv.Perm.coe_mul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one,
      Equiv.Perm.coe_one, rename_id_apply]
  refine ⟨M, fun P => ?_, ?_, fun d P hP => ?_, fun h hh P => ?_⟩
  · rw [hM, hM, Derivation.map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun g _ => by
        rw [derivation_rename_of_sq hD hD, ← derivation_rename_of_sq hD hD _ P, ← map_sub, hL,
          map_sub, hren, rename_C, constantCoeff_rename],
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, ← hu, smul_smul,
      u.inv_mul, one_smul]
  · simp [hM, hL1]
  · rw [hM]
    refine Submodule.smul_mem _ _ (sum_mem fun g _ => ?_)
    exact IsHomogeneous.rename_isHomogeneous (hLd d _ (IsHomogeneous.rename_isHomogeneous hP))
  · rw [hM, hM, map_smul, map_sum]
    refine congrArg _ (Fintype.sum_equiv (Equiv.mulLeft ⟨h, hh⟩⁻¹) _ _ fun g => ?_)
    simp only [Equiv.coe_mulLeft, rename_rename, ← Equiv.Perm.coe_mul]
    congr 2
    congr 1
    simp

end MvPolynomial
