import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# Cartan matrices are monotone

The Cartan matrix of a base is positive definite up to positive multiples of its columns, and its
entries off the diagonal are not positive. So a vector whose image has no negative entries has none
itself, and it is enough to look at the places where the vector is negative.

## Main result

* `MainEquivalence.nonneg_of_cartanMatrix_mulVec`: Cartan matrices are monotone.
-/

open Matrix

namespace MainEquivalence

variable {ι R X Y : Type*} [Finite ι] [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup X]
  [Module R X] [AddCommGroup Y] [Module R Y] {P : RootPairing ι R X Y} [P.IsCrystallographic]

/-- The Cartan matrix becomes positive definite if its columns are multiplied by the lengths of the
simple roots. -/
theorem exists_forall_cartanMatrix_mul_pos (b : P.Base) :
    ∃ d : b.support → ℤ, (∀ i, 0 < d i) ∧ ∀ w : b.support → ℤ, w ≠ 0 →
      0 < ∑ j, w j * ∑ i, b.cartanMatrix j i * d i * w i := by
  have := Fintype.ofFinite ι
  let B := P.posRootForm ℤ
  let e (i : b.support) := P.rootSpanMem ℤ i
  have hB (j i : b.support) : b.cartanMatrix j i * B.rootLength i = 2 * B.posForm (e j) (e i) := by
    apply FaithfulSMul.algebraMap_injective ℤ R
    rw [map_mul, map_mul, RootPairing.RootPositiveForm.algebraMap_posForm,
      RootPairing.RootPositiveForm.algebraMap_rootLength, map_ofNat]
    exact (congrArg (· * _) (P.algebraMap_pairingIn ℤ (j : ι) (i : ι))).trans
      (B.two_mul_apply_root_root (j : ι) (i : ι)).symm
  refine ⟨fun i ↦ B.rootLength i, fun i ↦ B.rootLength_pos i, fun w hw ↦ ?_⟩
  have hx : ∑ i, w i • e i ≠ 0 := fun h ↦
    hw (funext (Fintype.linearIndependent_iff.1 b.linearIndependentInt w h))
  have h : ∑ j, w j * ∑ i, b.cartanMatrix j i * B.rootLength i * w i =
      2 * B.posForm (∑ i, w i • e i) (∑ i, w i • e i) := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, hB]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h]
  exact mul_pos two_pos (P.posRootForm_posForm_pos_of_ne_zero ℤ hx)

/-- **Cartan matrices are monotone**: a vector whose image is not negative where its entries are
negative has no negative entries. -/
theorem nonneg_of_cartanMatrix_mulVec (b : P.Base) (v : b.support → ℚ)
    (h : ∀ j, v j < 0 → 0 ≤ (b.cartanMatrix.map (Int.cast : ℤ → ℚ) *ᵥ v) j) : 0 ≤ v := by
  obtain ⟨d, hd, hpos⟩ := exists_forall_cartanMatrix_mul_pos b
  have hd' i : (0 : ℚ) < d i := by exact_mod_cast hd i
  obtain ⟨⟨m, hm⟩, hz⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun i ↦ v i / d i
  choose z hz using hz
  have hm2 : (0 : ℚ) < m * m := mul_self_pos.2 (by exact_mod_cast nonZeroDivisors.ne_zero hm)
  obtain ⟨u, hu⟩ : ∃ u : b.support → ℤ, ∀ i, (d i : ℚ) * u i = m * m * v i := by
    refine ⟨fun i ↦ m * z i, fun i ↦ ?_⟩
    have := hz i
    simp only [eq_intCast, zsmul_eq_mul] at this
    rw [Int.cast_mul, this]
    field_simp [(hd' i).ne']
  have hneg i : u i < 0 → v i < 0 := fun h ↦ by
    have : (u i : ℚ) < 0 := by exact_mod_cast h
    nlinarith [hu i, hd' i]
  by_contra hv
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := 0)
    ((Finset.sum_const_zero).trans_lt (hpos (fun i ↦ max 0 (-u i)) fun h0 ↦ hv fun i ↦ by
      have h1 : (0 : ℚ) ≤ u i := by exact_mod_cast neg_nonpos.1 (max_eq_left_iff.1 (congrFun h0 i))
      have := mul_nonneg (hd' i).le h1
      rw [hu] at this
      exact nonneg_of_mul_nonneg_right this hm2))
  have hj' : u j < 0 := by
    by_contra h0
    simp [not_lt.1 h0] at hj
  refine (h j (hneg j hj')).not_gt ?_
  have h1 : 0 < ∑ i, b.cartanMatrix j i * d i * max 0 (-u i) :=
    (mul_pos_iff_of_pos_left (lt_max_of_lt_right (neg_pos.2 hj'))).1 hj
  have h2 : ∑ i, b.cartanMatrix j i * d i * u i ≤
      -∑ i, b.cartanMatrix j i * d i * max 0 (-u i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases eq_or_ne j i with rfl | hi
    · rw [max_eq_right (by omega)]
      simp
    · have := mul_nonpos_of_nonpos_of_nonneg (b.cartanMatrix_le_zero_of_ne j i hi) (hd i).le
      rcases le_total 0 (u i) with h | h
      · rw [max_eq_left (by omega)]
        nlinarith
      · rw [max_eq_right (by omega)]
        simp
  have h3 : (∑ i, b.cartanMatrix j i * d i * u i : ℤ) =
      m * m * (b.cartanMatrix.map (Int.cast : ℤ → ℚ) *ᵥ v) j := by
    simp only [Int.cast_sum, Int.cast_mul, mulVec, dotProduct, map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, hu]; ring
  have h4 : ((∑ i, b.cartanMatrix j i * d i * u i : ℤ) : ℚ) < 0 := by exact_mod_cast (by omega)
  rw [h3] at h4
  exact neg_of_mul_neg_right h4 hm2.le

end MainEquivalence
