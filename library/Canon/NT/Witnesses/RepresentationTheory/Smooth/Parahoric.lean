import Canon.RepresentationTheory.Smooth.Parahoric
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Normed.Group.Ultra

open Matrix MatrixGroups

namespace NT.Witnesses.RepresentationTheory.Smooth.Parahoric

variable (p : ℕ) [Fact p.Prime]

theorem norm_eq_one_of_norm_sub_one_lt {x : ℚ_[p]} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (show ‖x - 1‖ ≠ ‖(1 : ℚ_[p])‖ by rw [norm_one]; exact h.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h.le] at e

theorem norm_mul_sub_one_lt {x y : ℚ_[p]} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) :
    ‖x * y - 1‖ < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
  rwa [norm_mul, norm_eq_one_of_norm_sub_one_lt p hx, one_mul]

/-- `U_{α+m}`: upper unipotent matrices `(1 x; 0 1)` with `‖x‖ ≤ p^{-m}`. -/
def upperRootGroup (m : ℤ) : Subgroup SL(2, ℚ_[p]) where
  carrier := {g | g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 1 0 = 0 ∧ ‖g 0 1‖ ≤ (p : ℝ) ^ (-m)}
  mul_mem' := by
    rintro a b ⟨ha0, ha1, ha2, ha3⟩ ⟨hb0, hb1, hb2, hb3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two,
      ha0, ha1, ha2, hb0, hb1, hb2]
    refine ⟨by ring, by ring, by ring, ?_⟩
    rw [one_mul, mul_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb3 ha3)
  one_mem' := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_one, one_apply_eq, true_and]
    refine ⟨one_apply_ne (by decide), ?_⟩
    rw [one_apply_ne (by decide), norm_zero]
    exact zpow_nonneg (Nat.cast_nonneg p) _
  inv_mem' := by
    rintro a ⟨ha0, ha1, ha2, ha3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_inv, adjugate_fin_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, ha0, ha1, ha2,
      neg_zero, norm_neg]
    exact ⟨trivial, trivial, trivial, ha3⟩

/-- `U_{-α+m}`: lower unipotent matrices `(1 0; x 1)` with `‖x‖ ≤ p^{-m}`. -/
def lowerRootGroup (m : ℤ) : Subgroup SL(2, ℚ_[p]) where
  carrier := {g | g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 0 1 = 0 ∧ ‖g 1 0‖ ≤ (p : ℝ) ^ (-m)}
  mul_mem' := by
    rintro a b ⟨ha0, ha1, ha2, ha3⟩ ⟨hb0, hb1, hb2, hb3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two,
      ha0, ha1, ha2, hb0, hb1, hb2]
    refine ⟨by ring, by ring, by ring, ?_⟩
    rw [one_mul, mul_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha3 hb3)
  one_mem' := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_one, one_apply_eq, true_and]
    refine ⟨one_apply_ne (by decide), ?_⟩
    rw [one_apply_ne (by decide), norm_zero]
    exact zpow_nonneg (Nat.cast_nonneg p) _
  inv_mem' := by
    rintro a ⟨ha0, ha1, ha2, ha3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_inv, adjugate_fin_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, ha0, ha1, ha2,
      neg_zero, norm_neg]
    exact ⟨trivial, trivial, trivial, ha3⟩

/-- `A(R)^+`: diagonal matrices `diag(t, t⁻¹)` with `‖t - 1‖ < 1`, i.e. `t ∈ 1 + p𝒪`. -/
def torusPlus : Subgroup SL(2, ℚ_[p]) where
  carrier := {g | g 0 1 = 0 ∧ g 1 0 = 0 ∧ ‖g 0 0 - 1‖ < 1 ∧ ‖g 1 1 - 1‖ < 1}
  mul_mem' := by
    rintro a b ⟨ha0, ha1, ha2, ha3⟩ ⟨hb0, hb1, hb2, hb3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two,
      ha0, ha1, hb0, hb1, mul_zero, zero_mul, add_zero, zero_add]
    exact ⟨trivial, trivial, norm_mul_sub_one_lt p ha2 hb2, norm_mul_sub_one_lt p ha3 hb3⟩
  one_mem' := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_one, one_apply_eq, sub_self, norm_zero,
      zero_lt_one, and_true]
    exact ⟨one_apply_ne (by decide), one_apply_ne (by decide)⟩
  inv_mem' := by
    rintro a ⟨ha0, ha1, ha2, ha3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_inv, adjugate_fin_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, ha0, ha1, neg_zero]
    exact ⟨trivial, trivial, ha3, ha2⟩

variable {p} in
/-- Conjugation by a diagonal `g = diag(a, d)` fixes the diagonal of `h` and scales the
off-diagonal entries by `a²` and `d²`. -/
theorem conj_diag_apply {g : SL(2, ℚ_[p])} (h : SL(2, ℚ_[p])) (g01 : g 0 1 = 0)
    (g10 : g 1 0 = 0) :
    (g * h * g⁻¹) 0 0 = h 0 0 ∧ (g * h * g⁻¹) 1 1 = h 1 1 ∧
      (g * h * g⁻¹) 0 1 = g 0 0 ^ 2 * h 0 1 ∧ (g * h * g⁻¹) 1 0 = g 1 1 ^ 2 * h 1 0 := by
  have hdet : g 0 0 * g 1 1 = 1 := by
    have := g.2
    rw [det_fin_two] at this
    simpa [g01, g10] using this
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two,
    mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, g01, g10, neg_zero, mul_zero, zero_mul, add_zero, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h 0 0 * hdet
  · linear_combination h 1 1 * hdet
  · ring
  · ring

variable {p} in
theorem torusPlus_norm {g : SL(2, ℚ_[p])} (hg : g ∈ torusPlus p) :
    ‖g 0 0‖ = 1 ∧ ‖g 1 1‖ = 1 :=
  ⟨norm_eq_one_of_norm_sub_one_lt p hg.2.2.1, norm_eq_one_of_norm_sub_one_lt p hg.2.2.2⟩

theorem torusPlus_le_normalizer_upper (m : ℤ) :
    torusPlus p ≤ Subgroup.normalizer (upperRootGroup p m : Set SL(2, ℚ_[p])) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  obtain ⟨e00, e11, e01, e10⟩ := conj_diag_apply h hg.1 hg.2.1
  obtain ⟨n0, n1⟩ := torusPlus_norm hg
  have h1 : g 1 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  rw [e00, e11, e01, e10, norm_mul, norm_pow, n0, one_pow, one_mul, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 h1)]

theorem torusPlus_le_normalizer_lower (m : ℤ) :
    torusPlus p ≤ Subgroup.normalizer (lowerRootGroup p m : Set SL(2, ℚ_[p])) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  obtain ⟨e00, e11, e01, e10⟩ := conj_diag_apply h hg.1 hg.2.1
  obtain ⟨n0, n1⟩ := torusPlus_norm hg
  have h0 : g 0 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [n0]; exact one_ne_zero)
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  rw [e00, e11, e01, e10, norm_mul, norm_pow, n1, one_pow, one_mul, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 h0)]

theorem radius_succ_le (m : ℤ) : (p : ℝ) ^ (-(m + 1)) ≤ (p : ℝ) ^ (-m) :=
  zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

/-- The root-group data of `SL₂(ℚ_p)` for a prime `p`. -/
def sl2RootGroups : RootPairing.AffineRootGroups (ι := Bool) SL(2, ℚ_[p]) where
  rootGroup i m := if i then upperRootGroup p m else lowerRootGroup p m
  torusPlus := torusPlus p
  rootGroup_succ_le i m g hg := by
    cases i
    · exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.trans (radius_succ_le p m)⟩
    · exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.trans (radius_succ_le p m)⟩
  torusPlus_le_normalizer i m := by
    cases i
    · exact torusPlus_le_normalizer_lower p m
    · exact torusPlus_le_normalizer_upper p m

/-- The affine root groups `U_{±α+m}` and `A(R)^+` of `SL₂(ℚ₃)` (Clay, §3.2, Table 2): upper and
lower unipotent matrices with off-diagonal entry in `3^m ℤ₃`, and `diag(t, t⁻¹)`, `t ∈ 1 + 3ℤ₃`. -/
def sl2Q3RootGroups : RootPairing.AffineRootGroups (ι := Bool) SL(2, ℚ_[3]) :=
  sl2RootGroups 3

/-- Nondegeneracy: the filtration is strict, `(1 1; 0 1) ∈ U_{α+0} \ U_{α+1}` in `SL₂(ℚ₃)`. -/
theorem sl2Q3RootGroups_strict :
    ∃ g, g ∈ sl2Q3RootGroups.rootGroup true 0 ∧ g ∉ sl2Q3RootGroups.rootGroup true 1 := by
  refine ⟨⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, ?_⟩
    change ‖(1 : ℚ_[3])‖ ≤ _
    norm_num
  · rintro ⟨-, -, -, h⟩
    change ‖(1 : ℚ_[3])‖ ≤ _ at h
    norm_num at h

end NT.Witnesses.RepresentationTheory.Smooth.Parahoric
