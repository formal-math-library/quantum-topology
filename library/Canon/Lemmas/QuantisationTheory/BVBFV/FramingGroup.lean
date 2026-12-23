/-
The framing constants form a group of series.
-/
import Canon.Lemmas.PowerSeries.LogOf
import Canon.FieldTheoryResults.BVBFV.Conjugation

/-!
# The framing constants form a group

The series in `ħ` that start with a sign are closed under products and inverses, so that
multiplication by them is an action on states, the framing ambiguity.

## Main results

* `QuantisationTheory.BVBFV.mul_mem_framingConstants`,
  `QuantisationTheory.BVBFV.inv_mem_framingConstants`
* `QuantisationTheory.BVBFV.framingGroup`: the constants as a group of units.
* `QuantisationTheory.BVBFV.smul_eq_iff_of_mem_framingConstants`: states that differ by a framing
  constant differ by one in either order.
* `QuantisationTheory.BVBFV.mem_framingConstants_iff`: **they are exponentials**, up to sign.
-/

noncomputable section

namespace QuantisationTheory.BVBFV

open FieldTheoryResults.BVBFV

/-- One is a framing constant. -/
theorem one_mem_framingConstants : (1 : LaurentSeries ℂ) ∈ framingConstants :=
  ⟨fun e he => by simp [HahnSeries.coeff_one, he.ne], Or.inl (by simp)⟩

/-- A framing constant is a unit series of order zero. -/
theorem ne_zero_and_order_eq_zero {z : LaurentSeries ℂ} (hz : z ∈ framingConstants) :
    z ≠ 0 ∧ z.order = 0 := by
  have h0 : z.coeff 0 ≠ 0 := by rcases hz.2 with h | h <;> simp [h]
  refine ⟨fun h => h0 (by simp [h]), le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_⟩
  by_contra hlt
  exact HahnSeries.coeff_order_eq_zero.not.2 (fun h => h0 (by simp [h]))
    (hz.1 _ (not_le.1 hlt))

/-- The constant coefficient of a product of two series without negative powers. -/
theorem coeff_zero_mul {z w : LaurentSeries ℂ} (hz : ∀ e < 0, z.coeff e = 0)
    (hw : ∀ e < 0, w.coeff e = 0) : (z * w).coeff 0 = z.coeff 0 * w.coeff 0 := by
  rw [coeff_mul_eq_sum_Icc hz hw]
  simp

/-- **A product of framing constants is one.** -/
theorem mul_mem_framingConstants {z w : LaurentSeries ℂ} (hz : z ∈ framingConstants)
    (hw : w ∈ framingConstants) : z * w ∈ framingConstants := by
  refine ⟨fun e he => ?_, ?_⟩
  · rw [coeff_mul_eq_sum_Icc hz.1 hw.1, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  · rw [coeff_zero_mul hz.1 hw.1]
    rcases hz.2 with h | h <;> rcases hw.2 with h' | h' <;> simp [h, h']

/-- **The inverse of a framing constant is one.** -/
theorem inv_mem_framingConstants {z : LaurentSeries ℂ} (hz : z ∈ framingConstants) :
    z⁻¹ ∈ framingConstants := by
  obtain ⟨hne, hord⟩ := ne_zero_and_order_eq_zero hz
  have hord' : (z⁻¹).order = 0 := by
    have h := HahnSeries.order_mul hne (inv_ne_zero hne)
    rw [mul_inv_cancel₀ hne, HahnSeries.order_one, hord, zero_add] at h
    exact h.symm
  have hneg : ∀ e < 0, (z⁻¹).coeff e = 0 := fun e he =>
    HahnSeries.coeff_eq_zero_of_lt_order (hord'.symm ▸ he)
  refine ⟨hneg, ?_⟩
  have h := coeff_zero_mul hz.1 hneg
  rw [mul_inv_cancel₀ hne, HahnSeries.coeff_one, if_pos rfl] at h
  rcases hz.2 with h' | h' <;> rw [h'] at h
  · exact Or.inl (by simpa using h.symm)
  · exact Or.inr (by linear_combination h)

/-- **The framing constants as a subgroup of the units of Laurent series.** -/
def framingGroup : Subgroup (LaurentSeries ℂ)ˣ where
  carrier := {z | (z : LaurentSeries ℂ) ∈ framingConstants}
  mul_mem' hz hw := by
    simp only [Set.mem_ofPred_eq, Units.val_mul]
    exact mul_mem_framingConstants hz hw
  one_mem' := one_mem_framingConstants
  inv_mem' hz := by
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val]
    exact inv_mem_framingConstants hz

/-- States that differ by a framing constant differ by one in the other order. -/
theorem smul_eq_iff_of_mem_framingConstants {X : Type*} (ψ ψ' : X → LaurentSeries ℂ) :
    (∃ z ∈ framingConstants, z • ψ' = ψ) ↔ ∃ z ∈ framingConstants, z • ψ = ψ' := by
  suffices h : ∀ ψ ψ' : X → LaurentSeries ℂ,
      (∃ z ∈ framingConstants, z • ψ' = ψ) → ∃ z ∈ framingConstants, z • ψ = ψ' from
    ⟨h ψ ψ', h ψ' ψ⟩
  rintro ψ ψ' ⟨z, hz, rfl⟩
  exact ⟨z⁻¹, inv_mem_framingConstants hz, by
    rw [smul_smul, inv_mul_cancel₀ (ne_zero_and_order_eq_zero hz).1, one_smul]⟩

/-- **The framing constants are the exponentials of series in `ħ` without constant term**, up to
sign. -/
theorem mem_framingConstants_iff {z : LaurentSeries ℂ} :
    z ∈ framingConstants ↔ ∃ f : PowerSeries ℂ, f.constantCoeff = 0 ∧
      (z = HahnSeries.ofPowerSeries ℤ ℂ ((PowerSeries.exp ℂ).subst f) ∨
        z = -HahnSeries.ofPowerSeries ℤ ℂ ((PowerSeries.exp ℂ).subst f)) := by
  have key : ∀ w : LaurentSeries ℂ, ((∀ e < 0, w.coeff e = 0) ∧ w.coeff 0 = 1) ↔
      ∃ f : PowerSeries ℂ, f.constantCoeff = 0 ∧
        w = HahnSeries.ofPowerSeries ℤ ℂ ((PowerSeries.exp ℂ).subst f) := by
    refine fun w => ⟨fun ⟨hneg, h0⟩ => ?_, ?_⟩
    · have hg : (PowerSeries.mk fun k : ℕ => w.coeff k).constantCoeff = 1 := by simpa using h0
      refine ⟨_, PowerSeries.constantCoeff_logOf hg, HahnSeries.ext (funext fun e => ?_)⟩
      rw [PowerSeries.exp_subst_logOf hg, PowerSeries.coeff_coe]
      split_ifs with he
      · exact hneg e he
      · simp [abs_of_nonneg (not_lt.1 he)]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun e he => by rw [PowerSeries.coeff_coe, if_pos he], ?_⟩
      rw [PowerSeries.coeff_coe, if_neg (lt_irrefl 0), Int.natAbs_zero,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp_subst hf]
  simp only [and_or_left, exists_or, ← neg_eq_iff_eq_neg, ← key]
  simp [framingConstants, neg_eq_iff_eq_neg, and_or_left]

end QuantisationTheory.BVBFV

end
