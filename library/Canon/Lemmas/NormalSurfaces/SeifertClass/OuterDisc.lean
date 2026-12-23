/-
The space outside a disc as the space less its centre.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Outside a disc

For an open embedding `J` of the plane the space less the point `J 0` is the space less the
closed disc of radius `R`, by a homeomorphism that moves nothing outside the open disc of any
larger radius `R'`.

## Main results

* `NormalSurfaces.SeifertClass.exists_homeomorph_compl_disc`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology

noncomputable section

namespace NormalSurfaces.SeifertClass

/-- The stretch of the punctured plane onto the plane less the disc of radius `R`, fixing what
lies outside radius `R'`. -/
def radialOut (R R' : ℝ) (z : ℂ) : ℂ := (max ‖z‖ (R + ‖z‖ * ((R' - R) / R')) / ‖z‖) • z

/-- The inverse stretch. -/
def radialIn (R R' : ℝ) (z : ℂ) : ℂ := (min ‖z‖ ((‖z‖ - R) * (R' / (R' - R))) / ‖z‖) • z

variable {R R' : ℝ}

/-- The norm of a stretch of a nonzero point. -/
theorem norm_smul_div_norm {z : ℂ} (hz : z ≠ 0) {s : ℝ} (hs : 0 ≤ s) : ‖(s / ‖z‖) • z‖ = s := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

variable (hR : 0 ≤ R) (hRR : R < R')
include hR hRR

/-- The stretched point lies outside the disc. -/
theorem lt_norm_radialOut {z : ℂ} (hz : z ≠ 0) : R < ‖radialOut R R' z‖ := by
  have h : 0 < ‖z‖ * ((R' - R) / R') :=
    mul_pos (norm_pos_iff.2 hz) (div_pos (sub_pos.2 hRR) (hR.trans_lt hRR))
  rw [radialOut, norm_smul_div_norm hz (le_max_of_le_left (norm_nonneg z))]
  exact lt_max_of_lt_right (lt_add_of_pos_right R h)

/-- Stretching back undoes stretching. -/
theorem radialIn_radialOut {z : ℂ} (hz : z ≠ 0) : radialIn R R' (radialOut R R' z) = z := by
  have hR' : 0 < R' := hR.trans_lt hRR
  have hd : 0 < R' - R := sub_pos.2 hRR
  set m := max ‖z‖ (R + ‖z‖ * ((R' - R) / R')) with hm
  have hm0 : 0 < m := lt_max_of_lt_left (norm_pos_iff.2 hz)
  have hn : ‖radialOut R R' z‖ = m := norm_smul_div_norm hz hm0.le
  have hmin : min m ((m - R) * (R' / (R' - R))) = ‖z‖ := by
    rcases le_total ‖z‖ R' with h | h
    · have e : ‖z‖ ≤ R + ‖z‖ * ((R' - R) / R') := by
        rw [← sub_nonneg]; field_simp; nlinarith
      rw [hm, max_eq_right e, add_sub_cancel_left, mul_assoc,
        show (R' - R) / R' * (R' / (R' - R)) = 1 by field_simp, mul_one, min_eq_right e]
    · have e : R + ‖z‖ * ((R' - R) / R') ≤ ‖z‖ := by
        rw [← sub_nonneg]; field_simp; nlinarith
      rw [hm, max_eq_left e, min_eq_left]
      rw [← sub_nonneg]; field_simp; nlinarith
  rw [radialIn, hn, hmin, radialOut, ← hm, smul_smul,
    div_mul_div_cancel₀ hm0.ne', div_self (norm_ne_zero_iff.2 hz), one_smul]

/-- A point outside the disc has positive stretched back norm. -/
theorem radialIn_ne_zero {z : ℂ} (hz : R < ‖z‖) : radialIn R R' z ≠ 0 := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans_lt hz)
  have : 0 < min ‖z‖ ((‖z‖ - R) * (R' / (R' - R))) := lt_min (norm_pos_iff.2 hz0)
    (mul_pos (sub_pos.2 hz) (div_pos (hR.trans_lt hRR) (sub_pos.2 hRR)))
  exact smul_ne_zero (div_pos this (norm_pos_iff.2 hz0)).ne' hz0

/-- Stretching undoes stretching back. -/
theorem radialOut_radialIn {z : ℂ} (hz : R < ‖z‖) : radialOut R R' (radialIn R R' z) = z := by
  have hR' : 0 < R' := hR.trans_lt hRR
  have hd : 0 < R' - R := sub_pos.2 hRR
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans_lt hz)
  set m := min ‖z‖ ((‖z‖ - R) * (R' / (R' - R))) with hm
  have hm0 : 0 < m := lt_min (norm_pos_iff.2 hz0) (mul_pos (sub_pos.2 hz) (div_pos hR' hd))
  have hn : ‖radialIn R R' z‖ = m := norm_smul_div_norm hz0 hm0.le
  have hmax : max m (R + m * ((R' - R) / R')) = ‖z‖ := by
    rcases le_total ‖z‖ R' with h | h
    · have e : (‖z‖ - R) * (R' / (R' - R)) ≤ ‖z‖ := by
        rw [← sub_nonneg]; field_simp; nlinarith
      rw [hm, min_eq_right e, mul_assoc,
        show R' / (R' - R) * ((R' - R) / R') = 1 by field_simp, mul_one, add_sub_cancel,
        max_eq_right e]
    · have e : ‖z‖ ≤ (‖z‖ - R) * (R' / (R' - R)) := by
        rw [← sub_nonneg]; field_simp; nlinarith
      rw [hm, min_eq_left e, max_eq_left]
      rw [← sub_nonneg]; field_simp; nlinarith
  rw [radialOut, hn, hmax, radialIn, ← hm, smul_smul,
    div_mul_div_cancel₀ hm0.ne', div_self (norm_ne_zero_iff.2 hz0), one_smul]

/-- Far out nothing moves. -/
theorem radialOut_eq_self {z : ℂ} (hz : R' ≤ ‖z‖) : radialOut R R' z = z := by
  have hR' : 0 < R' := hR.trans_lt hRR
  have e : R + ‖z‖ * ((R' - R) / R') ≤ ‖z‖ := by
    rw [← sub_nonneg]; field_simp; nlinarith
  rw [radialOut, max_eq_left e, div_self (hR'.trans_le hz).ne', one_smul]

omit hR hRR in
/-- The stretches are continuous away from the centre. -/
theorem continuousOn_radial :
    ContinuousOn (radialOut R R') {0}ᶜ ∧ ContinuousOn (radialIn R R') {0}ᶜ := by
  constructor <;>
  · refine ContinuousOn.smul (ContinuousOn.div ?_ continuous_norm.continuousOn
      fun z hz => norm_ne_zero_iff.2 hz) continuousOn_id
    fun_prop

variable {B : Type*} [TopologicalSpace B]

/-- A map of the plane read through an open embedding, extended by the identity. -/
def extendById (J : ℂ → B) (f : ℂ → ℂ) (b : B) : B :=
  open Classical in if b ∈ range J then J (f (Function.invFun J b)) else b

omit hR hRR [TopologicalSpace B] in
/-- The extension on the chart. -/
theorem extendById_apply {J : ℂ → B} (hJ : Function.Injective J) (f : ℂ → ℂ) (z : ℂ) :
    extendById J f (J z) = J (f z) := by
  rw [extendById, if_pos ⟨z, rfl⟩, Function.leftInverse_invFun hJ z]

omit hR hRR [TopologicalSpace B] in
/-- The extension is the identity where the map is. -/
theorem extendById_eq_self {J : ℂ → B} (hJ : Function.Injective J) {f : ℂ → ℂ} {K : Set ℂ}
    (hf : ∀ z ∉ K, f z = z) {b : B} (hb : b ∉ J '' K) : extendById J f b = b := by
  by_cases h : b ∈ range J
  · obtain ⟨z, rfl⟩ := h
    rw [extendById_apply hJ, hf z fun hz => hb ⟨z, hz, rfl⟩]
  · exact if_neg h

omit hR hRR in
/-- The extension is continuous. -/
theorem continuous_extendById [T2Space B] {J : ℂ → B} (hJ : IsOpenEmbedding J) {f : ℂ → ℂ}
    {s K : Set ℂ} (hK : IsCompact K) (hs : IsOpen s) (hf : ContinuousOn f s)
    (hfK : ∀ z ∉ K, f z = z) :
    ContinuousOn (extendById J f) (J '' s ∪ (J '' K)ᶜ) := by
  refine ContinuousOn.union_of_isOpen ?_ ?_ (hJ.isOpenMap _ hs)
    (hK.image hJ.continuous).isClosed.isOpen_compl
  · intro b hb
    obtain ⟨z, hz, rfl⟩ := hb
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hJ.continuousAt_iff]
    refine ((hJ.continuous.continuousAt).comp (hf.continuousAt (hs.mem_nhds hz))).congr ?_
    exact Filter.Eventually.of_forall fun w => (extendById_apply hJ.injective f w).symm
  · exact continuousOn_id.congr fun b hb => extendById_eq_self hJ.injective hfK hb

/-- **Outside a disc.** -/
theorem exists_homeomorph_compl_disc [T2Space B] {J : ℂ → B} (hJ : IsOpenEmbedding J) :
    ∃ h : ↥({J 0}ᶜ : Set B) ≃ₜ ↥((J '' closedBall 0 R)ᶜ),
      ∀ b : ↥({J 0}ᶜ : Set B), (b : B) ∉ J '' ball 0 R' → (h b : B) = b := by
  have hout : ∀ z ∉ ball (0 : ℂ) R', radialOut R R' z = z := fun z hz =>
    radialOut_eq_self hR hRR (by simpa using hz)
  have hin : ∀ z ∉ ball (0 : ℂ) R', radialIn R R' z = z := fun z hz => by
    have h : R' ≤ ‖z‖ := by simpa using hz
    conv_lhs => rw [← radialOut_eq_self hR hRR h]
    exact radialIn_radialOut hR hRR (norm_pos_iff.1 ((hR.trans_lt hRR).trans_le h))
  have hmem : ∀ b ∈ ({J 0}ᶜ : Set B), extendById J (radialOut R R') b ∈ (J '' closedBall 0 R)ᶜ := by
    rintro b hb ⟨w, hw, e⟩
    by_cases h : b ∈ J '' ball 0 R'
    · obtain ⟨z, -, rfl⟩ := h
      rw [extendById_apply hJ.injective] at e
      rw [hJ.injective e, mem_closedBall_zero_iff] at hw
      exact (lt_norm_radialOut hR hRR fun h => hb (by simp [h])).not_ge hw
    · rw [extendById_eq_self hJ.injective hout h] at e
      exact h ⟨w, closedBall_subset_ball hRR hw, e⟩
  have hmem' : ∀ b ∈ ((J '' closedBall 0 R)ᶜ : Set B),
      extendById J (radialIn R R') b ∈ ({J 0}ᶜ : Set B) := by
    rintro b hb (e : _ = J 0)
    by_cases h : b ∈ J '' ball 0 R'
    · obtain ⟨z, -, rfl⟩ := h
      rw [extendById_apply hJ.injective] at e
      refine radialIn_ne_zero hR hRR (lt_of_not_ge fun hle => hb ⟨z, ?_, rfl⟩) (hJ.injective e)
      exact mem_closedBall_zero_iff.2 hle
    · rw [extendById_eq_self hJ.injective hin h] at e
      exact h ⟨0, mem_ball_self (hR.trans_lt hRR), e.symm⟩
  refine ⟨{
    toFun := fun b => ⟨_, hmem b b.2⟩
    invFun := fun b => ⟨_, hmem' b b.2⟩
    left_inv := fun b => Subtype.ext ?_
    right_inv := fun b => Subtype.ext ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun b hb => extendById_eq_self hJ.injective hout hb⟩
  · show extendById J (radialIn R R') (extendById J (radialOut R R') b) = b
    by_cases h : (b : B) ∈ range J
    · obtain ⟨z, hz⟩ := h
      rw [← hz, extendById_apply hJ.injective, extendById_apply hJ.injective,
        radialIn_radialOut hR hRR fun h0 => b.2 (by rw [← hz, h0]; rfl)]
    · rw [extendById, extendById, if_neg h, if_neg h]
  · show extendById J (radialOut R R') (extendById J (radialIn R R') b) = b
    by_cases h : (b : B) ∈ range J
    · obtain ⟨z, hz⟩ := h
      rw [← hz, extendById_apply hJ.injective, extendById_apply hJ.injective,
        radialOut_radialIn hR hRR (lt_of_not_ge fun hle =>
          b.2 ⟨z, mem_closedBall_zero_iff.2 hle, hz⟩)]
    · rw [extendById, extendById, if_neg h, if_neg h]
  · refine Continuous.subtype_mk (ContinuousOn.comp_continuous (g := extendById J (radialOut R R'))
      (s := ({J 0}ᶜ : Set B)) ?_
      continuous_subtype_val fun b => b.2) _
    refine (continuous_extendById hJ (K := closedBall 0 R') (isCompact_closedBall _ _)
      isOpen_compl_singleton continuousOn_radial.1
      fun z hz => hout z fun h => hz (ball_subset_closedBall h)).mono fun b hb => ?_
    by_cases h : b ∈ J '' closedBall 0 R'
    · obtain ⟨z, -, rfl⟩ := h
      exact Or.inl ⟨z, fun h0 => hb (by rw [h0]; rfl), rfl⟩
    · exact Or.inr h
  · refine Continuous.subtype_mk (ContinuousOn.comp_continuous (g := extendById J (radialIn R R'))
      (s := ((J '' closedBall 0 R)ᶜ : Set B)) ?_
      continuous_subtype_val fun b => b.2) _
    refine (continuous_extendById hJ (K := closedBall 0 R') (isCompact_closedBall _ _)
      isOpen_compl_singleton continuousOn_radial.2
      fun z hz => hin z fun h => hz (ball_subset_closedBall h)).mono fun b hb => ?_
    by_cases h : b ∈ J '' closedBall 0 R'
    · obtain ⟨z, -, rfl⟩ := h
      exact Or.inl ⟨z, fun h0 => hb ⟨z, by simp [show z = 0 from h0, hR], rfl⟩, rfl⟩
    · exact Or.inr h

end NormalSurfaces.SeifertClass
