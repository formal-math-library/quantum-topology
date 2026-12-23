/-
Velocities of a pair of points in a cluster at a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamScales
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.ThomBound

/-!
# Velocities of a pair at a seam

A velocity which respects the scales moves the separation of two points, their heights and the
width by one multiple of themselves up to a bounded multiple of the largest of them; so it does
with the profiles of the heights, which are homogeneous.  Difference quotients of a map in
coordinates scaled around a point tend to the derivatives at the point, with errors proportional
to the separation and to the deviation of the velocity from scaling.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_pair_scaling`
* `QuantisationTheory.BVBFV.ClusterLimit.hasFDerivAt_profile`, `abs_profileVelocity_le`
* `QuantisationTheory.BVBFV.ClusterLimit.norm_differenceQuotient_sub_le`,
  `norm_velocityQuotient_sub_le`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter BVBFV
open QuantisationTheory.BVBFV.SeamRegularisation

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {J K : Type*}
  {H : J → X →L[ℝ] ℝ} {D : K → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}

/-- The scale of a pair: the largest of separation, heights and width. -/
def pairScale (H : J → X →L[ℝ] ℝ) (D : K → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (a : K)
    (j k : J) (z : X) (h : ℝ) : ℝ :=
  max (max (coordinateNorm (D a z)) h) (max |H j z| |H k z|)

/-- **A tame velocity scales a pair.** -/
theorem exists_pair_scaling {C : ℝ} {z : X} {h : ℝ} {v : X × ℝ} (hC : 0 ≤ C) (hh : 0 < h)
    (hv : IsSeamTame H D C z h v) (a : K) (j k : J) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam * pairScale H D a j k z h ≤ C ∧
      |v.2 - lam * h| ≤ 2 * C * pairScale H D a j k z h ∧
      |H j v.1 - lam * H j z| ≤ 2 * C * pairScale H D a j k z h ∧
      |H k v.1 - lam * H k z| ≤ 2 * C * pairScale H D a j k z h ∧
      coordinateNorm (D a v.1 - lam • D a z) ≤ 2 * C * pairScale H D a j k z h := by
  obtain ⟨-, -, σ, lam, hlam, hσ, -, hw1, hw2, hH, hD⟩ := hv
  set m := pairScale H D a j k z h with hm
  have hwm : h ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hdm : coordinateNorm (D a z) ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hjm : |H j z| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hkm : |H k z| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hCm : 0 ≤ C * m := mul_nonneg hC (hh.le.trans hwm)
  rcases le_or_gt m σ with hle | hgt
  · refine ⟨lam, hlam, (mul_le_mul_of_nonneg_left hle hlam).trans hσ, ?_, ?_, ?_, ?_⟩
    · rw [hw1 (hwm.trans hle), sub_self, abs_zero]; linarith
    · rw [(hH j).1 (hjm.trans hle), sub_self, abs_zero]; linarith
    · rw [(hH k).1 (hkm.trans hle), sub_self, abs_zero]; linarith
    · rw [(hD a).1 (hdm.trans hle), sub_self]
      simp only [coordinateNorm, map_zero, norm_zero]; linarith
  have hlσ : lam * σ ≤ C * m := by
    simp only [hm, pairScale, lt_max_iff] at hgt
    rcases hgt with (h1 | h1) | (h1 | h1)
    · exact ((hD a).2 h1).2.trans (mul_le_mul_of_nonneg_left hdm hC)
    · exact (hw2 h1).2.trans (mul_le_mul_of_nonneg_left hwm hC)
    · exact ((hH j).2 h1).2.trans (mul_le_mul_of_nonneg_left hjm hC)
    · exact ((hH k).2 h1).2.trans (mul_le_mul_of_nonneg_left hkm hC)
  have hsmall : ∀ {x : ℝ}, 0 ≤ x → x ≤ σ → lam * x ≤ 2 * C * m := fun {x} _ hx1 =>
    ((mul_le_mul_of_nonneg_left hx1 hlam).trans hlσ).trans (by linarith)
  have hlarge : ∀ {x y : ℝ}, x ≤ C * y → y ≤ m → x ≤ 2 * C * m := fun hx hy =>
    (hx.trans (mul_le_mul_of_nonneg_left hy hC)).trans (by linarith)
  have hcoord : ∀ i : J, |H i z| ≤ m → |H i v.1| ≤ 2 * C * m := fun i him => by
    rcases le_or_gt |H i z| σ with h1 | h1
    · rw [(hH i).1 h1, abs_mul, abs_of_nonneg hlam]
      exact hsmall (abs_nonneg _) h1
    · exact hlarge ((hH i).2 h1).1 him
  refine ⟨0, le_rfl, by rw [zero_mul]; exact hC, ?_, ?_, ?_, ?_⟩
  · rw [zero_mul, sub_zero]
    rcases le_or_gt h σ with h1 | h1
    · rw [hw1 h1, abs_of_nonneg (mul_nonneg hlam hh.le)]
      exact hsmall hh.le h1
    · exact hlarge (hw2 h1).1 hwm
  · rw [zero_mul, sub_zero]; exact hcoord j hjm
  · rw [zero_mul, sub_zero]; exact hcoord k hkm
  · rw [zero_smul, sub_zero]
    rcases le_or_gt (coordinateNorm (D a z)) σ with h1 | h1
    · refine coordinateNorm_le fun i => ?_
      rw [(hD a).1 h1, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hlam]
      exact (mul_le_mul_of_nonneg_left (abs_apply_le_coordinateNorm _ i) hlam).trans
        (hsmall (norm_nonneg _) h1)
    · exact hlarge ((hD a).2 h1).1 hdm

/-- The derivative of the profile in width and height. -/
theorem hasFDerivAt_profile {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => profile p.1 p.2)
      (homogeneityDefect (t / σ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv unitProfile (t / σ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, t) := by
  have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (σ, t) :=
    hasFDerivAt_fst
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (Real.log p.1, p.2))
      ((σ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (σ, t) :=
    (hf.log hσ.ne').prodMk hasFDerivAt_snd
  have h2 := HasFDerivAt.comp (g := fun p : ℝ × ℝ => profile (Real.exp p.1) p.2) (σ, t)
    (hasFDerivAt_expProfile (Real.log σ) t) h1
  rw [Real.exp_log hσ] at h2
  refine (h2.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hσ)] with p hp
    simp only [Function.comp_apply, Real.exp_log hp]
  · ext <;> simp [hσ.ne', mul_comm σ]

/-- The rate of change of a profile along a velocity of width and height. -/
def profileVelocity (σ t σ' t' : ℝ) : ℝ :=
  homogeneityDefect (t / σ) * σ' + deriv unitProfile (t / σ) * t'

/-- **It deviates from scaling by no more than width and height do.** -/
theorem abs_profileVelocity_le {C : ℝ} (hC : ∀ u, |homogeneityDefect u| ≤ C) {σ : ℝ} (hσ : 0 < σ)
    (t σ' t' lam : ℝ) :
    |profileVelocity σ t σ' t' - lam * profile σ t| ≤
      C * |σ' - lam * σ| + |t' - lam * t| := by
  have h : profileVelocity σ t σ' t' - lam * profile σ t =
      homogeneityDefect (t / σ) * (σ' - lam * σ) + deriv unitProfile (t / σ) * (t' - lam * t) := by
    simp only [profileVelocity, profile, homogeneityDefect]
    field_simp
    ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_deriv_unitProfile_le _)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {s : Set E} {G : E → F} {G' : E → E →L[ℝ] F}
  {G'' : E → E →L[ℝ] E →L[ℝ] F} {w a b : E} {r : ℝ}

/-- The scaled difference of values tends to the derivative applied to the separation. -/
theorem norm_differenceQuotient_sub_le (hs : Convex ℝ s)
    (hG : ∀ x ∈ s, HasFDerivWithinAt G (G' x) s x) {η : ℝ} (hη : ∀ x ∈ s, ‖G' x - G' w‖ ≤ η)
    (ha : a ∈ s) (hb : b ∈ s) (hr : 0 < r) {d : E} (hd : a - b = r • d) :
    ‖r⁻¹ • (G a - G b) - G' w d‖ ≤ η * ‖d‖ := by
  have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' hG hη hb ha
  rw [hd, map_smul, norm_smul, Real.norm_of_nonneg hr.le] at h
  rw [show r⁻¹ • (G a - G b) - G' w d = r⁻¹ • (G a - G b - r • G' w d) by
    rw [smul_sub r⁻¹ (G a - G b), inv_smul_smul₀ hr.ne'], norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hr.le)).trans_eq (by field_simp)

/-- **The scaled difference of velocities, less the scaling, tends to the derivatives at `w`.** -/
theorem norm_velocityQuotient_sub_le (hs : Convex ℝ s)
    (hG : ∀ x ∈ s, HasFDerivWithinAt G (G' x) s x)
    (hG' : ∀ x ∈ s, HasFDerivWithinAt G' (G'' x) s x) {L η δ : ℝ}
    (hL : ∀ x ∈ s, ‖G'' x‖ ≤ L) (hη : ∀ x ∈ s, ‖G'' x - G'' w‖ ≤ η) (hw : w ∈ s) (ha : a ∈ s)
    (hb : b ∈ s) (hδ : ‖a - w‖ ≤ δ) (hr : 0 < r) {d : E} (hd : a - b = r • d) (w' a' b' : E)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖r⁻¹ • (G' a (w' + r • a') - G' b (w' + r • b') - lam • (G a - G b)) -
        (G'' w d w' + G' w (a' - b' - lam • d))‖ ≤
      η * ‖d‖ * ‖w'‖ + L * δ * ‖a' - b' - lam • d‖ + L * r * ‖d‖ * ‖b'‖ +
        L * r * lam * ‖d‖ ^ 2 := by
  have hL0 : 0 ≤ L := le_trans (norm_nonneg (G'' w)) (hL w hw)
  have hL' : ∀ {x y : E}, x ∈ s → y ∈ s → ‖G' x - G' y‖ ≤ L * ‖x - y‖ := fun hx hy =>
    hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hG' hL hy hx
  have hab : ‖a - b‖ = r * ‖d‖ := by rw [hd, norm_smul, Real.norm_of_nonneg hr.le]
  have h2 : ‖r⁻¹ • (G' a - G' b) - G'' w d‖ ≤ η * ‖d‖ :=
    norm_differenceQuotient_sub_le hs hG' hη ha hb hr hd
  have hseg : ∀ x ∈ segment ℝ b a, ‖G' x - G' a‖ ≤ L * (r * ‖d‖) := fun x hx =>
    (hL' (hs.segment_subset hb ha hx) ha).trans (mul_le_mul_of_nonneg_left (by
      rw [← hab, norm_sub_rev a b]
      exact norm_sub_le_of_mem_segment (segment_symm ℝ b a ▸ hx)) hL0)
  have h3 : ‖r⁻¹ • (G a - G b) - G' a d‖ ≤ L * (r * ‖d‖) * ‖d‖ :=
    norm_differenceQuotient_sub_le (convex_segment b a)
      (fun x hx => (hG x (hs.segment_subset hb ha hx)).mono (hs.segment_subset hb ha))
      hseg (right_mem_segment ℝ b a) (left_mem_segment ℝ b a) hr hd
  have hid : r⁻¹ • (G' a (w' + r • a') - G' b (w' + r • b') - lam • (G a - G b)) -
        (G'' w d w' + G' w (a' - b' - lam • d)) =
      (r⁻¹ • (G' a - G' b) - G'' w d) w' + (G' a - G' w) (a' - b' - lam • d) +
        (G' a - G' b) b' - lam • (r⁻¹ • (G a - G b) - G' a d) := by
    simp only [map_add, map_smul, map_sub, smul_sub, smul_add, inv_smul_smul₀ hr.ne',
      sub_apply, FunLike.coe_smul, Pi.smul_apply]
    rw [smul_comm r⁻¹ lam (G a), smul_comm r⁻¹ lam (G b)]
    abel
  rw [hid]
  refine (norm_sub_le _ _).trans (add_le_add (norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_))
    ?_)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hL' ha hw).trans (mul_le_mul_of_nonneg_left hδ hL0)) (norm_nonneg _))
  · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (hL' ha hb).trans_eq (by rw [hab]; ring)
  · rw [norm_smul, Real.norm_of_nonneg hlam]
    exact (mul_le_mul_of_nonneg_left h3 hlam).trans_eq (by ring)

end QuantisationTheory.BVBFV.ClusterLimit

end
