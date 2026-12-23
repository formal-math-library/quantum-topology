import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Sum

/-!
# Reversing the radius in the punctured unit ball

The map `t u ↦ (1 - t) u` of the punctured unit ball is a smooth involution that reverses
orientation.
-/

noncomputable section

open Set Metric Topology Module
open scoped Manifold ContDiff

namespace Canon

open PuncturedSum

variable (n : ℕ)

/-- The punctured unit ball. -/
def puncturedUnitBall : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 \ {0}

/-- The punctured unit ball is open. -/
theorem isOpen_puncturedUnitBall : IsOpen (puncturedUnitBall n) :=
  isOpen_ball.sdiff isClosed_singleton

variable {n}

/-- Reversal of the radius, `v ↦ ((1 - ‖v‖) / ‖v‖) v`. -/
def radiusFlip (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((1 - ‖v‖) / ‖v‖) • v

/-- The radius `r` becomes `1 - r`. -/
theorem norm_radiusFlip {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ puncturedUnitBall n) :
    ‖radiusFlip v‖ = 1 - ‖v‖ := by
  have h1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv.1
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv.2
  rw [radiusFlip, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h0.le),
    div_mul_cancel₀ _ h0.ne']

/-- Reversal of the radius keeps the punctured unit ball. -/
theorem radiusFlip_mem {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ puncturedUnitBall n) :
    radiusFlip v ∈ puncturedUnitBall n := by
  have h1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv.1
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv.2
  refine ⟨mem_ball_zero_iff.2 (by rw [norm_radiusFlip hv]; linarith), fun e => ?_⟩
  have := norm_radiusFlip hv
  rw [mem_singleton_iff.1 e, norm_zero] at this
  linarith

/-- Reversal of the radius is an involution of the punctured unit ball. -/
theorem radiusFlip_radiusFlip {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ puncturedUnitBall n) :
    radiusFlip (radiusFlip v) = v := by
  have h1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv.1
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv.2
  conv_lhs => rw [radiusFlip, norm_radiusFlip hv, radiusFlip, smul_smul, sub_sub_cancel]
  rw [div_mul_div_cancel₀ (by linarith : 1 - ‖v‖ ≠ 0), div_self h0.ne', one_smul]

/-- Reversal of the radius is smooth on the punctured unit ball. -/
theorem contDiffOn_radiusFlip : ContDiffOn ℝ ∞ radiusFlip (puncturedUnitBall n) := fun _ hv => by
  have hn : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖) _ := contDiffAt_norm ℝ hv.2
  exact (((contDiffAt_const.sub hn).div hn (norm_ne_zero_iff.2 hv.2)).smul
    contDiffAt_id).contDiffWithinAt

/-- Reversal of the radius is a diffeomorphism of the punctured unit ball. -/
theorem isLocalDiffeomorphAt_radiusFlip {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ puncturedUnitBall n) : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ radiusFlip v :=
  ⟨{ toFun := radiusFlip
     invFun := radiusFlip
     source := puncturedUnitBall n
     target := puncturedUnitBall n
     map_source' := fun _ => radiusFlip_mem
     map_target' := fun _ => radiusFlip_mem
     left_inv' := fun _ => radiusFlip_radiusFlip
     right_inv' := fun _ => radiusFlip_radiusFlip
     open_source := isOpen_puncturedUnitBall n
     open_target := isOpen_puncturedUnitBall n
     contMDiffOn_toFun := contDiffOn_radiusFlip.contMDiffOn
     contMDiffOn_invFun := contDiffOn_radiusFlip.contMDiffOn }, hv, fun _ _ => rfl⟩

/-- The pairs identified in a connected sum, through reversal of the radius. -/
theorem exists_radiusFlip_iff {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop} :
    (∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      P (t • u) ((1 - t) • u)) ↔ ∃ v ∈ puncturedUnitBall n, P v (radiusFlip v) := by
  constructor
  · rintro ⟨u, hu, t, ⟨ht0, ht1⟩, h⟩
    rw [mem_sphere_zero_iff_norm] at hu
    have hn : ‖t • u‖ = t := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht0.le]
    refine ⟨t • u, ⟨mem_ball_zero_iff.2 (hn.symm ▸ ht1), fun e => ?_⟩, ?_⟩
    · rw [mem_singleton_iff.1 e, norm_zero] at hn
      exact ht0.ne hn
    · rwa [radiusFlip, hn, smul_smul, div_mul_cancel₀ _ ht0.ne']
  · rintro ⟨v, hv, h⟩
    have h1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv.1
    have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv.2
    refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, h0.ne'], ‖v‖, ⟨h0, h1⟩, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul, smul_smul, ← div_eq_mul_inv]
    exact h

/-- Reversal of the radius reverses orientation. -/
theorem preservesOrientationAt_radiusFlip {m : ℕ} {v : V m} (hv : v ∈ puncturedUnitBall (m + 1)) :
    PreservesOrientationAt (standardOrientation (m + 1)) (-standardOrientation (m + 1))
      radiusFlip v := by
  have h1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv.1
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv.2
  have hg : HasDerivAt (fun r : ℝ => (1 - r) / r) ((-1 * ‖v‖ - (1 - ‖v‖) * 1) / ‖v‖ ^ 2) ‖v‖ :=
    ((hasDerivAt_id ‖v‖).const_sub 1).div (hasDerivAt_id ‖v‖) h0.ne'
  have hL : HasFDerivAt (radiusFlip (n := m + 1)) _ v := hasFDerivAt_radial m hv.2 hg
  refine (preservesOrientationAt_or_neg (bijective_differential
    (isLocalDiffeomorphAt_radiusFlip hv) (by simp))).resolve_left fun h => ?_
  unfold PreservesOrientationAt differential at h
  rw [hL.hasMFDerivAt.mfderiv] at h
  have hd := (preservesOrientation_self_iff_det_pos _ (euclideanOrientation (m + 1))).1 h
  erw [det_radial m (g := fun r : ℝ => (1 - r) / r) hv.2
    (div_ne_zero (by linarith) h0.ne')] at hd
  have e : (1 - ‖v‖) / ‖v‖ + (-1 * ‖v‖ - (1 - ‖v‖) * 1) / ‖v‖ ^ 2 * ‖v‖ = -1 := by
    field_simp
    ring
  simp only [e] at hd
  have : 0 < ((1 - ‖v‖) / ‖v‖) ^ m := pow_pos (div_pos (by linarith) h0) m
  linarith

end Canon
