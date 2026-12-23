import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Analysis.RadialScale
import Canon.Other.Proofs.Lemmas.Analysis.RadialSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.PushOff

/-!
# Squeezing three holes of the plane

A diffeomorphism of the plane supported in the discs of radius `1 / 2` about the three points
squeezes the discs of squared radius `1 / 6` about them into those of radius `1 / 10`.

## Main definitions

* `Canon.FourPuncturedSphere.holeSqueeze`: the diffeomorphism.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff InnerProductSpace Manifold

namespace Canon.FourPuncturedSphere

/-- The weight of the squeeze: one up to squared radius `1 / 5`, zero from `1 / 4` on. -/
def holeWeight (s : ℝ) : ℝ := Real.smoothTransition (5 - 20 * s)

/-- The squeeze about one point. -/
def squeezeAt (p w : ℂ) : ℂ := radialSqueeze (1 / 4) holeWeight p w

/-- The weight is a weight. -/
theorem isSqueezeWeight_holeWeight : IsSqueezeWeight holeWeight where
  contDiff := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))
  antitone := fun s t h => Real.smoothTransition.monotone (by linarith)
  nonneg _ := Real.smoothTransition.nonneg _
  le_one _ := Real.smoothTransition.le_one _

/-- The squeeze fixes what is at distance at least one half from its point, and the point. -/
theorem squeezeAt_eq_self {p w : ℂ} (h : w = p ∨ 1 / 2 ≤ ‖w - p‖) : squeezeAt p w = w := by
  rcases h with rfl | h
  · simp [squeezeAt, radialSqueeze]
  · have h0 : holeWeight (‖w - p‖ ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by nlinarith)
    simp [squeezeAt, radialSqueeze, squeezeFactor, h0]

/-- The squeeze takes no point away from its centre. -/
theorem norm_squeezeAt_sub_le (p w : ℂ) : ‖squeezeAt p w - p‖ ≤ ‖w - p‖ := by
  have hs : (0 : ℝ) ≤ ‖w - p‖ ^ 2 := sq_nonneg _
  have h1 : (1 / 4 : ℝ) / √(1 + ‖w - p‖ ^ 2) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 (by linarith))]
    linarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 1 + ‖w - p‖ ^ 2 by linarith)]
  have hf : squeezeFactor (1 / 4) holeWeight (‖w - p‖ ^ 2) ≤ 1 := by
    unfold squeezeFactor
    nlinarith [mul_le_mul_of_nonneg_left h1 (isSqueezeWeight_holeWeight.nonneg (‖w - p‖ ^ 2))]
  rw [squeezeAt, radialSqueeze, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (squeezeFactor_pos (by norm_num) isSqueezeWeight_holeWeight hs).le]
  exact mul_le_of_le_one_left (norm_nonneg _) hf

/-- The squeeze takes the disc of squared radius `1 / 6` into that of radius `1 / 10`. -/
theorem norm_squeezeAt_sub_le_of_le {p w : ℂ} (h : ‖w - p‖ ^ 2 ≤ 1 / 6) :
    ‖squeezeAt p w - p‖ ≤ 1 / 10 := by
  have h1 : holeWeight (‖w - p‖ ^ 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hs : 0 < √(1 + ‖w - p‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [squeezeAt, radialSqueeze, add_sub_cancel_left, norm_smul, squeezeFactor, h1, sub_self,
    zero_add, one_mul, Real.norm_of_nonneg (div_nonneg (by norm_num) hs.le), div_mul_eq_mul_div,
    div_le_iff₀ hs]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  linarith

/-- The three squeezes, one after another. -/
def squeezeHoles : ℂ → ℂ := squeezeAt (-1) ∘ squeezeAt 0 ∘ squeezeAt 1

/-- Near one of the points only its squeeze acts. -/
theorem squeezeHoles_of_norm_sub_lt {p w : ℂ} (hp : p ∈ points) (h : ‖w - p‖ < 1 / 2) :
    squeezeHoles w = squeezeAt p w := by
  obtain ⟨-, hsep⟩ := points_spacing hp
  have hs := norm_squeezeAt_sub_le p w
  have hfix : ∀ q ∈ points, q ≠ p → ∀ x, ‖x - p‖ < 1 / 2 → squeezeAt q x = x :=
    fun q hq hne x hx => squeezeAt_eq_self (.inr (by
      linarith [hsep q hq hne, norm_sub_le_norm_sub_add_norm_sub q x p, norm_sub_rev q x]))
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · rw [squeezeHoles, Function.comp_apply, Function.comp_apply,
      hfix 1 (by simp [points]) (by norm_num) w h, hfix 0 (by simp [points]) (by norm_num) w h]
  · rw [squeezeHoles, Function.comp_apply, Function.comp_apply,
      hfix 1 (by simp [points]) (by norm_num) w h,
      hfix (-1) (by simp [points]) (by norm_num) _ (hs.trans_lt h)]
  · rw [squeezeHoles, Function.comp_apply, Function.comp_apply,
      hfix 0 (by simp [points]) (by norm_num) _ (hs.trans_lt h),
      hfix (-1) (by simp [points]) (by norm_num) _ (hs.trans_lt h)]

/-- Far from the three points nothing moves. -/
theorem squeezeHoles_eq_self {w : ℂ} (h : ∀ p ∈ points, 1 / 2 ≤ ‖w - p‖) :
    squeezeHoles w = w := by
  rw [squeezeHoles, Function.comp_apply, Function.comp_apply,
    squeezeAt_eq_self (.inr (h 1 (by simp [points]))),
    squeezeAt_eq_self (.inr (h 0 (by simp [points]))),
    squeezeAt_eq_self (.inr (h (-1) (by simp [points])))]

/-- The squeeze about one point is smooth. -/
theorem contDiff_squeezeAt (p : ℂ) : ContDiff ℝ ∞ (squeezeAt p) := by
  have h := contDiff_radialSqueeze (P := ℝ) (V := ℂ) (γ := fun _ => holeWeight)
    (isSqueezeWeight_holeWeight.contDiff.comp contDiff_snd) (1 / 4) p
  have hc : ContDiff ℝ ∞ fun w : ℂ => ((0 : ℝ), w) := contDiff_const.prodMk contDiff_id
  have h' := h.comp hc
  simp only [Function.comp_def] at h'
  unfold squeezeAt
  exact h'

/-- The squeeze about one point is bijective. -/
theorem bijective_squeezeAt (p : ℂ) : Function.Bijective (squeezeAt p) := by
  have hw := isSqueezeWeight_holeWeight
  have h1 : Function.Injective (radialSqueeze (1 / 4 : ℝ) holeWeight p) :=
    injective_radialSqueeze (by norm_num) (by norm_num) hw p
  have h0 : ∀ s : ℝ, 1 / 4 ≤ s → holeWeight s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : Function.Surjective (radialSqueeze (1 / 4 : ℝ) holeWeight p) :=
    surjective_radialSqueeze hw (S := 1 / 4) (by norm_num) h0 p
  exact ⟨h1, h2⟩

/-- The squeeze about one point preserves orientation. -/
theorem det_fderiv_squeezeAt_pos (p w : ℂ) :
    0 < LinearMap.det (fderiv ℝ (squeezeAt p) w).toLinearMap :=
  det_pos_of_forall_inner_pos _ fun _ hv => inner_fderiv_radialSqueeze_pos (V := ℂ)
    (by norm_num) (by norm_num) isSqueezeWeight_holeWeight p w hv

/-- The three squeezes preserve orientation. -/
theorem det_fderiv_squeezeHoles_pos (w : ℂ) :
    0 < LinearMap.det (fderiv ℝ squeezeHoles w).toLinearMap := by
  have hd : ∀ p : ℂ, Differentiable ℝ (squeezeAt p) := fun p =>
    (contDiff_squeezeAt p).differentiable (by simp)
  rw [squeezeHoles, fderiv_comp w (hd _ _) ((hd 0).comp (hd 1) w),
    fderiv_comp w (hd 0 _) (hd 1 w), ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, LinearMap.det_comp]
  exact mul_pos (det_fderiv_squeezeAt_pos _ _)
    (mul_pos (det_fderiv_squeezeAt_pos _ _) (det_fderiv_squeezeAt_pos _ _))

/-- The three squeezes form a diffeomorphism of the plane. -/
theorem exists_holeSqueeze : ∃ Φ : ℂ ≃ₘ[ℝ] ℂ, ⇑Φ = squeezeHoles := by
  refine exists_diffeomorph_of_bijective
    ((contDiff_squeezeAt _).comp ((contDiff_squeezeAt _).comp (contDiff_squeezeAt _)))
    ((bijective_squeezeAt _).comp ((bijective_squeezeAt _).comp (bijective_squeezeAt _)))
    fun w => ?_
  exact (LinearMap.equivOfDetNeZero (fderiv ℝ squeezeHoles w).toLinearMap
    (det_fderiv_squeezeHoles_pos w).ne').injective

/-- The squeeze of the holes as a diffeomorphism. -/
def holeSqueeze : ℂ ≃ₘ[ℝ] ℂ := Classical.choose exists_holeSqueeze

/-- The diffeomorphism is the squeeze. -/
theorem coe_holeSqueeze : ⇑holeSqueeze = squeezeHoles := Classical.choose_spec exists_holeSqueeze

/-- The diffeomorphism fixes the three points and the point `2`. -/
theorem holeSqueeze_apply_point {p : ℂ} (hp : p = 2 ∨ p ∈ points) : holeSqueeze p = p := by
  rw [coe_holeSqueeze]
  rcases hp with rfl | hp
  · exact squeezeHoles_eq_self fun q hq => by
      linarith [(points_spacing hq).1, norm_le_norm_add_norm_sub' (2 : ℂ) q,
        show ‖(2 : ℂ)‖ = 2 by simp]
  · rw [squeezeHoles_of_norm_sub_lt hp (by simp), squeezeAt_eq_self (.inl rfl)]

/-- What lands in the disc of radius `33 / 20` off the discs of radius `1 / 10` comes from that
disc, off the discs of squared radius `1 / 6`. -/
theorem holeSqueeze_symm_mem {u : ℂ} (hu : ‖u‖ < 33 / 20)
    (hu' : ∀ p ∈ points, 1 / 10 < ‖u - p‖) :
    ‖holeSqueeze.symm u‖ < 33 / 20 ∧ ∀ p ∈ points, 1 / 6 < ‖holeSqueeze.symm u - p‖ ^ 2 := by
  set w := holeSqueeze.symm u
  have e : squeezeHoles w = u := by
    rw [← coe_holeSqueeze]; exact holeSqueeze.apply_symm_apply u
  by_cases h : ∃ p ∈ points, ‖w - p‖ < 1 / 2
  · obtain ⟨p, hp, h⟩ := h
    obtain ⟨hp1, hsep⟩ := points_spacing hp
    refine ⟨by linarith [norm_le_norm_add_norm_sub' w p], fun q hq => ?_⟩
    rcases eq_or_ne q p with rfl | hne
    · by_contra hn
      have := norm_squeezeAt_sub_le_of_le (not_lt.1 hn)
      rw [← squeezeHoles_of_norm_sub_lt hq h, e] at this
      linarith [hu' q hq]
    · nlinarith [hsep q hq hne, norm_sub_le_norm_sub_add_norm_sub q w p, norm_sub_rev q w]
  · push Not at h
    rw [squeezeHoles_eq_self h] at e
    exact ⟨e ▸ hu, fun q hq => by nlinarith [h q hq]⟩

end Canon.FourPuncturedSphere

end
