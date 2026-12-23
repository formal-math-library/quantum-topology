/-
Charts of the plane: a shrinking that fixes a disc, and a round square.
-/
import Canon.Lemmas.Surface.PeripheralAroundChart
import Canon.Lemmas.Surface.PlanarSubset
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Shrinking the plane and rounding the square

## Main results

* `Manifold3.SeifertIsotopy.exists_planeShrink`: the plane in a disc, a smaller disc fixed.
* `Manifold3.SeifertIsotopy.exists_normHomeomorph`: a linear bijection rescaled to keep norms.
* `Manifold3.SeifertIsotopy.isOpenEmbedding_softSign`: the line in a bounded interval.
-/

open Set Function Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy

section Norm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (L : E ≃L[ℝ] F) (v : E)

/-- A linear bijection rescaled on each ray keeps the norm. -/
theorem norm_rayRescale : ‖(‖v‖ / ‖L v‖) • L v‖ = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (L.map_eq_zero_iff.not.2 hv))]

/-- The rescalings of a linear bijection and of its inverse are inverse to each other. -/
theorem rayRescale_symm_rayRescale :
    (‖(‖v‖ / ‖L v‖) • L v‖ / ‖L.symm ((‖v‖ / ‖L v‖) • L v)‖) •
      L.symm ((‖v‖ / ‖L v‖) • L v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have h1 : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h2 : 0 < ‖L v‖ := norm_pos_iff.2 (L.map_eq_zero_iff.not.2 hv)
    rw [norm_rayRescale, map_smul, L.symm_apply_apply, norm_smul, smul_smul,
      Real.norm_of_nonneg (by positivity),
      show ‖v‖ / (‖v‖ / ‖L v‖ * ‖v‖) * (‖v‖ / ‖L v‖) = 1 by field_simp, one_smul]

/-- The rescaling is continuous. -/
theorem continuous_rayRescale : Continuous fun v : E => (‖v‖ / ‖L v‖) • L v := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, map_zero, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_rayRescale, norm_zero] using (continuous_norm.tendsto (0 : E))
  · exact (continuous_norm.continuousAt.div
      (continuous_norm.comp L.continuous).continuousAt
      (norm_ne_zero_iff.2 (L.map_eq_zero_iff.not.2 hv))).smul L.continuous.continuousAt

include L in
/-- A homeomorphism of a normed space onto another that keeps the norm. -/
theorem exists_normHomeomorph : ∃ Q : E ≃ₜ F, ∀ v, ‖Q v‖ = ‖v‖ :=
  ⟨⟨⟨fun v => (‖v‖ / ‖L v‖) • L v, fun w => (‖w‖ / ‖L.symm w‖) • L.symm w,
    rayRescale_symm_rayRescale L, fun w => by simpa using rayRescale_symm_rayRescale L.symm w⟩,
    continuous_rayRescale L, continuous_rayRescale L.symm⟩, norm_rayRescale L⟩

end Norm

/-- The plane is embedded in the open disc of radius `b` with the closed disc of radius `a`
fixed. -/
theorem exists_planeShrink {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ μ : ℂ → ℂ, IsOpenEmbedding μ ∧ (∀ v, ‖μ v‖ < b) ∧ ∀ v, ‖v‖ ≤ a → μ v = v := by
  let ext : ℝ → ℝ := fun x => max 0 (x - a)
  let prof : ℝ → ℝ := fun x => min x (a + (b - a) * (ext x / (1 + ext x)))
  have hext : ∀ x, 0 ≤ ext x := fun x => le_max_left _ _
  have hfix : ∀ x, 0 ≤ x → x ≤ a → prof x = x := fun x _ hx => by
    simp [prof, ext, hx]
  have hbig : ∀ x, a ≤ x → a ≤ prof x ∧ prof x < b ∧
      prof x = min x (a + (b - a) * ((x - a) / (1 + (x - a)))) := by
    intro x hx
    have h1 : ext x = x - a := max_eq_right (sub_nonneg.2 hx)
    refine ⟨le_min hx ?_, (min_le_right _ _).trans_lt ?_, by simp only [prof, h1]⟩
    · have := div_nonneg (hext x) (by linarith [hext x] : (0 : ℝ) ≤ 1 + ext x)
      nlinarith
    · have := (div_lt_one (by linarith [hext x] : (0 : ℝ) < 1 + ext x)).2 (lt_one_add (ext x))
      nlinarith
  have hnn : ∀ x, 0 ≤ x → 0 ≤ prof x := fun x hx => (le_total x a).elim
    (fun h => (hfix x hx h).symm ▸ hx) (fun h => ha.le.trans (hbig x h).1)
  have hlt : ∀ x, 0 ≤ x → prof x < b := fun x hx => (le_total x a).elim
    (fun h => (hfix x hx h).symm ▸ h.trans_lt hab) (fun h => (hbig x h).2.1)
  have hmono : StrictMonoOn prof (Ici 0) := by
    intro x hx y hy hxy
    rcases le_or_gt y a with hya | hya
    · rw [hfix x hx (hxy.le.trans hya), hfix y hy hya]
      exact hxy
    have hy' := (hbig y hya.le).2.2
    have key : ∀ z : ℝ, 0 ≤ z → z / (1 + z) < 1 := fun z hz =>
      (div_lt_one (by linarith)).2 (by linarith)
    rcases le_or_gt x a with hxa | hxa
    · rw [hfix x hx hxa, hy']
      refine lt_min hxy ?_
      have : 0 < (y - a) / (1 + (y - a)) := div_pos (by linarith) (by linarith)
      nlinarith
    · rw [(hbig x hxa.le).2.2, hy']
      refine min_lt_min hxy ?_
      have : (x - a) / (1 + (x - a)) < (y - a) / (1 + (y - a)) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      nlinarith
  let μ : ℂ → ℂ := fun v => ((prof (max ‖v‖ a) / max ‖v‖ a : ℝ) : ℂ) * v
  have hpos : ∀ v : ℂ, 0 < max ‖v‖ a := fun v => ha.trans_le (le_max_right _ _)
  have hnorm : ∀ v, ‖μ v‖ = prof ‖v‖ := by
    intro v
    simp only [μ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hnn _ (hpos v).le) (hpos v).le)]
    rcases le_total ‖v‖ a with h | h
    · rw [max_eq_right h, hfix a ha.le le_rfl, div_self ha.ne', one_mul,
        hfix _ (norm_nonneg v) h]
    · rw [max_eq_left h, div_mul_cancel₀ _ (ha.trans_le h).ne']
  have hμfix : ∀ v, ‖v‖ ≤ a → μ v = v := fun v h => by
    simp [μ, max_eq_right h, hfix a ha.le le_rfl, ha.ne']
  have hμc : Continuous μ := by
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_id
    refine Continuous.div ?_ (by fun_prop) fun v => (hpos v).ne'
    have : Continuous prof := by
      refine continuous_id.min (continuous_const.add (continuous_const.mul ?_))
      refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
      have := hext x
      positivity
    exact this.comp (by fun_prop)
  have hμinj : Injective μ := by
    intro v w h
    have hn : ‖v‖ = ‖w‖ := hmono.injOn (norm_nonneg v) (norm_nonneg w) (by rw [← hnorm, h, hnorm])
    simp only [μ, hn] at h
    refine mul_left_cancel₀ ?_ h
    rw [Complex.ofReal_ne_zero]
    refine (div_pos ?_ (hpos w)).ne'
    rcases le_total ‖w‖ a with h' | h'
    · rw [max_eq_right h', hfix a ha.le le_rfl]; exact ha
    · exact ha.trans_le (hbig _ (le_max_right _ _)).1
  exact ⟨μ, Surface.isOpenEmbedding_of_injective_of_isPlanarAt Surface.isPlanarAt_complex hμc
    hμinj, fun v => hnorm v ▸ hlt _ (norm_nonneg v), hμfix⟩

/-- The line is embedded in the interval of radius `h` about `c`. -/
theorem isOpenEmbedding_softSign (c : ℝ) {h : ℝ} (hh : h ≠ 0) :
    IsOpenEmbedding fun y : ℝ => c + h * (y / (1 + |y|)) := by
  have h1 : IsOpenEmbedding fun y : ℝ => y / (1 + |y|) := by
    convert (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding using 1
    funext y
    simp [orderIsoIooNegOneOne]
    rfl
  exact ((Homeomorph.addLeft c).isOpenEmbedding.comp
    (Homeomorph.mulLeft₀ h hh).isOpenEmbedding).comp h1

/-- The soft sign lies strictly between `-1` and `1`. -/
theorem abs_softSign_lt_one (y : ℝ) : |y / (1 + |y|)| < 1 := by
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + |y| by positivity), div_lt_one (by positivity)]
  exact lt_one_add _

end Manifold3.SeifertIsotopy

end
