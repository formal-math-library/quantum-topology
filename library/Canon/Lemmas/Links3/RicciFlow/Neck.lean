/-
Necks in terms of the shells between two spheres.
-/
import Canon.Lemmas.Riemannian.Surgery.Necks.Basic
import Canon.Published3.RicciFlow.Neck

/-!
# Necks and shells

The arguments about Ricci flow parametrise a neck by the shell `e^{-1/ε} < |y| < e^{1/ε}`, so they
count its length in radii of its sphere, while `Published3.RicciFlow.IsNeck` counts it in units in
which the scalar curvature is one. The two lengths differ by the factor `√2`.

* `Published3.RicciFlow.roundCylinder_eq_cylinder`: the metric of the round cylinder.
* `Published3.RicciFlow.standardNeck_eq_shell`: the standard neck is a shell.
* `Published3.RicciFlow.isNeck_of_surgery`, `Published3.RicciFlow.IsNeck.surgery`: an `ε`-neck of
  the arguments is an `ε`-neck of `Published3.RicciFlow.IsNeck`, and such an `ε`-neck is a
  `√2 ε`-neck of the arguments.
* `Published3.RicciFlow.IsNeck.abs_sub_le`: the metric of a neck against the round cylinder.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

/-- The two notations for the metric of the round cylinder agree. -/
theorem roundCylinder_eq_cylinder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (roundCylinder : E → E →L[ℝ] E →L[ℝ] ℝ) = _root_.Riemannian.Surgery.cylinder := rfl

variable {ε ε' : ℝ} {y : EuclideanSpace ℝ (Fin 3)}

/-- The standard neck is a shell between two spheres. -/
theorem standardNeck_eq_shell :
    standardNeck ε = _root_.Riemannian.Surgery.shell 3 (√2 * ε)⁻¹ := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have key (y : EuclideanSpace ℝ (Fin 3)) :
      √2 * |Real.log ‖y‖| < 1 / ε ↔ |Real.log ‖y‖| < (√2 * ε)⁻¹ := by
    rw [mul_inv, ← div_eq_inv_mul, lt_div_iff₀ h2, mul_comm, one_div]
  ext y
  rw [standardNeck, Set.mem_ofPred_eq, key, abs_lt]
  constructor
  · intro h
    have hp := norm_pos_iff.2 h.1
    exact ⟨(Real.lt_log_iff_exp_lt hp).1 h.2.1, (Real.log_lt_iff_lt_exp hp).1 h.2.2⟩
  · intro h
    have h0 : y ≠ 0 := _root_.Riemannian.Surgery.ne_zero_of_mem_shell h
    have hp := norm_pos_iff.2 h0
    exact ⟨h0, (Real.lt_log_iff_exp_lt hp).2 h.1, (Real.log_lt_iff_lt_exp hp).2 h.2⟩

/-- A standard neck of worse quality is shorter. -/
theorem standardNeck_subset (h0 : 0 < ε) (h : ε ≤ ε') : standardNeck ε' ⊆ standardNeck ε :=
  fun _ hy => ⟨hy.1, hy.2.trans_le (one_div_le_one_div_of_le h0 h)⟩

/-- The unit sphere is the middle sphere of every standard neck. -/
theorem mem_standardNeck_of_norm_eq_one (h0 : 0 < ε) (hy : ‖y‖ = 1) : y ∈ standardNeck ε :=
  ⟨norm_ne_zero_iff.1 (hy ▸ one_ne_zero), by
    rw [hy, Real.log_one, abs_zero, mul_zero]; exact one_div_pos.2 h0⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {Q : ℝ} {φ : EuclideanSpace ℝ (Fin 3) → M} {x : M}

/-- A neck of the arguments is one of `Published3.RicciFlow.IsNeck`, of the same quality. -/
theorem isNeck_of_surgery (h : _root_.Riemannian.Surgery.IsNeck g ε Q φ) : IsNeck g ε Q φ := by
  have h1 : ε ≤ √2 * ε := le_mul_of_one_le_left h.quality_pos.le (Real.one_le_sqrt.2 one_le_two)
  have hs : standardNeck ε ⊆ _root_.Riemannian.Surgery.shell 3 ε⁻¹ := by
    rw [standardNeck_eq_shell]
    exact _root_.Riemannian.Surgery.shell_mono (inv_anti₀ h.quality_pos h1)
  refine ⟨h.quality_pos, h.scale_pos, h.contMDiffOn.mono hs, h.injOn.mono hs, fun y hy k hk => ?_⟩
  have h2 := h.close k (by rwa [← one_div]) y (hs hy)
  rwa [add_comm 2 k] at h2

/-- A neck of quality `ε` is one of the arguments, of quality `√2 ε`. -/
theorem IsNeck.surgery (h : IsNeck g ε Q φ) : _root_.Riemannian.Surgery.IsNeck g (√2 * ε) Q φ := by
  have h0 := h.quality_pos
  have h1 : ε ≤ √2 * ε := le_mul_of_one_le_left h0.le (Real.one_le_sqrt.2 one_le_two)
  refine ⟨h0.trans_le h1, h.scale_pos, standardNeck_eq_shell ▸ h.contMDiffOn,
    standardNeck_eq_shell ▸ h.injOn, fun k hk y hy => ?_⟩
  have h2 := h.close y (standardNeck_eq_shell ▸ hy) k (hk.trans (by
    rw [one_div]; exact inv_anti₀ h0 h1))
  rw [add_comm k 2] at h2
  exact h2.trans h1

/-- On a neck the rescaled metric is close to the round cylinder. -/
theorem IsNeck.abs_sub_le (h : IsNeck g ε Q φ) (hy : y ∈ standardNeck ε)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    |Q * Riemannian.pullbackMetric g φ y u v - roundCylinder y u v| ≤
      ε / ‖y‖ ^ 2 * ‖u‖ * ‖v‖ := by
  have h0 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy.1) 2
  have h1 := h.close y hy 0 (by simpa using h.quality_pos.le)
  rw [norm_iteratedFDeriv_zero, zero_add] at h1
  refine ((Q • Riemannian.pullbackMetric g φ y - roundCylinder y).le_opNorm₂ u v).trans ?_
  gcongr
  rwa [le_div_iff₀' h0]

end Published3.RicciFlow
