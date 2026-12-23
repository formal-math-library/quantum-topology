/-
Compact two-dimensional kappa solutions are round.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceCompact.Continuity
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceCompact.Invariance
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceCompact.RoundSlices
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSlices.Limit

/-!
# Compact surfaces

The slices at times tending to `-∞`, rescaled by `1/|t|`, have smooth limits; these carry the
normalised integrals to those of the limit, which is round when the rate of the entropy has no
excess there. So the entropy is minimal at all times.

* `Riemannian.KappaSolutions.IsKappaSolution.exists_limit_functionals`: the limits.
* `Riemannian.KappaSolutions.IsKappaSolution.exists_hasConstantCurvature_of_compactSpace`: the
  slices of a compact connected kappa solution on a surface have constant positive curvature.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter

set_option maxSynthPendingDepth 3

namespace Riemannian.KappaSolutions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}

/-- Along times tending to `-∞` a subsequence of the normalised integrals converges to those of a
closed surface, whose entropy is minimal when its rate has no excess. -/
theorem IsKappaSolution.exists_limit_functionals (h : IsKappaSolution κ g) {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop atBot) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a N Z q e : ℝ, 0 < a ∧
      Tendsto (fun k => (Riemannian.volumeMeasure (g (τ (φ k)))).real univ / -τ (φ k))
        atTop (𝓝 a) ∧
      Tendsto (fun k => (∫ x, Global.scal (g (τ (φ k))) x * Real.log (Global.scal (g (τ (φ k))) x)
          ∂(Riemannian.volumeMeasure (g (τ (φ k))))) +
        (∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0))) * Real.log (-τ (φ k)))
        atTop (𝓝 N) ∧
      Tendsto (fun k => -τ (φ k) * ∫ x, Global.scal (g (τ (φ k))) x *
          Global.surfaceHarnack (g (τ (φ k))) x ∂(Riemannian.volumeMeasure (g (τ (φ k)))))
        atTop (𝓝 Z) ∧
      Tendsto (fun k => τ (φ k) ^ 2 * ∫ x, Global.scal (g (τ (φ k))) x *
          Global.surfaceHarnack (g (τ (φ k))) x ^ 2 ∂(Riemannian.volumeMeasure (g (τ (φ k)))))
        atTop (𝓝 q) ∧
      Tendsto (fun k => τ (φ k) ^ 2 * ∫ x, Global.scal (g (τ (φ k))) x *
          Global.hessDefect (g (τ (φ k))) x ∂(Riemannian.volumeMeasure (g (τ (φ k)))))
        atTop (𝓝 e) ∧
      (q + e ≤ Z ^ 2 / (∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0))) →
        N ≤ (∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0))) *
          Real.log ((∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0))) / a)) := by
  have hpos : ∀ s ≤ 0, ∀ x, 0 < Global.scal (g s) x := fun s hs x =>
    h.scal_pos_of_le_three (by norm_num) hs x
  have := isFiniteMeasure_volumeMeasure (g 0)
  have := Riemannian.isOpenPosMeasure_volumeMeasure (g 0)
  have hcont := (Global.contMDiff_scal (g 0)).continuous
  have hc : 0 < ∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0)) :=
    integral_pos_of_integrable_nonneg_nonzero hcont
      (Global.integrable_of_hasCompactSupport (g 0) hcont (HasCompactSupport.of_compactSpace _))
      (fun x => (hpos 0 le_rfl x).le) (hpos 0 le_rfl (Classical.arbitrary M)).ne'
  obtain ⟨φ, H, _, _, _, _, _, _, _, gL, gH, Φ, hφ, hiso, hL, hconv⟩ :=
    h.exists_subseq_slices hc (fun s hs => h.flow.integral_scal_eq hs)
      (fun s hs => h.flow.area_eq hs) hτ
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have := isFiniteMeasure_volumeMeasure gL
  have := Riemannian.isOpenPosMeasure_volumeMeasure gL
  obtain ⟨tA, tc, tN, tZ, tq, te⟩ := Global.tendsto_surfaceFunctionals (h := gH) (l := atTop) hL
    fun e he => hconv e (IsManifold.subset_maximalAtlas he)
  have hev : ∀ᶠ k in atTop, τ (φ k) < 0 :=
    (hτ.comp hφ.tendsto_atTop).eventually (eventually_lt_atBot 0)
  have hfun := hev.mono fun k hk =>
    Global.surfaceFunctionals_of_isIsometry (inv_pos.2 (neg_pos.2 hk)) (hiso k) (hpos _ hk.le)
  have hev' := hev.and hfun
  refine ⟨φ, hφ, (Riemannian.volumeMeasure gL).real univ,
    ∫ x, Global.scal gL x * Real.log (Global.scal gL x) ∂(Riemannian.volumeMeasure gL),
    ∫ x, Global.scal gL x * Global.surfaceHarnack gL x ∂(Riemannian.volumeMeasure gL),
    ∫ x, Global.scal gL x * Global.surfaceHarnack gL x ^ 2 ∂(Riemannian.volumeMeasure gL),
    ∫ x, Global.scal gL x * Global.hessDefect gL x ∂(Riemannian.volumeMeasure gL),
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_lt_top _ _).ne,
    tA.congr' ?_, tN.congr' ?_, tZ.congr' ?_, tq.congr' ?_, te.congr' ?_, fun hqe => ?_⟩
  · filter_upwards [hev'] with k ⟨_, hk⟩
    rw [hk.1, div_eq_mul_inv, mul_comm]
  · filter_upwards [hev'] with k ⟨hk0, hk⟩
    rw [hk.2.2.1, h.flow.integral_scal_eq hk0.le, Real.log_inv]
    ring
  · filter_upwards [hev'] with k ⟨_, hk⟩
    rw [hk.2.2.2.1, inv_inv]
  · filter_upwards [hev'] with k ⟨_, hk⟩
    rw [hk.2.2.2.2.1, inv_inv, neg_sq]
  · filter_upwards [hev'] with k ⟨_, hk⟩
    rw [hk.2.2.2.2.2, inv_inv, neg_sq]
  · have hcL : ∫ x, Global.scal gL x ∂(Riemannian.volumeMeasure gL) =
        ∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0)) := by
      refine tendsto_nhds_unique tc (tendsto_const_nhds.congr' ?_)
      filter_upwards [hev'] with k ⟨hk0, hk⟩
      rw [hk.2.1, h.flow.integral_scal_eq hk0.le]
    rw [← hcL] at hqe ⊢
    exact Global.entropy_le_of_rate_le gL hL hqe

/-- **Compact kappa solutions on surfaces are round.** -/
theorem IsKappaSolution.exists_hasConstantCurvature_of_compactSpace (h : IsKappaSolution κ g)
    {t : ℝ} (ht : t ≤ 0) : ∃ k, 0 < k ∧ HasConstantCurvature (g t) k :=
  h.exists_hasConstantCurvature_of_surface (fun _ hτ => h.exists_limit_functionals hτ) ht

end Riemannian.KappaSolutions
