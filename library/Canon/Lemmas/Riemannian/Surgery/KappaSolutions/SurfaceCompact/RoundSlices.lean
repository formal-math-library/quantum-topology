/-
Slices of compact two-dimensional kappa solutions are round, given limits of the normalised slices.
-/
import Canon.Lemmas.Riemannian.Surgery.Harnack.KappaSolution
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceCompact.Rounding
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceEntropy
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSlices.ScalarLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSlices.TypeOne

/-!
# Round slices

* `Riemannian.Global.hasConstantCurvature_of_scal_eq`: constant `R` gives constant curvature.
* `Riemannian.Global.surfaceHarnack_nonneg`: the trace Harnack inequality gives `Q ≥ 0`.
* `Riemannian.KappaSolutions.IsKappaSolution.exists_hasConstantCurvature_of_surface`: a compact
  kappa solution on a surface whose normalised integrals have limits as in
  `IsRicciFlowOn.scal_eq_of_entropy_limits` has slices of constant positive curvature.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Global

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}

/-- A surface with constant scalar curvature `R` has constant curvature `R / 2`. -/
theorem hasConstantCurvature_of_scal_eq {r : ℝ} (h : ∀ x, scal g x = r) :
    HasConstantCurvature g (r / 2) := fun e he y hy u v huv => by
  rw [Coord.sectionalCurvature_eq_half_scal (isMetricOn_chartMetric g he) hy huv,
    ← h (e.symm y), scal_eq g he (e.map_target hy), e.right_inv hy]

/-- The trace Harnack inequality makes `Q = Δ log R + R` nonnegative. -/
theorem surfaceHarnack_nonneg (hpos : ∀ x, 0 < scal g x) {x : M}
    (hH : gradInner g (scal g) (scal g) x ≤
      scal g x * (lap g (scal g) x + 2 * ricNormSq g x)) : 0 ≤ surfaceHarnack g x := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) x
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  set m := chartMetric g.inner e
  have hm : IsMetricOn m e.target := isMetricOn_chartMetric g he
  have hy : chartPt x ∈ e.target := chartPt_mem x
  have hx : e.symm (chartPt x) = x := e.left_inv (mem_chart_source _ x)
  have hpos' : 0 < Coord.scal m (chartPt x) := hpos x
  have hs : ∀ z ∈ e.target, scal g (e.symm z) = Coord.scal m z := fun z hz => by
    rw [scal_eq g he (e.map_target hz), e.right_inv hz]
  have hR := contMDiff_scal g
  rw [← hx, surfaceHarnack_symm hpos he hy]
  rw [← hx, gradInner_symm_eq g he hR hs hR hs hy, lap_symm_eq g he hR hs hy, hs _ hy,
    hx, ricNormSq, Coord.tensorInner_ric_self_eq (isMetricOn_chartG g x) (chartPt_mem x)] at hH
  change _ ≤ _ * (_ + 2 * (Coord.scal m (chartPt x) ^ 2 / 2)) at hH
  rw [Coord.lap_scal_eq hm hy hpos'] at hH
  have hd := Coord.differentiableAt_of_contDiffOn hm.isOpen (Coord.contDiffOn_scal hm) hy
  have hG : Coord.gradInner m (Coord.scal m) (Coord.scal m) (chartPt x) =
      Coord.scal m (chartPt x) ^ 2 * Coord.gradInner m (Real.log ∘ Coord.scal m)
        (Real.log ∘ Coord.scal m) (chartPt x) := by
    rw [Coord.gradInner_comp_left hd (Real.hasDerivAt_log hpos'.ne'),
      Coord.gradInner_comp_right hd (Real.hasDerivAt_log hpos'.ne')]
    field_simp
  rw [hG] at hH
  rw [Coord.harnackQuantity]
  by_contra h
  nlinarith [mul_pos (mul_pos hpos' hpos') (neg_pos.2 (not_le.1 h))]

end Global

namespace KappaSolutions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}

/-- **Compact kappa solutions on surfaces are round**, given limits of the normalised integrals. -/
theorem IsKappaSolution.exists_hasConstantCurvature_of_surface (h : IsKappaSolution κ g)
    (hlim : ∀ τ : ℕ → ℝ, Tendsto τ atTop atBot → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ a N Z q e : ℝ, 0 < a ∧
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
            Real.log ((∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0))) / a)))
    {t : ℝ} (ht : t ≤ 0) : ∃ k, 0 < k ∧ HasConstantCurvature (g t) k := by
  have hH := fun s (hs : s ≤ (0 : ℝ)) x => h.gradInner_scal_le (by norm_num) hs x
  have := isFiniteMeasure_volumeMeasure (g 0)
  have := Riemannian.isOpenPosMeasure_volumeMeasure (g 0)
  have hpos : ∀ s ≤ 0, ∀ x, 0 < Global.scal (g s) x := fun s hs x =>
    h.scal_pos_of_le_three (by norm_num) hs x
  have hcont := (Global.contMDiff_scal (g 0)).continuous
  have hc : 0 < ∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0)) :=
    integral_pos_of_integrable_nonneg_nonzero hcont
      (Global.integrable_of_hasCompactSupport (g 0) hcont (HasCompactSupport.of_compactSpace _))
      (fun x => (hpos 0 le_rfl x).le) (hpos 0 le_rfl (Classical.arbitrary M)).ne'
  obtain ⟨_, C, -, -, hC⟩ := h.exists_surface_bounds hc
    (fun s hs => h.flow.integral_scal_eq hs) (fun s hs => h.flow.area_eq hs)
  have hconst := h.flow.scal_eq_of_entropy_limits hpos
    (fun s hs x => Global.surfaceHarnack_nonneg (hpos s hs) (hH s hs x))
    (fun s hs => Global.integral_scal_mul_harnack_le (g s) (hpos s hs))
    (fun s hs x => (hC s hs x).2.1) hlim ht
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  exact ⟨_, half_pos (hpos t ht x₀),
    Global.hasConstantCurvature_of_scal_eq fun x => hconst x x₀⟩

end KappaSolutions

end Riemannian
