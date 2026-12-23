/-
The curvature for a multiple of a metric.
-/
import Canon.Lemmas.Links3.RicciFlow.IndexNotation
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CanonicalScaling

/-!
# Multiples of a Riemannian metric

If a metric `g` is multiplied by a positive number `c`, scalar curvatures are divided by `c`. Here
are the rules for the quantities that bound canonical neighbourhoods.

* `Published3.RicciFlow.scalarCurvatureAt_scaleMetric`, `sSup_scalarCurvatureAt_scaleMetric`,
  `gradientNormSqAt_scaleMetric`, `laplaceBeltrami_add_scaleMetric`.
-/

open Bundle Set
open scoped ContDiff Manifold

noncomputable section

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

open _root_.Riemannian (scaleMetric)
open Published3.Riemannian (gradientNormSqAt laplaceBeltrami ricciNormSqAt scalarCurvatureAt)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {c : ℝ} {U : Set M} {x y : M}

/-- The metric `b (c g)` is `(b c) g`. -/
theorem scaleMetric_scaleMetric {b : ℝ} (hb : 0 < b) (hc : 0 < c) :
    scaleMetric (scaleMetric g c) b = scaleMetric g (b * c) := by
  obtain ⟨G, _, _, _, _⟩ := g
  simp only [scaleMetric, hc, hb, mul_pos hb hc, dite_true]
  congr 1
  exact funext fun x => smul_smul b c (G x)

/-- The scalar curvature of `c g` is that of `g` divided by `c`. -/
theorem scalarCurvatureAt_scaleMetric (hc : 0 < c) (x : M) :
    scalarCurvatureAt (scaleMetric g c) x = c⁻¹ * scalarCurvatureAt g x := by
  rw [← scal_eq_scalarCurvatureAt, ← scal_eq_scalarCurvatureAt,
    _root_.Riemannian.Global.scal_scaleMetric hc]

/-- The supremum of the scalar curvature of `c g` is that of `g` divided by `c`. -/
theorem sSup_scalarCurvatureAt_scaleMetric (hc : 0 < c) :
    sSup (scalarCurvatureAt (scaleMetric g c) '' U) = c⁻¹ * sSup (scalarCurvatureAt g '' U) := by
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (inv_nonneg.2 hc.le), ← image_smul, image_image]
  exact congrArg sSup (image_congr fun x _ => scalarCurvatureAt_scaleMetric hc x)

/-- The gradient of the scalar curvature of `c g`. -/
theorem gradientNormSqAt_scaleMetric (hc : 0 < c) (x : M) :
    gradientNormSqAt (scaleMetric g c) (scalarCurvatureAt (scaleMetric g c)) x =
      c⁻¹ ^ 3 * gradientNormSqAt g (scalarCurvatureAt g) x := by
  have hs : scalarCurvatureAt (scaleMetric g c) =
      fun y => c⁻¹ * _root_.Riemannian.Global.scal g y :=
    funext fun y => by rw [scalarCurvatureAt_scaleMetric hc, scal_eq_scalarCurvatureAt]
  rw [← gradInner_eq_gradientNormSqAt, ← gradInner_eq_gradientNormSqAt, hs,
    _root_.Riemannian.Global.gradInner_scaleMetric _ hc,
    _root_.Riemannian.Global.gradInner_const_mul_self _ (_root_.Riemannian.Global.contMDiff_scal g),
    ← funext (scal_eq_scalarCurvatureAt g)]
  ring

/-- The derivative `ΔR + 2 |Ric|²` of the scalar curvature along the Ricci flow, for `c g`. -/
theorem laplaceBeltrami_add_scaleMetric (hc : 0 < c) (x : M) :
    laplaceBeltrami (scaleMetric g c) (scalarCurvatureAt (scaleMetric g c)) x +
        2 * ricciNormSqAt (scaleMetric g c) x =
      c⁻¹ ^ 2 * (laplaceBeltrami g (scalarCurvatureAt g) x + 2 * ricciNormSqAt g x) := by
  have hsm := _root_.Riemannian.Global.contMDiff_scal g
  have hs : scalarCurvatureAt (scaleMetric g c) =
      fun y => c⁻¹ * _root_.Riemannian.Global.scal g y :=
    funext fun y => by rw [scalarCurvatureAt_scaleMetric hc, scal_eq_scalarCurvatureAt]
  have hlap : _root_.Riemannian.Global.lap g (fun y => c⁻¹ * _root_.Riemannian.Global.scal g y) x =
      c⁻¹ * _root_.Riemannian.Global.lap g (_root_.Riemannian.Global.scal g) x :=
    _root_.Riemannian.Coord.lap_const_smul (chartAt (EuclideanSpace ℝ (Fin n)) x).open_target
      (_root_.Riemannian.Global.contDiffOn_comp_symm (chart_mem_atlas _ x) hsm)
      (_root_.Riemannian.Global.chartPt_mem x) c⁻¹
  rw [← ricNormSq_eq_ricciNormSqAt, ← ricNormSq_eq_ricciNormSqAt,
    _root_.Riemannian.Global.ricNormSq_scaleMetric _ hc, hs,
    ← lap_eq_laplaceBeltrami (scaleMetric g c)
      (f := fun y => c⁻¹ * _root_.Riemannian.Global.scal g y) (contMDiff_const.mul hsm),
    _root_.Riemannian.Global.lap_scaleMetric _ hc, hlap, ← funext (scal_eq_scalarCurvatureAt g),
    ← lap_eq_laplaceBeltrami _ hsm]
  ring

end Published3.RicciFlow
