/-
Canonical neighbourhoods and scaling.
-/
import Canon.Lemmas.Riemannian.Global.Scaling
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceCompact.Invariance
import Canon.Lemmas.Riemannian.Surgery.Necks.PointedNecks

/-!
# Canonical neighbourhoods are invariant under scaling

A point with a canonical neighbourhood for the metric `c g` has one for `g`, with the same quality
and constant: the scale of a neck is multiplied by `c`, the three kinds of neighbourhood and the
two bounds on the derivatives of the scalar curvature are homogeneous.

* `Riemannian.Global.lap_scaleMetric`, `ricNormSq_scaleMetric`.
* `Riemannian.Surgery.IsNeckCentre.of_scaleMetric`, `IsCapPoint.of_scaleMetric`,
  `IsPositiveComponentPoint.of_scaleMetric`,
  `IsCanonicalAt.of_scaleMetric`.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open Coord (Space)

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
  {c : ℝ}

/-- The Laplacian of `c g` is that of `g` divided by `c`. -/
theorem lap_scaleMetric (hc : 0 < c) (f : M → ℝ) (x : M) :
    lap (scaleMetric g c) f x = c⁻¹ * lap g f x := by
  rw [lap, chartG_scaleMetric hc x]
  exact Coord.lap_smul hc (isMetricOn_chartG g x) (chartPt_mem x) _

/-- The squared norm of the Ricci tensor of `c g` is that of `g` divided by `c²`. -/
theorem ricNormSq_scaleMetric (hc : 0 < c) (x : M) :
    ricNormSq (scaleMetric g c) x = c⁻¹ ^ 2 * ricNormSq g x := by
  have hm := isMetricOn_chartG g x
  have hx := chartPt_mem (n := n) x
  have hric : ∀ i j, Coord.ric (fun w => c • chartG g x w) i j (chartPt x) =
      Coord.ric (chartG g x) i j (chartPt x) := fun i j => by
    rw [← ricci_eq_ric, ← ricci_eq_ric, hm.ricci_const_smul hx hc]
  rw [ricNormSq, chartG_scaleMetric hc x, Coord.tensorInner_smul hc hm hx]
  simp only [ricNormSq, Coord.tensorInner, hric]

end Global

namespace Surgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {c ε C Q : ℝ} {φ : Space 3 → M} {x : M}

/-- A neck centre of `c g` is one of `g`. -/
theorem IsNeckCentre.of_scaleMetric (hc : 0 < c) (h : IsNeckCentre (scaleMetric g c) ε x) :
    IsNeckCentre g ε x := by
  obtain ⟨Q, φ, hφ, hy⟩ := h
  exact ⟨c * Q, φ, hφ.of_scaleMetric hc, hy⟩

/-- A cap point of `c g` is one of `g`. -/
theorem IsCapPoint.of_scaleMetric (hc : 0 < c) (h : IsCapPoint (scaleMetric g c) ε C x) :
    IsCapPoint g ε C x := by
  obtain ⟨K, Q, φ, hφ, hxK, htop, hin, hout, hK⟩ := h
  refine ⟨K, c * Q, φ, hφ.of_scaleMetric hc, hxK, htop, hin, hout, fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hK z hz
  rw [Global.scal_scaleMetric hc] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · calc c * Q ≤ c * (C * (c⁻¹ * Global.scal g z)) := mul_le_mul_of_nonneg_left h1 hc.le
      _ = C * Global.scal g z := by field_simp
  · calc Global.scal g z = c * (c⁻¹ * Global.scal g z) := by field_simp
      _ ≤ c * (C * Q) := mul_le_mul_of_nonneg_left h2 hc.le
      _ = C * (c * Q) := by ring
  · have he : C / √Q = √c * (C / √(c * Q)) := by
      have := Real.sqrt_pos.2 hc
      rw [Real.sqrt_mul hc.le]
      field_simp
    rwa [he, ball_scaleMetric hc] at h3

/-- A point of a component of positive curvature of `c g` is one of `g`. -/
theorem IsPositiveComponentPoint.of_scaleMetric (hc : 0 < c)
    (h : IsPositiveComponentPoint (scaleMetric g c) C x) : IsPositiveComponentPoint g C x := by
  intro z hz
  obtain ⟨h0, h1, h2, h3⟩ := h z hz
  rw [Global.scal_scaleMetric hc, Global.scal_scaleMetric hc] at h1 h2
  refine ⟨fun v hv => ?_, ?_, ?_, ?_⟩
  · exact (h0 v hv).trans_eq (ricciTensor_scaleMetric hc z v v)
  · calc Global.scal g x = c * (c⁻¹ * Global.scal g x) := by field_simp
      _ ≤ c * (C * (c⁻¹ * Global.scal g z)) := mul_le_mul_of_nonneg_left h1 hc.le
      _ = C * Global.scal g z := by field_simp
  · calc Global.scal g z = c * (c⁻¹ * Global.scal g z) := by field_simp
      _ ≤ c * (C * (c⁻¹ * Global.scal g x)) := mul_le_mul_of_nonneg_left h2 hc.le
      _ = C * Global.scal g x := by field_simp
  · have he : C / √(Global.scal (scaleMetric g c) x) = √c * (C / √(Global.scal g x)) := by
      rw [Global.scal_scaleMetric hc, Real.sqrt_mul (inv_nonneg.2 hc.le), Real.sqrt_inv]
      field_simp
    rwa [he, ball_scaleMetric hc] at h3

/-- **Canonical neighbourhoods do not see the scale**: a point with one for `c g` has one for `g`,
with the same quality and constant. -/
theorem IsCanonicalAt.of_scaleMetric (hc : 0 < c) (h : IsCanonicalAt (scaleMetric g c) ε C x) :
    IsCanonicalAt g ε C x := by
  obtain ⟨hshape, hgrad, htime⟩ := h
  refine ⟨hshape.imp (fun h => h.of_scaleMetric hc)
    (Or.imp (fun h => h.of_scaleMetric hc) fun h => h.of_scaleMetric hc), ?_, ?_⟩
  · have hs : Global.scal (scaleMetric g c) = fun y => c⁻¹ * Global.scal g y :=
      funext fun y => Global.scal_scaleMetric hc y
    rw [hs, Global.gradInner_scaleMetric _ hc,
      Global.gradInner_const_mul_self _ (Global.contMDiff_scal g)] at hgrad
    refine le_of_mul_le_mul_left ?_ (pow_pos (inv_pos.2 hc) 3)
    exact (le_of_eq (by ring)).trans (hgrad.trans_eq (by ring))
  · have hs : Global.scal (scaleMetric g c) = fun y => c⁻¹ * Global.scal g y :=
      funext fun y => Global.scal_scaleMetric hc y
    have hlap : Global.lap g (fun y => c⁻¹ * Global.scal g y) x =
        c⁻¹ * Global.lap g (Global.scal g) x :=
      Coord.lap_const_smul (chartAt (Space 3) x).open_target
        (Global.contDiffOn_comp_symm (chart_mem_atlas _ x) (Global.contMDiff_scal g))
        (Global.chartPt_mem x) c⁻¹
    rw [Global.lap_scaleMetric _ hc, Global.ricNormSq_scaleMetric _ hc, hs, hlap,
      show c⁻¹ * (c⁻¹ * Global.lap g (Global.scal g) x) + 2 * (c⁻¹ ^ 2 * Global.ricNormSq g x) =
        c⁻¹ ^ 2 * (Global.lap g (Global.scal g) x + 2 * Global.ricNormSq g x) by ring,
      abs_mul, abs_of_pos (pow_pos (inv_pos.2 hc) 2)] at htime
    refine le_of_mul_le_mul_left (htime.trans_eq ?_) (pow_pos (inv_pos.2 hc) 2)
    ring

end Surgery

end Riemannian
