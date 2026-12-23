/-
The norms of the derivatives of curvature in an arbitrary chart of the atlas.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNaturality
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.PositiveRicci.Setting

/-!
# Chart independence of `|∇^k Rm|²` and of `|Ric - (R/n) g|²`

* `Riemannian.Global.derivSq_eq`, `tfSq_eq`: the values at a point may be computed in any chart
  of the atlas around it.
* `Riemannian.Global.contMDiff_derivSq`, `contMDiff_tfSq`: both functions are smooth.
-/

open Bundle
open scoped Manifold ContDiff
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {x : M}

/-- **The function `|∇^k Rm|²` may be computed in any chart of the atlas.** -/
theorem derivSq_eq (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) (k : ℕ) :
    derivSq g k x = Coord.derivSq (chartMetric g.inner e) k (e x) := by
  obtain ⟨hm, hm', hy, h0, hτ, hp⟩ := transition_data g he hx
  have h := Coord.derivSq_pullback hm hm' hy (by rw [h0]; exact e.map_source hx)
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp k
  rw [h0] at h
  exact h

/-- **The function `|Ric - (R/n) g|²` may be computed in any chart of the atlas.** -/
theorem tfSq_eq (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) :
    tfSq g x = Coord.tfSq (chartMetric g.inner e) (e x) := by
  obtain ⟨hm, hm', hy, h0, hτ, hp⟩ := transition_data g he hx
  have h := Coord.tfSq_pullback hm hm' hy (by rw [h0]; exact e.map_source hx)
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp
  rw [h0] at h
  exact h

/-- The function `|∇^k Rm|²` is smooth. -/
theorem contMDiff_derivSq (k : ℕ) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (derivSq g k) :=
  contMDiff_of_chart (fun e => Coord.derivSq (chartMetric g.inner e) k)
    (fun _ he => Coord.contDiffOn_derivSq (isMetricOn_chartMetric g he) k)
    fun _ he _ hx => derivSq_eq g he hx k

/-- The function `|Ric - (R/n) g|²` is smooth. -/
theorem contMDiff_tfSq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (tfSq g) :=
  contMDiff_of_chart (fun e => Coord.tfSq (chartMetric g.inner e))
    (fun _ he => Coord.contDiffOn_tfSq (isMetricOn_chartMetric g he))
    fun _ he _ hx => tfSq_eq g he hx

end Global

end Riemannian
