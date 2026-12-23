/-
Pinching at a point does not depend on the parametrisation.
-/
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison
import Canon.Lemmas.Riemannian.Surgery.Existence.FamilyFlow

/-!
# Pinching in parameters

Scalar and sectional curvature do not depend on the coordinates, so neither does pinching. In
particular the pinching of a metric on a manifold can be read in any immersed parametrisation of an
open set, as surgery does with necks and caps.

* `Riemannian.HamiltonIvey.isPinchedIn_pullsBack_iff`: invariance under changes of coordinates.
* `Riemannian.Surgery.isPinchedIn_pullback_iff`: reading in a parametrisation and in a chart.
-/

open scoped Manifold ContDiff
open Bundle Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

open Coord (Space)

namespace HamiltonIvey

variable {m m' : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U U' : Set (Space 3)}
  {τ : Space 3 → Space 3} {y : Space 3} {t : ℝ}

/-- Pinching at a point does not depend on the coordinates. -/
theorem isPinchedIn_pullsBack_iff (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y) (ht : 0 ≤ t) :
    IsPinchedIn m y t ↔ IsPinchedIn m' (τ y) t := by
  have hR := Coord.scal_pullback hm hm' hy hy' hτ hp
  have hK := sectionalCurvature_pullback hm hm' hy hy' hτ hp
  set A := fderiv ℝ τ y
  have hinj : Function.Injective A := injective_fderiv_of_pullsBack hm hy hp
  have hsur : Function.Surjective A :=
    LinearMap.surjective_of_injective (f := A.toLinearMap) hinj
  have hli : ∀ u v, LinearIndependent ℝ ![u, v] ↔ LinearIndependent ℝ ![A u, A v] := fun u v => by
    rw [← A.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.2 hinj),
      show A.toLinearMap ∘ ![u, v] = ![A u, A v] by funext i; fin_cases i <;> rfl]
  refine ⟨fun h => h.of_sectionalCurvature ht hm hy hm' hy' hR.le fun ν hν p q hpq => ?_,
    fun h => h.of_sectionalCurvature ht hm' hy' hm hy hR.ge fun ν hν u v huv => ?_⟩
  · obtain ⟨u, rfl⟩ := hsur p
    obtain ⟨v, rfl⟩ := hsur q
    rw [hK]
    exact hν u v ((hli u v).2 hpq)
  · rw [← hK]
    exact hν _ _ ((hli u v).1 huv)

end HamiltonIvey

namespace Surgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]

/-- Pinching of a metric at a point reads the same in an immersed parametrisation and in a
chart. -/
theorem isPinchedIn_pullback_iff
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
    {φ : Space 3 → M} {U : Set (Space 3)} (hU : IsOpen U) (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ y)) {y : Space 3} (hy : y ∈ U)
    {e : OpenPartialHomeomorph M (Space 3)} (he : e ∈ atlas (Space 3) M) (hye : φ y ∈ e.source)
    {t : ℝ} (ht : 0 ≤ t) :
    HamiltonIvey.IsPinchedIn (pullback g φ) y t ↔
      HamiltonIvey.IsPinchedIn (chartMetric g.inner e) (e (φ y)) t := by
  obtain ⟨hτ, hp⟩ := pullsBackNear_pullback_of_contMDiffOn g hU hφ hy he hye
  exact HamiltonIvey.isPinchedIn_pullsBack_iff (τ := e ∘ φ)
    (isMetricOn_pullback_of_injective_mfderiv g hU hφ hinj) (isMetricOn_chartMetric g he) hy
    (e.map_source hye) (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp ht

end Surgery

end Riemannian
