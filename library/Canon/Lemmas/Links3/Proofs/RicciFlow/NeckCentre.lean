/-
Two definitions of the centre of a neck agree up to a factor of the quality.
-/
import Canon.Lemmas.Links3.RicciFlow.CanonicalNeighbourhood

/-!
# Centres of necks

The points that `Riemannian.Surgery.IsNeckCentre` calls centres of a neck of quality `ε` are centres
of `ε`-necks in the sense of `Published3.RicciFlow.IsNeckCentre`, and the latter are centres of necks
of quality `√2 ε` in the former sense.

* `Published3.Links.NeckCentre.isNeckCentre_of_isNeckCentre`
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Links.NeckCentre

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) (ε : ℝ) (x : M)

/-- The two notions of the centre of a neck agree up to the factor `√2` of the quality. -/
theorem isNeckCentre_of_isNeckCentre :
    (_root_.Riemannian.Surgery.IsNeckCentre g ε x → RicciFlow.IsNeckCentre g ε x) ∧
      (RicciFlow.IsNeckCentre g ε x → _root_.Riemannian.Surgery.IsNeckCentre g (√2 * ε) x) :=
  ⟨RicciFlow.isNeckCentre_of_surgery, RicciFlow.IsNeckCentre.surgery⟩

end Published3.Links.NeckCentre
