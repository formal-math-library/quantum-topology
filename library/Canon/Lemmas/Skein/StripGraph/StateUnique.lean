/-
The states of a banded graph with given diagrams have one class.
-/
import Canon.Lemmas.Skein.StripGraph.Homotopy
import Canon.Lemmas.Skein.StripGraph.StateClass

/-!
# States with the same diagrams have the same class

Two framed states of a coloured banded graph with the same diagrams are homotopic, so they have
the same class.

## Main results

* `Skein.StripGraph.mk_eq_of_isState`: two framed states of the same diagrams have one class.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C C' : Set F}

/-- **Two framed states of the same diagrams have the same class.** -/
theorem mk_eq_of_isState (o : Manifold.Orientation (𝓡 2) F) (R : Type*) [CommRing R] (A : Rˣ)
    (hC : G.IsState colour D C) (hC' : G.IsState colour D C')
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (hL' : (L' : Set (F × ℝ)) = C' ×ˢ Icc (-1 : ℝ) 1) :
    SkeinModule.mk (thickenedOrientation o) R A L =
      SkeinModule.mk (thickenedOrientation o) R A L' :=
  (homotopyInvariant o R A).mk_eq_of_isState hC hC' hL hL'

end Skein.StripGraph
