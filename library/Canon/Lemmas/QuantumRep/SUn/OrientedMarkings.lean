/-
Markings of a punctured surface that preserve the orientation.
-/
import Canon.Lemmas.Surface.PunctureOrientation
import Canon.QuantumRep.SUn.MappingClassRep

/-!
# Oriented markings do not depend on the coordinates

Whether a marking preserves the orientation is read off one disc about the puncture and one path
from its boundary to the base point; every other choice gives the same answer.

## Main results

* `QuantumRep.SUn.markingPreservesOrientation_iff_forall_disc`: all oriented discs decide alike.
-/

open FlatConnection Surface.PunctureMarking Topology
open scoped Manifold ContDiff

namespace QuantumRep.SUn

/-- A marking preserves the orientation if and only if the anticlockwise circle of every oriented
disc about the puncture, joined to the base point by any path, goes to the central generator. -/
theorem markingPreservesOrientation_iff_forall_disc {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] {p : S}
    [PathConnectedSpace ({p}ᶜ : Set S)] {q : ({p}ᶜ : Set S)} {g : ℕ}
    {o : Manifold.Orientation (𝓡 2) S}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g} :
    MarkingPreservesOrientation o μ ↔
      ∀ (D : EuclideanSpace ℝ (Fin 2) → S) (c : C(Circle, ({p}ᶜ : Set S))) (δ : Path (c 1) q),
        IsOpenEmbedding D → D 0 = p → (Manifold.Orientation.euclidean 2).PreservesAt o D 0 →
          (∀ z, (c z : S) = D (Surface.circlePlane z)) →
            μ (QuotientGroup.mk (loopClass c δ)) = SurfaceGroupExtension.centre g := by
  refine ⟨fun ⟨D', c', δ', hD', h0', ho', hc', e⟩ D c δ hD h0 ho hc => ?_, fun h => ?_⟩
  · rw [← e, mk_loopClass_eq_of_preservesAt hD h0 ho hD' h0' ho' hc hc' δ δ']
  · obtain ⟨D, c, hD, h0, ho, hc⟩ := exists_preservesAt_disc o p
    let δ := PathConnectedSpace.somePath (c 1) q
    exact ⟨D, c, δ, hD, h0, ho, hc, h D c δ hD h0 ho hc⟩

end QuantumRep.SUn
