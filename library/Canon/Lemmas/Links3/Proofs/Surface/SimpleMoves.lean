import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Bridge.Proofs.Surface.CutSystem.Transport.Basic
import Canon.Bridge.Proofs.Surface.CutSystem.Vertices

/-!
# Simple moves of cut systems and simple steps of their curves

On a closed connected oriented surface the cut systems, taken up to isotopy, are those of the
maximal systems of numbered smooth curves. Two cut systems differ by a simple move exactly when they
have such curves which differ by a simple step: one curve is replaced by a curve crossing it once,
and the others keep their points.

## Main results

* `Published3.Links.exists_toCutSystem_eq`: every cut system is that of a vertex.
* `Published3.Links.toCutSystem_eq_iff`: the vertex is determined up to isotopy and renumbering.
* `Published3.Links.isSimpleMove_iff_exists_isSimpleStep`
-/

noncomputable section

open Canon Surface
open scoped Manifold ContDiff

namespace Published3.Links

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {n : ℕ}

/-- Every cut system of a closed connected oriented surface is that of a vertex. -/
theorem exists_toCutSystem_eq (o : ManifoldOrientation (𝓡 2) F) (s : CutSystem F n) :
    ∃ x : CutVertex n F, x.toCutSystem o = s := by
  obtain ⟨x, -, hx, -⟩ := s.exists_smooth
  obtain ⟨h⟩ := s.isOfType.nonempty_homeomorph_standardCollar
  let S : ClosedOrientedManifold 2 := { carrier := F, orientation := o }
  have : ConnectedSpace S.carrier := ‹ConnectedSpace F›
  have hmax := IsCutSystem.not_isPreconnected_compl_sdiff (S := S) hx
    ((StandardSurface.hasEulerChar_surface n).of_homeomorph h)
  exact CutVertex.exists_toCutSystem_eq o ⟨x, hx, hmax⟩ s

/-- Two vertices have the same cut system exactly when an isotopy and a renumbering carry one to the
other. -/
theorem toCutSystem_eq_iff (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex n F} :
    x.toCutSystem o = y.toCutSystem o ↔ x.IsIsotopyStep y :=
  ⟨CutVertex.isIsotopyStep_of_toCutSystem_eq o, CutVertex.toCutSystem_eq_of_isIsotopyStep o⟩

/-- **Simple moves are the simple steps up to isotopy**: two cut systems differ by a simple move
exactly when they are those of two vertices which differ by a simple step. -/
theorem isSimpleMove_iff_exists_isSimpleStep (o : ManifoldOrientation (𝓡 2) F)
    {s t : CutSystem F n} :
    s.IsSimpleMove t ↔
      ∃ x y : CutVertex n F, x.IsSimpleStep y ∧ x.toCutSystem o = s ∧ y.toCutSystem o = t := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨x₀, -⟩ := exists_toCutSystem_eq o s
    exact CutVertex.exists_isSimpleStep_of_adj o x₀ h
  · rintro ⟨x, y, ⟨i, h⟩, rfl, rfl⟩
    exact CutVertex.adj_of_isSimpleStepAt o h

end Published3.Links
