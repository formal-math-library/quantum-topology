import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.KnotCompatibility
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.MorseMoves
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.DefinesManifold

/-!
# Diagrams read off from flows which carry a knot

A diagram with one base point whose circles, base point and further base point are read off from
a flow which carries a smoothly embedded knot defines the manifold and is compatible with the
knot.

## Main results

* `Canon.Floer.Heegaard.PointedHeegaardDiagram.definesManifold_of_isReadFromKnotFlow`;
* `Canon.Floer.Heegaard.PointedHeegaardDiagram.isCompatibleWithKnot_of_isReadFromKnotFlow`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {P : PointedHeegaardDiagram} {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}
  {w z : P.surface}

/-- A diagram read off from a flow which carries a curve is carried to the middle surface of the
flow with its circles to the cores and its points to the two feet. -/
theorem exists_middleSurface_of_isReadFromKnotFlow
    (h : IsReadFromKnotFlow P.orientation M K P.curves.alpha P.curves.beta w z) :
    ∃ (H : HeegaardFlow M) (m : H.MiddleSurface)
      (φ : P.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)
      (eα : Fin (P.genus + P.numBasepoints - 1) ≃ H.zeros 1)
      (eβ : Fin (P.genus + P.numBasepoints - 1) ≃ H.reverse.zeros 1),
      H.toLinearZeroFlow.CarriesKnot K ∧
      IsOrientationPreserving P.orientation m.surface.orientation φ ∧
      (∀ i, φ '' P.curves.alpha i = m.comingFrom (eα i).1) ∧
      (∀ i, φ '' P.curves.beta i = m.reverse.comingFrom (eβ i).1) ∧
      φ w = m.upperFoot K ∧ φ z = m.lowerFoot K := by
  obtain ⟨H, m, e, p, q, hK, ho, ha, hb, hw, hz⟩ := h
  refine ⟨H, m, e.symm, p, q.trans (Equiv.subtypeEquivRight fun x => by
    rw [show H.reverse.zeros 1 = H.zeros 2 from
      H.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega)]),
    hK, ho.symm_diffeomorph, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · exact (congrArg (image e.symm) (ha i)).trans (e.symm_image_image _)
  · exact (congrArg (image e.symm) (hb i)).trans (e.symm_image_image _)
  · exact (congrArg e.symm hw).trans (e.symm_apply_apply _)
  · exact (congrArg e.symm hz).trans (e.symm_apply_apply _)

/-- A diagram read off from a flow which carries a curve defines the manifold. -/
theorem definesManifold_of_isReadFromKnotFlow
    (h : IsReadFromKnotFlow P.orientation M K P.curves.alpha P.curves.beta w z) :
    P.DefinesManifold M.carrier := by
  obtain ⟨H, m, φ, eα, eβ, -, -, hα, hβ, -, -⟩ := exists_middleSurface_of_isReadFromKnotFlow h
  exact P.definesManifold_of_middleSurface m φ.toHomeomorph eα hα eβ hβ

/-- A diagram with one base point, which is read off from a flow carrying a smoothly embedded
knot together with a further base point, is compatible with the knot. -/
theorem isCompatibleWithKnot_of_isReadFromKnotFlow {z : Fin P.numBasepoints → P.surface}
    (hn : P.numBasepoints = 1) (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    (h : ∀ i, IsReadFromKnotFlow P.orientation M K P.curves.alpha P.curves.beta
      (P.curves.base i) (z i)) :
    P.IsCompatibleWithKnot z M K := by
  obtain ⟨H, m, φ, eα, eβ, hc, hφ, hα, hβ, hw, hz⟩ :=
    exists_middleSurface_of_isReadFromKnotFlow (h ⟨0, P.numBasepoints_pos⟩)
  have : Subsingleton (Fin P.numBasepoints) := hn ▸ inferInstance
  exact m.isCompatibleWithKnot_of_middleSurface hc hK P φ hφ hn eα hα eβ hβ
    (fun i => Subsingleton.elim ⟨0, P.numBasepoints_pos⟩ i ▸ hw)
    fun i => Subsingleton.elim ⟨0, P.numBasepoints_pos⟩ i ▸ hz

end Canon.Floer.Heegaard.PointedHeegaardDiagram

end
