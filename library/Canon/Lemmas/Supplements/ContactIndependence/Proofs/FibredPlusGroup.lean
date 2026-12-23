/-
The plus group of the fibred manifold of an open book at a vertex of the hat groups.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ComplexDiagram
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.RegularPaths
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.Parts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.MatchedGeneric

/-!
# The plus group at a vertex

The plus group over the integers of the fibred manifold of a surgery on a binding, turned around, is
infinite cyclic in the canonical structure.  It is so at every vertex of the hat groups, also when
its diagram is admissible for this structure alone, because some admissible diagram has the same
homology.

## Main results

* `Supplements.ContactIndependence.nonempty_plusGroup_equiv`
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis FurtherProofs.ContactClass
open FloerAnalysis.AnalyticBridge (exists_of_holdsForGenericPath)
open Manifold3 (IsAdmissibleDiagram)

noncomputable section

namespace Supplements.ContactIndependence

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}

/-- **The plus group at a vertex** of the hat groups is infinite cyclic. -/
theorem nonempty_plusGroup_equiv {S : BindingSurgery X K π} (h : HasCyclicPlusGroup S)
    (m : FloerVertex (⟨S.result.carrier, -S.result.orientation, S.result.basepoint⟩ :
      BasedThreeManifold) Flavour.hat S.canonicalClass) (hd : 0 < m.diagram.genus)
    (o : m.diagram.Orientations) :
    Nonempty (m.diagram.integralHomology o m.path Flavour.plus
      (m.diagram.spinGenerators S.canonicalClass) ≃+ ℤ) := by
  have hneg : (-1 : ℤ) ∉ Flavour.plus.levels := fun h => absurd (show (0 : ℤ) ≤ -1 from h) (by simp)
  have hadm : m.diagram.IsAdmissibleFor Flavour.plus S.canonicalClass :=
    ⟨fun h => absurd h hneg, fun _ => m.isAdmissible.2 (show (-1 : ℤ) ≠ 0 by simp)⟩
  obtain ⟨E, hE, f, -, hf⟩ :=
    SeibergWitten.HeegaardPlug.exists_isGenericDiagram_haveMatchedHomologies hd hadm
  have hEa : IsAdmissibleDiagram univ E.lower E.upper {E.basepoint} := by
    have key := Manifold3.isAdmissibleDiagram_image_iff E.isDiagram.complexStructure.isEmbedding
      (S := univ) (b := {E.basepoint}) (α := E.lower) (β := E.upper)
    rw [image_univ, E.isDiagram.complexStructure.range_eq, image_singleton] at key
    exact key.1 hE.isAdmissible
  obtain ⟨J, hJ, ⟨e⟩⟩ := exists_of_holdsForGenericPath (AnalyticDiagram.holdsForGenericPath_and hf
    (holdsForGenericPath_integralHomology_equiv hd hadm o m.mem_generic))
  obtain ⟨J', ⟨-, h'⟩, h₂⟩ := exists_of_holdsForGenericPath (AnalyticDiagram.holdsForGenericPath_and
    hJ (h E hE.genus_pos))
  obtain ⟨e'⟩ := h' o
  obtain ⟨e₂⟩ := (h₂ hEa (f o)).1
  exact ⟨(e.symm.trans e').toAddEquiv.trans e₂⟩

end Supplements.ContactIndependence

end
