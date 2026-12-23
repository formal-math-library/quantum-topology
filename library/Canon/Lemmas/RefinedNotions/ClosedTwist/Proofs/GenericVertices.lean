/-
Vertices on which a given property of generic paths holds.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ComplexDiagram
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticAdmissible
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists
import Canon.Lemmas.FurtherNotions.GenericPaths.Membership
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkTransport
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.Parts

/-!
# Vertices with generic properties

If the generic paths of every admissible diagram of positive genus have a property, some vertex of
the hat groups has it.  So the fibred manifold of a surgery on a binding has a vertex with a
homogeneous generator over the integers.

## Main results

* `RefinedNotions.ClosedTwist.exists_floerVertex`: the vertex.
* `RefinedNotions.ClosedTwist.exists_isHomogeneousGenerator`: the generator.
-/

noncomputable section

open Set FloerAnalysis HeegaardFloer Manifold3 FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

namespace RefinedNotions.ClosedTwist

/-- An admissible diagram is admissible on its surface. -/
theorem isAdmissibleDiagram_univ {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} (h : D.IsAdmissible) :
    IsAdmissibleDiagram univ D.lower D.upper {D.basepoint} := by
  have hC := D.isDiagram.complexStructure
  refine (isAdmissibleDiagram_image_iff hC.isEmbedding).1 ?_
  rw [image_univ, hC.range_eq, image_singleton]
  exact h

/-- **A vertex with a generic property.** -/
theorem exists_floerVertex {Y : BasedThreeManifold} (s : Y.SpinClass)
    {P : (D : AnalyticDiagram Y.orientation) → D.StructurePath → Prop}
    (hP : ∀ D : AnalyticDiagram Y.orientation, 0 < D.genus → D.IsAdmissible →
      D.HoldsForGenericPath (P D)) : ∃ n : FloerVertex Y .hat s, P n.diagram n.path := by
  obtain ⟨D, hD, hadm⟩ := exists_analyticDiagram_genus_pos Y.orientation
  obtain ⟨φ, hφw, -, hφo, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) (M := Y.carrier) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) (mem_univ (D.inclusion D.basepoint))
    (mem_univ Y.basepoint)
  let D' := pushforwardDiagram D φ (hφo _)
  replace hadm : D'.IsAdmissible := FurtherNotions.KnotFloer.isAdmissible_pushforwardDiagram φ _ hadm
  obtain ⟨J, hJ, hJP⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and
      (FurtherNotions.GenericPaths.holdsForGenericPath_mem (D := D')) (hP D' hD hadm))
  exact ⟨⟨D', J, hφw, ⟨fun h => absurd h (by simp [Flavour.hat]), fun _ =>
    AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hadm _⟩, hJ⟩, hJP⟩

/-- **Homogeneous generators over the integers** exist in the canonical structure of the fibred
manifold of a surgery on a binding, for any choice of orientations. -/
theorem exists_isHomogeneousGenerator {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    {ρ : X.carrier → ℂ} {S : BindingSurgery X K ρ} (h : HasCyclicPlusGroup S)
    (o : ∀ D : AnalyticDiagram (-S.result.orientation), D.Orientations) :
    ∃ n : FloerVertex (reversed S.result) .hat S.canonicalClass,
      ∃ a, n.diagram.IsHomogeneousGenerator (o n.diagram) n.path
        (n.diagram.spinGenerators S.canonicalClass) a :=
  exists_floerVertex (Y := reversed S.result) S.canonicalClass fun D hD hadm =>
    AnalyticDiagram.holdsForGenericPath_mono (h D hD) fun _ hJ =>
      (hJ (isAdmissibleDiagram_univ hadm) (o D)).2.1

end RefinedNotions.ClosedTwist

end
