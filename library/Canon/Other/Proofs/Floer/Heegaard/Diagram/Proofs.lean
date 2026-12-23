import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Other.Proofs.Floer.Heegaard.KnotDiagram
import Canon.Other.Proofs.Floer.Heegaard.Moves
import Canon.Other.Proofs.Manifold.TopologicalOrientation
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramExists
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Existence
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.KnotExistence

/-!
# Nice Heegaard diagrams: proof
-/

open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard

/-- A closed connected oriented 3-manifold has a nice admissible pointed diagram, each of its
diagrams becomes nice by moves, and a null-homologous knot in it has a compatible nice diagram.

Route: follows Sarkar and Wang, Section 4. A diagram to start from, by Morse theory:
`exists_diagram_definesManifold`; for a knot `exists_heegaardFlow_carriesKnot`. Step 1, all
regions made discs by fingers: `PointedHeegaardDiagram.exists_hasPolygonRegions_of_fingers`.
Step 2 is run on the combinatorial map of the regions: Lemma 4.1 is
`SquareMap.exists_reflTransGen_complexity_lt`, with the planarity that its proof uses from
`PointedHeegaardDiagram.isPlanar_and_isCovered`; its fingers and slides are realised by
`PointedHeegaardDiagram.exists_fingerChart_iso_addBases` and
`PointedHeegaardDiagram.exists_slideSite_iso_addBases`. That isotopies and handleslides keep the
manifold: `PointedHeegaardDiagram.DefinesManifold.of_push` and
`PointedHeegaardDiagram.DefinesManifold.of_slideSite`. Departures: Section 4.2 is replaced by
`PointedHeegaardDiagram.isAdmissible_of_isNice`, a nice diagram being always admissible (the
remark closing that section); only beta curves move whether or not the diagram is admissible;
several base points are handled from the start; the knot need not be null-homologous, and the
moves keep compatibility because they are realised by changes of the flow,
`IsReadFromKnotFlow.image_beta` and `IsReadFromKnotFlow.slide`. -/
theorem exists_nice_admissible_diagram_proved (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] :
    (∃ H : PointedHeegaardDiagram,
      H.DefinesManifold M.carrier ∧ H.IsNice ∧ H.IsAdmissible) ∧
    (∀ H : PointedHeegaardDiagram, H.DefinesManifold M.carrier →
      ∃ H' : PointedHeegaardDiagram,
        Relation.ReflTransGen PointedHeegaardDiagram.IsIsotopyOrHandleslide H H' ∧
        H'.DefinesManifold M.carrier ∧ H'.IsNice ∧
        (H.IsAdmissible →
          Relation.ReflTransGen PointedHeegaardDiagram.IsBetaMove H H' ∧ H'.IsAdmissible)) ∧
    ∀ K : C(Circle, M.carrier), Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K →
      IsNullHomologousCurve K →
      ∃ (H : PointedHeegaardDiagram) (z : Fin H.numBasepoints → H.surface),
        H.DefinesManifold M.carrier ∧ H.IsCompatibleWithKnot z M K ∧
        @CurveSystem.IsNice H.surface H.topologicalSpace _ _
          (⟨H.curves.1, H.curves.2.1, Fin.append H.curves.2.2 z⟩ :
            CurveSystem H.surface (H.genus + H.numBasepoints - 1)
              (H.numBasepoints + H.numBasepoints))
          H.chartedSpace H.isManifold H.orientation := by
  refine ⟨?_, fun H hM => ?_, fun K hK _ =>
    PointedHeegaardDiagram.exists_isNice_isCompatibleWithKnot M hK⟩
  · obtain ⟨D, -, hD⟩ := exists_diagram_definesManifold M
    obtain ⟨H', -, hM', hn⟩ := PointedHeegaardDiagram.exists_isNice_betaMoves hD
    exact ⟨H', hM', hn, H'.isAdmissible_of_isNice hn⟩
  · obtain ⟨H', hr, hM', hn⟩ := PointedHeegaardDiagram.exists_isNice_betaMoves hM
    exact ⟨H', PointedHeegaardDiagram.reflTransGen_isIsotopyOrHandleslide hr, hM', hn,
      fun _ => ⟨hr, H'.isAdmissible_of_isNice hn⟩⟩

end Canon.Floer.Heegaard
