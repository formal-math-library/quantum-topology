import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Invariance.Proofs.StageSpinSets

/-!
# Generators of a `Spin^c` structure on a stage

The proofs of the invariance of Heegaard Floer homology move a pointed diagram through a closed
oriented 3-manifold; its places there are called stages. The generators of a `Spin^c` structure on a
stage are compared with the official ones of a diagram with analytic data. The two sets are equal on
the stage of such a diagram. Every stage at a side has such a diagram over it, with the same
handlebodies, circles and basepoint in the manifold, and a generator of the stage has the structure
exactly when the generator of the diagram at the same points has it.

## Main results

* `Published3.Links.RationalSurgery.spinSet_ofDiagram`
* `Published3.Links.RationalSurgery.exists_diagram_mem_spinSet_iff`
-/

open Set Function HeegaardFloer FloerAnalysis.MOV FurtherProofs.RationalSurgery
open FurtherProofs.RationalSurgery.HeegaardFloer
open FloerAnalysis.AnalyticBridge (pointed)
open scoped Manifold ContDiff

namespace Published3.Links.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3}

/-- A diagram with analytic data lies over its own stage. -/
theorem isDiagramOverStage_ofDiagram
    (D : AnalyticDiagram (Manifold.Orientation.ofOther M.orientation)) (hd : 0 < D.genus + 1 - 1) :
    IsDiagramOverStage D
      (FloerAnalysis.MOV.Stage.ofDiagram (D := pointed D hd) rfl D.isDiagram) := by
  have hs := D.isDiagram.complexStructure.isHeegaardSplitting
  refine ⟨rfl, (closure_interior_fst hs).1.symm, ?_, rfl, rfl, fun _ => rfl⟩
  show D.upperBody = (interior D.lowerBody)ᶜ
  rw [interior_fst_eq hs, compl_compl]

/-- **The stage of a diagram.** On the stage of a diagram with analytic data the generators of a
`Spin^c` structure are the official ones. -/
theorem spinSet_ofDiagram (D : AnalyticDiagram (Manifold.Orientation.ofOther M.orientation))
    (hd : 0 < D.genus + 1 - 1) (s : Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    (FloerAnalysis.MOV.Stage.ofDiagram (D := pointed D hd) rfl D.isDiagram).spinSet s =
      (D.spinGenerators s : Set (pointed D hd).Generator) := by
  ext x
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
  exact ((isDiagramOverStage_ofDiagram D hd).mem_spinGenerators_iff (x := x) (y := x) hp hp
    (Equiv.refl _) fun _ => rfl).symm

/-- **Any stage.** A stage at a side has a diagram with analytic data over it. A generator `y` of
the stage, with the points `q`, has a `Spin^c` structure exactly when the generator `x` of the
diagram with the same points `p` in the manifold officially has it. -/
theorem exists_diagram_mem_spinSet_iff (A : Stage M) (hA : IsSide A.side) :
    ∃ D : AnalyticDiagram (Manifold.Orientation.ofOther M.orientation), IsDiagramOverStage D A ∧
      ∀ (s : Manifold.VectorFieldClass (𝓡 3) M.carrier) (x : D.Generator) (y : A.diagram.Generator)
        (p : Fin (D.genus + 1 - 1) → D.Surface) (q : Fin A.diagram.d → A.diagram.Surface)
        (π : Fin A.diagram.d ≃ Fin (D.genus + 1 - 1)), SymmetricProductSpace.mk p = x.1 →
        SymmetricProductSpace.mk q = y.1 → (∀ k, A.map (q k) = D.inclusion (p (π k))) →
          (y ∈ A.spinSet s ↔ x ∈ D.spinGenerators s) := by
  obtain ⟨D, hD⟩ := exists_isDiagramOverStage A hA
  exact ⟨D, hD, fun s x y p q π hp hq h => (hD.mem_spinGenerators_iff hp hq π h).symm⟩

end Published3.Links.RationalSurgery
