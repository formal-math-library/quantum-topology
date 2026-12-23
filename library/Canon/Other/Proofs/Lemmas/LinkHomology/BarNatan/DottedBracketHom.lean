import Canon.Other.Proofs.Lemmas.Knot.Tangle.TangleAlgebraHom
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedFilling

/-!
# The brackets of dotted cobordisms as morphisms of planar algebras

Diagrams of one tangle have homotopy equivalent dotted and graded brackets, and the brackets of a
filled diagram are the operations on those of the pieces: both brackets are morphisms of oriented
planar algebras out of the tangles.
-/

namespace Canon.BarNatan

open CategoryTheory

variable (R : Type*) [CommRing R]

/-- The dotted bracket is a morphism of oriented planar algebras from tangles to complexes up to
homotopy equivalence. -/
theorem isTangleAlgebraHom_dottedKobBracket :
    IsTangleAlgebraHom (Q := DottedKob R) (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
      PlanarArcDiagram.dottedKobOp (dottedKobBracket R) := by
  refine .of_labelled (isPlanarAlgebra_dottedKob R).2
    (fun T T' h => (isHomotopyEquivalent_of_moveEquiv R h T.isPlanar_code T'.isPlanar_code).1)
    fun D T => ?_
  suffices ∀ C hC, C = D.toArcCode.orientedFill D.isDirected (fun i => (T i).code)
      (fun _ => rfl) → (dottedKobBracket R C hC).IsHomotopyEquivalent
        (D.toPlanarArcDiagram.dottedKobOp fun i =>
          dottedKobBracket R (T i).code (T i).isPlanar_code) from
    this _ _ (D.code_actLabelled T)
  rintro _ _ rfl
  obtain ⟨e⟩ := dottedKobBracket_fill_iso (R := R) (fun i => (T i).code)
    (fun i => (T i).isPlanar_code) D.toPlanarArcDiagram D.isDirected fun _ => rfl
  exact ⟨HomotopyEquiv.ofIso ((ObjectProperty.ι _).mapIso e)⟩

/-- The graded bracket is a morphism of oriented planar algebras from tangles to complexes up to
homotopy equivalence. -/
theorem isTangleAlgebraHom_gradedKobBracket :
    IsTangleAlgebraHom (Q := GradedDottedKob R) (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
      PlanarArcDiagram.gradedKobOp (gradedKobBracket R) := by
  refine .of_labelled (isPlanarAlgebra_gradedKob R).2
    (fun T T' h => (isHomotopyEquivalent_of_moveEquiv R h T.isPlanar_code T'.isPlanar_code).2)
    fun D T => ?_
  suffices ∀ C hC, C = D.toArcCode.orientedFill D.isDirected (fun i => (T i).code)
      (fun _ => rfl) → (gradedKobBracket R C hC).IsHomotopyEquivalent
        (D.toPlanarArcDiagram.gradedKobOp fun i =>
          gradedKobBracket R (T i).code (T i).isPlanar_code) from
    this _ _ (D.code_actLabelled T)
  rintro _ _ rfl
  obtain ⟨e⟩ := gradedKobBracket_fill_iso (R := R) (fun i => (T i).code)
    (fun i => (T i).isPlanar_code) D.toPlanarArcDiagram D.isDirected fun _ => rfl
  exact ⟨HomotopyEquiv.ofIso ((ObjectProperty.ι _).mapIso e)⟩

end Canon.BarNatan
