/-
The category of coloured ribbon graphs is the category of isotopy classes of ribbon graphs in the
cube.
-/
import Canon.Lemmas.FurtherNotions.RibbonMoves
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.RibbonDiagram.GraphCat

/-!
# The morphisms of the category of coloured ribbon graphs

The morphisms of the category `RibbonDiagramB.GraphCat C` are classes of expressions in elementary
ribbon graphs under moves.  They are the isotopy classes of `C`-coloured ribbon graphs embedded in
`ℝ² × [0, 1]`, in the form of the ribbon graphs `RibbonGraphB.Diagram` in the cube and their isotopy
`RibbonGraphB.Diagram.Isomorphic`.

## Main results

* `RibbonDiagramB.GraphCat.exists_homEquiv_isotopyClasses`: between any two rows the morphisms are
  the isotopy classes of coloured ribbon graphs in the cube with these ends, with stacks as
  composites and juxtapositions as tensor products.
-/

open CategoryTheory MonoidalCategory RibbonGraphB FurtherNotions

universe v u

noncomputable section

namespace RibbonDiagramB.GraphCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The isotopy class of the ribbon graphs that the expressions of a morphism draw. -/
def drawnClass {X Y : GraphCat C} (f : X ⟶ Y) :
    Quot (Diagram.Isomorphic (A := boundary X) (B := boundary Y)) :=
  Quotient.liftOn (s := isotopy X Y) f (fun T => Quot.mk _ (isDrawn T).choose) fun T T' h =>
    Quot.sound (RibbonPresentation.isDeformableTo_of_isotopicB h (isDrawn T).choose_spec
      (isDrawn T').choose_spec).isomorphic

/-- Ribbon graphs in one isotopy class can be deformed into each other. -/
theorem isDeformableTo_of_mk_eq {A B : Boundary C} {D D' : Diagram A B}
    (h : Quot.mk Diagram.Isomorphic D = Quot.mk _ D') : D.IsDeformableTo D' :=
  RibbonIsotopy.isDeformableTo_of_isomorphic
    ((Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact h))

/-- The class of an expression goes to the isotopy class of every ribbon graph that it draws. -/
theorem drawnClass_homMk {X Y : GraphCat C} {T : RibbonDiagramB C X Y}
    {D : Diagram (boundary X) (boundary Y)} (hD : D.figure = T.figure) :
    drawnClass (homMk T) = Quot.mk _ D :=
  Quot.sound
    (Diagram.isDeformableTo_of_figure_eq ((isDrawn T).choose_spec.trans hD.symm)).isomorphic

/-- A ribbon graph in the class of a morphism can be obtained from a drawing of it. -/
theorem exists_of_drawnClass_eq {X Y : GraphCat C} {f : X ⟶ Y}
    {D : Diagram (boundary X) (boundary Y)} (h : drawnClass f = Quot.mk _ D) :
    ∃ (T : RibbonDiagramB C X Y) (E : Diagram (boundary X) (boundary Y)), homMk T = f ∧
      E.figure = T.figure ∧ E.IsDeformableTo D := by
  obtain ⟨T, rfl⟩ := Hom.mk_surjective f
  exact ⟨T, (isDrawn T).choose, rfl, (isDrawn T).choose_spec, isDeformableTo_of_mk_eq h⟩

/-- **The morphisms of the category of coloured ribbon graphs are the isotopy classes of coloured
ribbon graphs in the cube.** For all rows `X` and `Y` of signed colours the morphisms `X ⟶ Y`
correspond one to one to the ribbon graphs with the ends `X` below and `Y` above, up to isotopy.
The class of an expression goes to the class of every ribbon graph that it draws, stacks of ribbon
graphs are composites, and ribbon graphs side by side are tensor products. -/
theorem exists_homEquiv_isotopyClasses :
    ∃ e : ∀ X Y : GraphCat C, (X ⟶ Y) ≃
        Quot (Diagram.Isomorphic (A := boundary X) (B := boundary Y)),
      (∀ (X Y : GraphCat C) (T : RibbonDiagramB C X Y) (D : Diagram (boundary X) (boundary Y)),
        D.figure = T.figure → e X Y (homMk T) = Quot.mk _ D) ∧
      (∀ (X Y Z : GraphCat C) (f : X ⟶ Y) (g : Y ⟶ Z) (D : Diagram (boundary X) (boundary Y))
        (E : Diagram (boundary Y) (boundary Z)) (S : Diagram (boundary X) (boundary Z)),
        e X Y f = Quot.mk _ D → e Y Z g = Quot.mk _ E → D.IsStack E S →
          e X Z (f ≫ g) = Quot.mk _ S) ∧
      ∀ (X Y X' Y' : GraphCat C) (f : X ⟶ Y) (g : X' ⟶ Y')
        (D : Diagram (boundary X) (boundary Y)) (E : Diagram (boundary X') (boundary Y'))
        (S : Diagram (boundary (X ⊗ X')) (boundary (Y ⊗ Y'))),
        e X Y f = Quot.mk _ D → e X' Y' g = Quot.mk _ E → D.IsTensor E S →
          e (X ⊗ X') (Y ⊗ Y') (f ⊗ₘ g) = Quot.mk _ S := by
  refine ⟨fun X Y => Equiv.ofBijective drawnClass ⟨fun f g h => ?_, ?_⟩,
    fun X Y T D => drawnClass_homMk, fun X Y Z f g D E S hf hg hS => ?_,
    fun X Y X' Y' f g D E S hf hg hS => ?_⟩
  · obtain ⟨T, rfl⟩ := Hom.mk_surjective f
    obtain ⟨T', rfl⟩ := Hom.mk_surjective g
    exact Hom.sound (RibbonPresentation.isotopicB_of_isDeformableTo (isDrawn T).choose_spec
      (isDrawn T').choose_spec (isDeformableTo_of_mk_eq h))
  · rintro ⟨D⟩
    obtain ⟨T, E, hE, h⟩ := D.exists_isDeformableTo_drawn
    exact ⟨homMk T, (drawnClass_homMk hE).trans (Quot.sound h.symm.isomorphic)⟩
  · obtain ⟨T, D', rfl, hD', hD⟩ := exists_of_drawnClass_eq hf
    obtain ⟨T', E', rfl, hE', hE⟩ := exists_of_drawnClass_eq hg
    obtain ⟨S', hS'⟩ := isDrawn (T.comp T')
    refine (drawnClass_homMk hS').trans (Quot.sound
      (Export.isDeformableTo_of_isStack hD hE ?_ hS).isomorphic)
    constructor <;> rw [hS', hD', hE'] <;> rfl
  · obtain ⟨T, D', rfl, hD', hD⟩ := exists_of_drawnClass_eq hf
    obtain ⟨T', E', rfl, hE', hE⟩ := exists_of_drawnClass_eq hg
    obtain ⟨S', hS'⟩ := isDrawn (T.tensor T')
    refine (drawnClass_homMk hS').trans (Quot.sound
      (Export.isDeformableTo_of_isTensor hD hE ?_ hS).isomorphic)
    show S'.figure = _
    rw [hS', hD', hE']
    rfl

end RibbonDiagramB.GraphCat

end
