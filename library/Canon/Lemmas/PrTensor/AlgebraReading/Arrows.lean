import Canon.Lemmas.ComparisonTheorems.TCPresentation.DiagramTransport
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.ValueCocone

/-!
# Diagrams of categories on the nerve of a category

A diagram of categories on the nerve of a category `J` has a functor for every arrow of `J` and an
isomorphism for every commutative triangle.

## Main definitions

* `ComparisonTheorems.TCPresentation.CatDiagram.value`: the category at an object.
* `ComparisonTheorems.TCPresentation.CatDiagram.arrow`: the functor of an arrow.
* `ComparisonTheorems.TCPresentation.CatDiagram.arrowComp`: the isomorphism of a commutative triangle.
-/

universe v v₁ u u₁

open CategoryTheory SSet Simplicial

namespace ComparisonTheorems.TCPresentation.CatDiagram

variable {J : Type u} [Category.{v} J] (A : CatDiagram.{max u v, v₁, u₁} (nerve J))
  {w x y z : J}

/-- The category of a diagram at an object of `J`. -/
def value (x : J) : Type u₁ :=
  A.obj (nerveEquiv.symm x : (nerve J) _⦋0⦌)

instance (x : J) : Category.{v₁} (A.value x) :=
  A.category _

/-- The functor of a diagram at an arrow of `J`. -/
def arrow (f : x ⟶ y) : A.value x ⥤ A.value y :=
  A.map (nerve.edgeMk f)

/-- The isomorphism of a diagram at a commutative triangle of `J`. -/
noncomputable def arrowComp {f : x ⟶ y} {g : y ⟶ z} {k : x ⟶ z} (h : f ≫ g = k) :
    A.arrow f ⋙ A.arrow g ≅ A.arrow k :=
  A.comp ((nerve.nonempty_compStruct_iff f g k).2 h).some

variable {A}

/-- The isomorphisms of four commutative triangles with common arrows are compatible. -/
theorem IsCoherent.arrowComp_assoc (hA : A.IsCoherent) {f : w ⟶ x} {g : x ⟶ y} {k : y ⟶ z}
    {fg : w ⟶ y} {gk : x ⟶ z} {l : w ⟶ z} (h₃ : f ≫ g = fg) (h₁ : fg ≫ k = l) (h₀ : g ≫ k = gk)
    (h₂ : f ≫ gk = l) (p : A.value w) :
    (A.arrow k).map ((A.arrowComp h₃).hom.app p) ≫ (A.arrowComp h₁).hom.app p =
      (A.arrowComp h₀).hom.app ((A.arrow f).obj p) ≫ (A.arrowComp h₂).hom.app p := by
  obtain ⟨s, e₀, e₁, e₂, e₃⟩ := areFaces_nerve ((nerve.nonempty_compStruct_iff g k gk).2 h₀).some
    ((nerve.nonempty_compStruct_iff fg k l).2 h₁).some
    ((nerve.nonempty_compStruct_iff f gk l).2 h₂).some
    ((nerve.nonempty_compStruct_iff f g fg).2 h₃).some
  exact hA.comp_assoc _ _ _ _ s e₀ e₁ e₂ e₃ p

end ComparisonTheorems.TCPresentation.CatDiagram
