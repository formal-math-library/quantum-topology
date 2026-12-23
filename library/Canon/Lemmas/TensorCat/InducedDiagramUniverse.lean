/-
Induced diagrams of bimodule functors of any size.
-/
import Canon.TensorCat.TC.Subcategory

/-!
# Induced diagrams of any size

Every induced diagram of bimodule functors, of whatever size, is pulled back from the category
of all induced triples of 2-morphisms, which has the size of the categories of bimodule functors.

* `TensorCat.SubThreeCat.InducedTriple`: the category of a 2-morphism of each factor, a
  2-morphism of the composite and isomorphisms that exhibit it as induced.
* `TensorCat.SubThreeCat.InducedTriple.isInducedDiagram`: its three projections form an induced
  diagram.
-/

namespace TensorCat

open CategoryTheory Bicategory

universe w

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

namespace SubThreeCat

/-- A 2-morphism `H` of the composites with 2-morphisms `F` and `G` of the factors and
isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n` that exhibit it as induced by them. -/
@[ext]
structure InducedTriple (c : FinBimodCat.Composite M N P)
    (c' : FinBimodCat.Composite M' N' P') where
  /-- The 2-morphism of the first factor. -/
  left : M ⟶ M'
  /-- The 2-morphism of the second factor. -/
  right : N ⟶ N'
  /-- The induced 2-morphism. -/
  induced : P ⟶ P'
  /-- The comparison isomorphisms. -/
  iso : ∀ (m : M.carrier) (n : N.carrier),
    induced.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (left.toFunctor.obj m)).obj (right.toFunctor.obj n)
  isInducedIso : c.IsInducedIso c' left right induced iso

namespace InducedTriple

variable {c : FinBimodCat.Composite M N P} {c' : FinBimodCat.Composite M' N' P'}

/-- A morphism of induced triples: 3-morphisms of the factors and the one induced by them. -/
@[ext]
structure Hom (X Y : InducedTriple c c') where
  /-- The 3-morphism of the first factor. -/
  left : X.left ⟶ Y.left
  /-- The 3-morphism of the second factor. -/
  right : X.right ⟶ Y.right
  /-- The induced 3-morphism. -/
  induced : X.induced ⟶ Y.induced
  isInduced : IsInducedTransformation c c' X.iso Y.iso left right induced

/-- The triples form a category. -/
instance category : Category.{w + 1} (InducedTriple c c') where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, 𝟙 _, X.isInducedIso, X.isInducedIso, fun m n => by simp⟩
  comp {X Y Z} f g := ⟨f.left ≫ g.left, f.right ≫ g.right, f.induced ≫ g.induced,
    f.isInduced.1, g.isInduced.2.1, fun m n => by
      have h1 := f.isInduced.2.2 m n
      have h2 := g.isInduced.2.2 m n
      have h3 := (c'.functor.functor.map (g.left.1.app m)).naturality (f.right.1.app n)
      simp only [FinBimodCat.comp₂_val_app, Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rw [h2, reassoc_of% h1, reassoc_of% h3]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ :=
    Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The three projections form an induced diagram. -/
theorem isInducedDiagram :
    IsInducedDiagram c c'
      (J := InducedTriple c c')
      { obj := left, map := Hom.left, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
      { obj := right, map := Hom.right, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
      { obj := induced, map := Hom.induced, map_id := fun _ => rfl,
        map_comp := fun _ _ => rfl } :=
  ⟨iso, fun s => Hom.isInduced s⟩

end InducedTriple

end SubThreeCat

end TensorCat
