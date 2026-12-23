import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# The nerve of an opposite category

A chain of morphisms of `C` read backwards is a chain of morphisms of `Cᵒᵖ`.  This gives a map
from the nerve of `C` to the opposite of the nerve of `Cᵒᵖ`, and one from the nerve of `Cᵒᵖ` to
the opposite of the nerve of `C`; both are isomorphisms.

## Main definitions

* `SSet.nerveReverse C : nerve C ⟶ (nerve Cᵒᵖ).op`.
* `SSet.nerveOppositeIso C : nerve Cᵒᵖ ≅ (nerve C).op`.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace SSet

/-- The order-reversing functor of `{0, …, n}`. -/
def revFunctor (n : ℕ) : Fin (n + 1) ⥤ (Fin (n + 1))ᵒᵖ where
  obj i := op i.rev
  map f := (homOfLE (Fin.rev_le_rev.2 (leOfHom f))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The chain in `D` obtained by applying a functor `F : C ⥤ Dᵒᵖ` to a chain in `C` and reading it
backwards. -/
def reversedChain {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D] (F : C ⥤ Dᵒᵖ)
    {n : ℕ} (σ : ComposableArrows C n) : ComposableArrows D n :=
  revFunctor n ⋙ (σ ⋙ F).leftOp

private theorem rev_apply {a b : SimplexCategory} (φ : a ⟶ b) (i : Fin (a.len + 1)) :
    φ.toOrderHom i.rev = ((SimplexCategory.rev.map φ).toOrderHom i).rev := by
  rw [SimplexCategory.rev_map_apply, Fin.rev_rev]

private theorem rev_map_rev {a b : SimplexCategory} (φ : a ⟶ b) (i : Fin (a.len + 1)) :
    (SimplexCategory.rev.map φ).toOrderHom i.rev = (φ.toOrderHom i).rev := by
  rw [SimplexCategory.rev_map_apply, Fin.rev_rev]

private theorem map_heq {A B : Type*} [Preorder A] [Category* B] (G : A ⥤ B) {a b a' b' : A}
    (f : a ⟶ b) (f' : a' ⟶ b') (ha : a = a') (hb : b = b') : HEq (G.map f) (G.map f') := by
  subst ha hb
  rw [Subsingleton.elim f f']

private theorem map_unop_heq {A B : Type*} [Preorder A] [Category* B] (G : A ⥤ Bᵒᵖ)
    {a b a' b' : A} (f : a ⟶ b) (f' : a' ⟶ b') (ha : a = a') (hb : b = b') :
    HEq (G.map f).unop (G.map f').unop := by
  subst ha hb
  rw [Subsingleton.elim f f']

/-- Reading chains backwards through a contravariant functor, as a map into the opposite of a
nerve. -/
def nerveReverseAlong {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D] (F : C ⥤ Dᵒᵖ) :
    nerve C ⟶ (nerve D).op where
  app n := ↾fun σ ↦ opObjEquiv.symm (reversedChain F σ)
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine Functor.hext (fun i ↦ ?_) fun i j f ↦ ?_
    · change (F.obj (σ.obj (φ.unop.toOrderHom i.rev))).unop =
        (F.obj (σ.obj ((SimplexCategory.rev.map φ.unop).toOrderHom i).rev)).unop
      rw [SimplexCategory.rev_map_apply, Fin.rev_rev]
    · exact map_unop_heq (σ ⋙ F) _ _ (rev_apply φ.unop j) (rev_apply φ.unop i)

/-- A chain of `C` read backwards, as a chain of `Cᵒᵖ`: the map from the nerve of `C` to the
opposite of the nerve of `Cᵒᵖ`. -/
def nerveReverse (C : Type u) [Category.{v} C] : nerve C ⟶ (nerve Cᵒᵖ).op :=
  nerveReverseAlong (opOp C)

/-- The nerve of the opposite category is the opposite of the nerve. -/
def nerveOppositeIso (C : Type u) [Category.{v} C] : nerve Cᵒᵖ ≅ (nerve C).op where
  hom := nerveReverseAlong (𝟭 Cᵒᵖ)
  inv :=
    { app := fun n ↦ ↾fun σ ↦ (reversedChain (opOp C) (opObjEquiv σ))
      naturality := fun n m φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
        refine Functor.hext (fun i ↦ ?_) fun i j f ↦ ?_
        · change op ((opObjEquiv σ).obj ((SimplexCategory.rev.map φ.unop).toOrderHom i.rev)) =
            op ((opObjEquiv σ).obj (φ.unop.toOrderHom i).rev)
          rw [SimplexCategory.rev_map_apply, Fin.rev_rev]
        · exact map_unop_heq (opObjEquiv σ ⋙ opOp C) _ _
            (rev_map_rev φ.unop j) (rev_map_rev φ.unop i) }
  hom_inv_id := by
    ext n σ
    refine Functor.hext (fun i ↦ ?_) fun i j f ↦ ?_
    · change σ.obj i.rev.rev = σ.obj i
      rw [Fin.rev_rev]
    · exact map_heq σ _ _ (Fin.rev_rev _) (Fin.rev_rev _)
  inv_hom_id := by
    ext n σ
    refine Functor.hext (fun i ↦ ?_) fun i j f ↦ ?_
    · change (opObjEquiv σ).obj i.rev.rev = (opObjEquiv σ).obj i
      rw [Fin.rev_rev]
    · exact map_heq (opObjEquiv σ) _ _ (Fin.rev_rev _) (Fin.rev_rev _)

end SSet
