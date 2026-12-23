/-
Numbers as the associators and unitors of a tricategory.
-/
import Canon.CategoryTheory.Tricategory.Algebraic
import Canon.Lemmas.StatementNotions.Tricategory.OrderedMonoid
import Mathlib.Algebra.Order.Group.Defs

/-!
# Numbers as associators and unitors

An ordered commutative group `H` is a bicategory with one object, the elements of `H` as 1-morphisms
and the inequalities of `H` as 2-morphisms.  Take it as the bicategory of morphisms between any two
objects of a set `O`, with the product of `H` as the composition.  Then every family of elements of
`H` is a family of associators or of unitors.

* `ComplementaryLemmas.NumberCells.composition`, `ComplementaryLemmas.NumberCells.identity`: the composition and
  the identities.
* `ComplementaryLemmas.NumberCells.associator α`: the associators with the components `α`.
* `ComplementaryLemmas.NumberCells.leftUnitor l`, `ComplementaryLemmas.NumberCells.rightUnitor r`: the unitors.
* `ComplementaryLemmas.NumberCells.eq_of_iso`: isomorphic 1-morphisms are equal elements of `H`.
-/

universe w v u a b

open CategoryTheory Bicategory StatementNotions AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace ComplementaryLemmas.NumberCells

variable {H : Type a} [CommGroup H] [PartialOrder H] [IsOrderedMonoid H]

section

variable {x y : OrderedDeloop H} {f g : x ⟶ y}

/-- Equal elements are isomorphic 1-morphisms. -/
def isoOfEq (h : (f : H) = g) : f ≅ g := eqToIso h

/-- Isomorphic 1-morphisms are equal elements. -/
theorem eq_of_iso (e : f ≅ g) : (f : H) = g :=
  le_antisymm (α := H) (leOfHom e.hom) (leOfHom e.inv)

end

variable (H) in
/-- The product of the group as a composition. -/
def composition : OrderedDeloop H × OrderedDeloop H ⥤ᵖ OrderedDeloop H where
  obj _ := ⟨⟩
  map f := (f.1 * f.2 : H)
  map₂ η := homOfLE (mul_le_mul' (leOfHom (X := H) η.1) (leOfHom (X := H) η.2))
  mapId _ := isoOfEq (mul_one (1 : H))
  mapComp f g := isoOfEq (mul_mul_mul_comm (f.1 : H) g.1 f.2 g.2)
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
  map₂_whisker_right _ _ := Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_left_unitor _ := Subsingleton.elim _ _
  map₂_right_unitor _ := Subsingleton.elim _ _

variable (H) in
/-- The identity. -/
def identity : LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ OrderedDeloop H where
  obj _ := ⟨⟩
  map _ := (1 : H)
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := isoOfEq (mul_one (1 : H)).symm
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
  map₂_whisker_right _ _ := Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_left_unitor _ := Subsingleton.elim _ _
  map₂_right_unitor _ := Subsingleton.elim _ _

/-- Every element is an equivalence of pseudofunctors with the same values on 1-morphisms. -/
def equiv {B : Type u} [Bicategory.{w, v} B] {F G : B ⥤ᵖ OrderedDeloop H}
    (hFG : ∀ {x y : B} (f : x ⟶ y), (F.map f : H) = G.map f) (h : H) : F ≌ G where
  hom := .mk (fun _ => (h : H))
    (fun f => isoOfEq ((mul_comm _ _).trans (congrArg (h * ·) (hFG f))))
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    fun _ _ => Subsingleton.elim _ _
  inv := .mk (fun _ => (h⁻¹ : H))
    (fun f => isoOfEq ((mul_comm _ _).trans (congrArg (h⁻¹ * ·) (hFG f).symm)))
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    fun _ _ => Subsingleton.elim _ _
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => isoOfEq (mul_inv_cancel h).symm)
    fun _ => Subsingleton.elim _ _
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => isoOfEq (inv_mul_cancel h))
    fun _ => Subsingleton.elim _ _
  left_triangle :=
    Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun _ => Subsingleton.elim _ _)

variable {O : Type b}

/-- The associators with the components `α`. -/
def associator (α : O → O → O → O → H) (a b c d : O) :
    assocSource (Hom := fun _ _ => OrderedDeloop H) (fun _ _ _ => composition H) a b c d ≌
      assocTarget (Hom := fun _ _ => OrderedDeloop H) (fun _ _ _ => composition H) a b c d :=
  equiv (fun f => mul_assoc (f.1.1 : H) f.1.2 f.2) (α a b c d)

/-- The left unitors with the components `l`. -/
def leftUnitor (l : O → O → H) (a b : O) :
    idComp (Hom := fun _ _ => OrderedDeloop H) (fun _ _ _ => composition H) (fun _ => identity H) a
      b ≌ Pseudofunctor.id (OrderedDeloop H) :=
  equiv (fun f => one_mul (f : H)) (l a b)

/-- The right unitors with the components `r`. -/
def rightUnitor (r : O → O → H) (a b : O) :
    compId (Hom := fun _ _ => OrderedDeloop H) (fun _ _ _ => composition H) (fun _ => identity H) a
      b ≌ Pseudofunctor.id (OrderedDeloop H) :=
  equiv (fun f => mul_one (f : H)) (r a b)

end ComplementaryLemmas.NumberCells
