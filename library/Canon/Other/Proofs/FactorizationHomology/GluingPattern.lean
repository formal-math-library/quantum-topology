import Canon.Other.Proofs.Category.CoendAlgebra
import Canon.Other.Proofs.Category.TensorPower
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Gluing patterns and their algebras

A gluing pattern records how `n` handles are attached to a disc. Two handles are linked, nested or
unlinked, with a sign, and each position has a crossing map of the coend algebra `F` of a braided
category with itself. The algebra of the pattern is `F^⊗n` with each copy a subalgebra, copies being
exchanged by these crossings.
-/

open CategoryTheory MonoidalCategory MonObj

noncomputable section

namespace Canon

universe v u

/-- A gluing pattern of rank `n`: a bijection from the ends `i`, `i'` of `n` handles to the `2 n`
places on the boundary of a disc, each `i` before its `i'`.


-/
structure GluingPattern (n : ℕ) where
  /-- The places of the ends. -/
  place : Fin n × Bool ≃ Fin (2 * n)
  /-- The first end of a handle comes first. -/
  lt : ∀ i, place (i, false) < place (i, true)

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n)

/-- The place of the end `i` of a handle. -/
abbrev fst (i : Fin n) : Fin (2 * n) := P.place (i, false)

/-- The place of the end `i'` of a handle. -/
abbrev snd (i : Fin n) : Fin (2 * n) := P.place (i, true)

/-- The handle `i` is linked with the handle `j` and starts first. For `i < j` this is a positive
linking, and for `j < i` a negative linking of `j` and `i`.


-/
def IsLinked (i j : Fin n) : Prop :=
  P.fst i < P.fst j ∧ P.fst j < P.snd i ∧ P.snd i < P.snd j

/-- The handle `j` is nested inside the handle `i`: a positive nesting for `i < j`.


-/
def IsNested (i j : Fin n) : Prop :=
  P.fst i < P.fst j ∧ P.snd j < P.snd i

/-- The handle `i` is unlinked from the handle `j` and lies before it: a positive unlinking for
`i < j`.


-/
def IsUnlinked (i j : Fin n) : Prop :=
  P.snd i < P.fst j

end GluingPattern

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The linked crossing on components: the passage from the arrangement of the second pair before
the first to that of the first before the second, when the ends of the two alternate. -/
def linkedComponent (V W : C) [HasRightDual V] [HasRightDual W] :
    ((Wᘁ : C) ⊗ W) ⊗ ((Vᘁ : C) ⊗ V) ≅ ((Vᘁ : C) ⊗ V) ⊗ ((Wᘁ : C) ⊗ W) where
  hom := tensorμ (Wᘁ : C) W (Vᘁ : C) V ≫ ((β_ (Wᘁ : C) (Vᘁ : C)).hom ⊗ₘ (β_ W V).hom) ≫
    tensorδ (Vᘁ : C) V (Wᘁ : C) W
  inv := tensorμ (Vᘁ : C) V (Wᘁ : C) W ≫ ((β_ (Wᘁ : C) (Vᘁ : C)).inv ⊗ₘ (β_ W V).inv) ≫
    tensorδ (Wᘁ : C) W (Vᘁ : C) V
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The nested crossing on components: the second pair crosses over the dual of the first object and
back under the object itself. -/
def nestedComponent (V W : C) [HasRightDual V] [HasRightDual W] :
    ((Wᘁ : C) ⊗ W) ⊗ ((Vᘁ : C) ⊗ V) ≅ ((Vᘁ : C) ⊗ V) ⊗ ((Wᘁ : C) ⊗ W) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ ((Wᘁ : C) ⊗ W) (Vᘁ : C)) V ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (Vᘁ : C) (β_ V ((Wᘁ : C) ⊗ W)).symm ≪≫ (α_ _ _ _).symm

/-- The linked crossing `L` of the coend algebra.


-/
def IsLinkedCrossing (F : CoendAlgebra C) (L : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt) : Prop :=
  ∀ (V W : C) [HasRightDual V] [HasRightDual W],
    (F.ι W ⊗ₘ F.ι V) ≫ L.hom = (linkedComponent V W).hom ≫ (F.ι V ⊗ₘ F.ι W)

/-- The nested crossing `N` of the coend algebra.


-/
def IsNestedCrossing (F : CoendAlgebra C) (N : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt) : Prop :=
  ∀ (V W : C) [HasRightDual V] [HasRightDual W],
    (F.ι W ⊗ₘ F.ι V) ≫ N.hom = (nestedComponent V W).hom ≫ (F.ι V ⊗ₘ F.ι W)

/-- The map `X` is the crossing of the copies `i` and `j` prescribed by the pattern: `L`, `N` or the
braiding `U` of the two copies when the handles are positively linked, nested or unlinked, and the
inverse of that one when they are negatively so.


-/
def GluingPattern.IsCrossing {n : ℕ} (P : GluingPattern n) (F : CoendAlgebra C) (i j : Fin n)
    (X : F.pt ⊗ F.pt ⟶ F.pt ⊗ F.pt) : Prop :=
  (P.IsLinked i j ∧ ∃ L, IsLinkedCrossing F L ∧ X = L.hom) ∨
  (P.IsLinked j i ∧ ∃ L, IsLinkedCrossing F L ∧ X = L.inv) ∨
  (P.IsNested i j ∧ ∃ N, IsNestedCrossing F N ∧ X = N.hom) ∨
  (P.IsNested j i ∧ ∃ N, IsNestedCrossing F N ∧ X = N.inv) ∨
  (P.IsUnlinked i j ∧ X = (β_ F.pt F.pt).hom) ∨
  (P.IsUnlinked j i ∧ X = (β_ F.pt F.pt).inv)

/-- The product, in increasing order, of copies of an object mapped into an algebra. -/
def orderedProd {X : C} (a : Mon C) : ∀ {n : ℕ}, (Fin n → (X ⟶ a.X)) → (tensorPow X n ⟶ a.X)
  | 0, _ => η[a.X]
  | _ + 1, e => (e 0 ⊗ₘ orderedProd a fun i => e i.succ) ≫ μ[a.X]

/-- An algebra `a` with algebra maps `e i` from the coend algebra is the algebra `a_P` of the
pattern: the product of the copies in increasing order identifies it with `F^⊗n`, and for `i < j` a
product of the `j`-th copy by the `i`-th is the crossing followed by the product in increasing
order.


-/
structure IsPatternAlgebra {n : ℕ} (P : GluingPattern n) (F : CoendAlgebra C) (a : Mon C)
    (e : Fin n → (F.toMon ⟶ a)) : Prop where
  /-- The underlying object is the power of the coend. -/
  isIso_orderedProd : IsIso (orderedProd a fun i => (e i).hom)
  /-- Two copies are exchanged by the crossing of their handles. -/
  exchange : ∀ i j, i < j → ∃ X, P.IsCrossing F i j X ∧
    ((e j).hom ⊗ₘ (e i).hom) ≫ μ[a.X] = X ≫ ((e i).hom ⊗ₘ (e j).hom) ≫ μ[a.X]

end Canon

end
