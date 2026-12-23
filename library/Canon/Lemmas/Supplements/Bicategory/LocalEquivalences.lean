import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.Lemmas.Bicategory.HomFrom
import Canon.Lemmas.Supplements.Bicategory.LiftCells

/-!
# Equivalences on the categories of 1-morphisms that preserve composition

Let `C` be a bicategory with an object `o` such that natural transformations between composition
with `f` and with `g`, on 1-morphisms out of `o`, are 2-morphisms from `f` to `g`.  Equivalences
from the categories of 1-morphisms of `C` to those of a bicategory `B` that carry composition to
composition, naturally, are then the values of a homomorphism: coherence is automatic.

## Main definitions

* `Supplements.LocalEquivalences`: the data.
* `Supplements.LocalEquivalences.toPseudofunctor`: the homomorphism.
-/

universe w v u₁ u₂

open CategoryTheory Bicategory

noncomputable section

namespace Supplements

variable (C : Type u₁) [Bicategory.{w, v} C] (B : Type u₂) [Bicategory.{w, v} B]

/-- Equivalences from the categories of 1-morphisms of `C` to those of `B` that carry composition of
1-morphisms out of an object `o` to composition, where 2-morphisms of `C` are seen from `o`. -/
structure LocalEquivalences where
  /-- The object of `B`. -/
  obj : C → B
  /-- The functor on 1-morphisms and 2-morphisms. -/
  functor (a b : C) : (a ⟶ b) ⥤ (obj a ⟶ obj b)
  /-- It is an equivalence. -/
  isEquivalence (a b : C) : (functor a b).IsEquivalence
  /-- The object from which 2-morphisms are seen. -/
  o : C
  /-- Every natural transformation between compositions is that of a 2-morphism. -/
  full (a b : C) : (postcomposing o a b).Full
  /-- Of exactly one. -/
  faithful (a b : C) : (postcomposing o a b).Faithful
  /-- Composition is carried to composition. -/
  compIso {a b : C} (f : o ⟶ a) (g : a ⟶ b) :
    (functor o a).obj f ≫ (functor a b).obj g ≅ (functor o b).obj (f ≫ g)
  /-- Naturally in the first 1-morphism. -/
  whiskerRight_compIso {a b : C} {f f' : o ⟶ a} (η : f ⟶ f') (g : a ⟶ b) :
    (functor o a).map η ▷ (functor a b).obj g ≫ (compIso f' g).hom =
      (compIso f g).hom ≫ (functor o b).map (η ▷ g)
  /-- Naturally in the second 1-morphism. -/
  whiskerLeft_compIso {a b : C} (f : o ⟶ a) {g g' : a ⟶ b} (η : g ⟶ g') :
    (functor o a).obj f ◁ (functor a b).map η ≫ (compIso f g').hom =
      (compIso f g).hom ≫ (functor o b).map (f ◁ η)

/-- A square with invertible sides, read backwards. -/
theorem comp_inv_of_comp_hom {D : Type*} [Category* D] {x x' y y' : D} {i : x ≅ x'} {j : y ≅ y'}
    {p : x ⟶ y} {q : x' ⟶ y'} (e : p ≫ j.hom = i.hom ≫ q) : q ≫ j.inv = i.inv ≫ p := by
  rw [Iso.comp_inv_eq, Category.assoc, e, Iso.inv_hom_id_assoc]

namespace LocalEquivalences

variable {C B} (L : LocalEquivalences C B)

attribute [local instance] isEquivalence full faithful

/-- Composition with the 1-morphisms of `B`, on labelled 1-morphisms out of `o`. -/
abbrev seen (a b : C) : (L.obj a ⟶ L.obj b) ⥤ (L.o ⟶ a) ⥤ (L.obj L.o ⟶ L.obj b) :=
  postcomposing _ _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (L.functor L.o a)

/-- It is composition with the 1-morphisms of `C`. -/
def seenIso (a b : C) : postcomposing L.o a b ⋙
      (Functor.whiskeringRight _ _ _).obj (L.functor L.o b) ≅ L.functor a b ⋙ L.seen a b :=
  NatIso.ofComponents
    (fun g => NatIso.ofComponents (fun f => (L.compIso f g).symm) fun η =>
      comp_inv_of_comp_hom (L.whiskerRight_compIso η g))
    fun η => NatTrans.ext (funext fun f => comp_inv_of_comp_hom (L.whiskerLeft_compIso f η))

/-- Composition with the 1-morphisms of `B` through an inverse of the equivalence. -/
def seenInverseIso (a b : C) :
    (L.functor a b).asEquivalence.inverse ⋙ postcomposing L.o a b ⋙
      (Functor.whiskeringRight _ _ _).obj (L.functor L.o b) ≅ L.seen a b :=
  Functor.isoWhiskerLeft _ (L.seenIso a b) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (L.functor a b).asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _

instance full_seen (a b : C) : (L.seen a b).Full :=
  Functor.Full.of_iso (L.seenInverseIso a b)

instance faithful_seen (a b : C) : (L.seen a b).Faithful :=
  Functor.Faithful.of_iso (L.seenInverseIso a b)

/-- The cells of `B` over those of `C`, seen from the object. -/
def liftCells : LiftCells (homFrom (L.obj L.o)) (homFrom L.o) where
  obj := L.obj
  map f := (L.functor _ _).obj f
  map₂ η := (L.functor _ _).map η
  app c := (L.functor L.o c).toCatHom
  square {a b} g := Cat.Hom.isoMk ((L.seenIso a b).app g)
  overCell {a b f g} η := Cat.Hom₂.ext ((L.seenIso a b).hom.naturality η)
  bijective {a b} p q := ⟨fun s s' h => (L.seen a b).map_injective (congrArg Cat.Hom₂.toNatTrans h),
    fun t => by
      obtain ⟨s, hs⟩ := (L.seen a b).map_surjective (Y := q) t.toNatTrans
      exact ⟨s, Cat.Hom₂.ext hs⟩⟩

/-- The homomorphism whose values are the given ones. -/
def toPseudofunctor : C ⥤ᵖ B :=
  L.liftCells.lift

/-- If every object of `B` is equivalent to a value, the homomorphism is a biequivalence. -/
theorem isBiequivalence_toPseudofunctor
    (h : ∀ b : B, ∃ c : C, Nonempty (Bicategory.Equivalence (L.obj c) b)) :
    L.toPseudofunctor.IsBiequivalence :=
  ⟨h, L.isEquivalence⟩

end LocalEquivalences

end Supplements

end
