/-
Pseudofunctors on homotopy categories of bicategories.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.StatementNotions.HomotopyOneCategory

/-!
# Pseudofunctors on homotopy categories of bicategories

A pseudofunctor acts on isomorphism classes of 1-morphisms. A biequivalence gives an equivalence of
homotopy categories.

## Main definitions

* `StatementNotions.HomotopyOneCategory.map F`: the functor of a pseudofunctor `F`.
* `StatementNotions.HomotopyOneCategory.functor`: the homotopy categories of all bicategories.
-/

universe w v u

open CategoryTheory Bicategory

namespace StatementNotions.HomotopyOneCategory

variable {B : Type*} [Bicategory B] {B' : Type*} [Bicategory B'] (F : B ⥤ᵖ B')

/-- A pseudofunctor acts on classes of 1-morphisms. -/
def map : HomotopyOneCategory B ⥤ HomotopyOneCategory B' where
  obj a := ⟨F.obj a.as⟩
  map := Quotient.map F.map fun _ _ ⟨e⟩ => ⟨F.map₂Iso e⟩
  map_id a := Quotient.sound ⟨F.mapId a.as⟩
  map_comp := Quotient.ind fun f => Quotient.ind fun g => Quotient.sound ⟨F.mapComp f g⟩

theorem map_comp_map {B'' : Type*} [Bicategory B''] (G : B' ⥤ᵖ B'') :
    map F ⋙ map G = map (F.comp G) :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Quotient.inductionOn f fun _ => rfl)

/-- The homotopy categories of bicategories, as a functor. -/
def functor : Bicat.{w, v, u} ⥤ Cat.{v, u} where
  obj B := .of (HomotopyOneCategory B)
  map F := (map F).toCatHom
  map_id _ := congrArg Functor.toCatHom (Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (Quotient.inductionOn f fun _ => rfl))
  map_comp F G := congrArg Functor.toCatHom (map_comp_map F G).symm

/-- An equivalence becomes an isomorphism. -/
def isoOfEquivalence {a b : B} (e : a ≌ b) : (⟨a⟩ : HomotopyOneCategory B) ≅ ⟨b⟩ where
  hom := homMk e.hom
  inv := homMk e.inv
  hom_inv_id := Quotient.sound ⟨e.unit.symm⟩
  inv_hom_id := Quotient.sound ⟨e.counit⟩

/-- A biequivalence gives an equivalence of homotopy categories. -/
theorem isEquivalence_map (hF : F.IsBiequivalence) : (map F).IsEquivalence where
  faithful := ⟨fun {a b} => Quotient.ind fun f => Quotient.ind fun g h => by
    obtain ⟨e⟩ := homMk_eq_iff.1 h
    have := hF.2 a.as b.as
    exact homMk_eq_iff.2 ⟨(F.mapFunctor a.as b.as).preimageIso e⟩⟩
  full := ⟨fun {a b} => Quotient.ind fun f => by
    have := hF.2 a.as b.as
    exact ⟨homMk ((F.mapFunctor a.as b.as).objPreimage f),
      Quotient.sound ⟨(F.mapFunctor a.as b.as).objObjPreimageIso f⟩⟩⟩
  essSurj := ⟨fun b => (hF.1 b.as).elim fun a h => ⟨⟨a⟩, h.map isoOfEquivalence⟩⟩

end StatementNotions.HomotopyOneCategory
