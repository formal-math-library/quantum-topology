/-
Homotopy categories of a diagram of Segal spaces through their homotopy 2-categories.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.HoCat
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ArrowFunctor
import Canon.Lemmas.StatementNotions.HomotopyOneCategory
import Canon.StatementNotions.HomotopyBicategoryMap.Diagram

/-!
# Homotopy categories through homotopy 2-categories

The homotopy category of a complete Segal space has the objects of its homotopy 2-category, and
their classes of 1-morphisms. This is compatible with maps of Segal spaces, so the homotopy
categories of a diagram over `Γ` are the categories of classes of 1-morphisms.

## Main definitions

* `StatementNotions.toHoCat hc`: the functor from classes of 1-morphisms to the homotopy category.
* `StatementNotions.classDiagram hA`: the categories of classes of 1-morphisms of a diagram over `Γ`.

## Main results

* `StatementNotions.isEquivalence_toHoCat`
* `StatementNotions.segalDiagram_classDiagram`
-/

universe u v w

noncomputable section

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie FieldTheoryResults
open FurtherTheory.FusionLoops.HigherCat (isCompleteNFoldSegal_homSpace
  isEquivalentObj_iff_of_isCompleteNFoldSegal)

namespace StatementNotions

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
  (hc : IsCompleteNFoldSegal X)

/-- The functor from classes of 1-morphisms to the homotopy category. -/
def toHoCat : HomotopyOneCategory (Bicat.of (HomotopyBicategory X hX)) ⥤ hoCat X where
  obj a := hoCat.mk a.as.obj
  map := Quotient.lift (fun f => hoCat.homMk (HomotopyBicategory.Hom.arrow f))
    fun _ _ ⟨e⟩ => homMk_arrow_eq_of_iso hc e
  map_id a := homMk_arrow_id a.as
  map_comp := Quotient.ind fun f => Quotient.ind fun g => homMk_arrow_comp hc f g

instance isEquivalence_toHoCat : (toHoCat (hX := hX) hc).IsEquivalence where
  faithful := ⟨fun {a b} => Quotient.ind fun f => Quotient.ind fun g h =>
    Quotient.sound (nonempty_iso_of_component_eq (h := isSegalSpace_zeroSlice hX) hc
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hc _ _) _ _).1
        ((FurtherTheory.FusionLoops.HigherCat.HoCatSanity.hoCat.homMk_eq_iff_of_isNFoldSegal
          hX _ _).1 h)))⟩
  full := ⟨fun {a b} u => by
    obtain ⟨p, rfl⟩ := hoCat.exists_homMk_eq (isSegalSpace_zeroSlice hX) u
    exact ⟨HomotopyOneCategory.homMk (HomotopyBicategory.homMk p), rfl⟩⟩
  essSurj := ⟨fun a => ⟨⟨⟨a.as⟩⟩, ⟨Iso.refl _⟩⟩⟩

/-- Images of classes. -/
theorem map_comp_toHoCat {Y : NUpleSimplicialSpace.{u} (n + 2)} {hY : IsNFoldSegal Y}
    (hc' : IsCompleteNFoldSegal Y) (φ : X ⟶ Y) :
    HomotopyOneCategory.map (homotopyBicategoryMap (hX := hX) (hY := hY) φ) ⋙ toHoCat hc' =
      toHoCat hc ⋙ hoCat.map φ :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Quotient.inductionOn f fun _ =>
    (hoCat.map_map_homMk φ _).symm)

/-- Diagrams with equivalent values have invertible Segal functors together. -/
theorem segalDiagram_of_levelwise {P P' : SegalGamma ⥤ Cat.{v, u}} (η : P ⟶ P')
    (h : ∀ m, (SegalDiagram.levelFunctor η m).IsEquivalence) (hP : SegalDiagram P') :
    SegalDiagram P := fun m => by
  have := h 1
  have := h m
  have := hP m
  have e : gammaSegal P m ⋙ Functor.pi (fun _ => SegalDiagram.levelFunctor η 1) =
      SegalDiagram.levelFunctor η m ⋙ gammaSegal P' m :=
    Functor.pi_ext _ _ fun i => SegalDiagram.levelFunctor_comm η (SegalGamma.segalMorphism m i)
  have : (gammaSegal P m ⋙ Functor.pi (fun _ => SegalDiagram.levelFunctor η 1)).IsEquivalence := by
    rw [e]
    infer_instance
  exact Functor.isEquivalence_of_comp_right (gammaSegal P m)
    (Functor.pi fun _ => SegalDiagram.levelFunctor η 1)

section Gamma

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (hA : ∀ m, IsCompleteNFoldSegal (A.obj m))

/-- The homotopy categories of a diagram over `Γ`, as classes of 1-morphisms. -/
abbrev classDiagram (hA : ∀ m, IsNFoldSegal (A.obj m)) : SegalGamma ⥤ Cat.{u, u} :=
  homotopyBicategories A hA ⋙ HomotopyOneCategory.functor

/-- They are the homotopy categories. -/
def classDiagramMap : classDiagram (fun m => (hA m).1) ⟶ hoDiagram A where
  app m := (toHoCat (hA m)).toCatHom
  naturality _ _ f := congrArg Functor.toCatHom (map_comp_toHoCat (hA _) (hA _) (A.map f))

/-- The Segal functors of classes of 1-morphisms are invertible when those of the homotopy
categories are. -/
theorem segalDiagram_classDiagram (hP : SegalDiagram (hoDiagram A)) :
    SegalDiagram (classDiagram fun m => (hA m).1) :=
  segalDiagram_of_levelwise (classDiagramMap hA)
    (fun m => isEquivalence_toHoCat (hX := (hA m).1) (hA m)) hP

end Gamma

end StatementNotions
