/-
Isomorphism classes of 1-morphisms with one adjoint on both sides.
-/
import Canon.Lemmas.BraidedDualizability.AdjointCorrector
import Canon.Lemmas.CobordismGeneral.Values.AdjunctionReflect
import Canon.Lemmas.StatementNotions.HomotopyOneCategory
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Classes of 1-morphisms with one adjoint on both sides

In the homotopy category of a bicategory the classes of the 1-morphisms with one adjoint on both
sides contain the isomorphisms and compose. Pseudofunctors preserve them and biequivalences
reflect them.

## Main definitions

* `StatementNotions.HomotopyOneCategory.ambidextrous`: these classes.

## Main results

* `StatementNotions.HomotopyOneCategory.ambidextrous_map_iff`: biequivalences.
-/

open CategoryTheory Bicategory BraidedDualizability.ThreeCells

namespace StatementNotions.HomotopyOneCategory

variable {B : Type*} [Bicategory B] {B' : Type*} [Bicategory B']

/-- The isomorphism classes of the 1-morphisms with one adjoint on both sides. -/
def ambidextrous (B : Type*) [Bicategory B] : MorphismProperty (HomotopyOneCategory B) :=
  fun X Y η => ∃ (w : X.as ⟶ Y.as) (v : Y.as ⟶ X.as), Nonempty (w ⊣ v) ∧ Nonempty (v ⊣ w) ∧
    homMk w = η

/-- An equivalence is an adjunction with invertible unit and counit. -/
theorem exists_adjunction_of_iso {a b : B} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ≅ f ≫ g)
    (ε : g ≫ f ≅ 𝟙 b) : ∃ adj : f ⊣ g, IsIso adj.unit ∧ IsIso adj.counit :=
  let e := Equivalence.mkOfAdjointifyCounit η ε
  ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩, e.unit.isIso_hom,
    e.counit.isIso_hom⟩

variable {X Y Z : HomotopyOneCategory B}

/-- An isomorphism of classes is the class of an equivalence. -/
theorem exists_equivalence_of_iso (i : X ≅ Y) :
    ∃ (f : X.as ⟶ Y.as) (g : Y.as ⟶ X.as), homMk f = i.hom ∧ homMk g = i.inv ∧
      Nonempty (𝟙 X.as ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 Y.as) := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep i.hom
  obtain ⟨g, hg⟩ := Quotient.exists_rep i.inv
  exact ⟨f, g, hf, hg,
    (homMk_eq_iff.1 ((congrArg₂ (· ≫ ·) hf hg).trans i.hom_inv_id)).map Iso.symm,
    homMk_eq_iff.1 ((congrArg₂ (· ≫ ·) hg hf).trans i.inv_hom_id)⟩

/-- An equivalence has its inverse as adjoint on both sides. -/
theorem ambidextrous_of_isIso (η : X ⟶ Y) [IsIso η] : ambidextrous B η := by
  obtain ⟨f, g, hf, -, ⟨u⟩, ⟨v⟩⟩ := exists_equivalence_of_iso (asIso η)
  exact ⟨f, g, (exists_adjunction_of_iso u v).nonempty,
    (exists_adjunction_of_iso v.symm u.symm).nonempty, hf⟩

instance : (ambidextrous B).IsMultiplicative where
  id_mem _ := ambidextrous_of_isIso _
  comp_mem := by
    rintro _ _ _ _ _ ⟨w, v, ⟨a⟩, ⟨b⟩, rfl⟩ ⟨w', v', ⟨a'⟩, ⟨b'⟩, rfl⟩
    exact ⟨w ≫ w', v' ≫ v, ⟨a.comp a'⟩, ⟨b'.comp b⟩, rfl⟩

/-- Pseudofunctors preserve these classes. -/
theorem ambidextrous_map (F : B ⥤ᵖ B') {η : X ⟶ Y} (h : ambidextrous B η) :
    ambidextrous B' ((map F).map η) := by
  obtain ⟨w, v, ⟨a⟩, ⟨b⟩, rfl⟩ := h
  exact ⟨F.map w, F.map v, ⟨F.mapAdjunction a⟩, ⟨F.mapAdjunction b⟩, rfl⟩

/-- Biequivalences preserve and reflect these classes. -/
theorem ambidextrous_map_iff {F : B ⥤ᵖ B'} (hF : F.IsBiequivalence) {η : X ⟶ Y} :
    ambidextrous B' ((map F).map η) ↔ ambidextrous B η := by
  refine ⟨fun ⟨w', v', ⟨a⟩, ⟨b⟩, h⟩ => ?_, ambidextrous_map F⟩
  obtain ⟨w, rfl⟩ := Quotient.exists_rep η
  have := hF.2
  obtain ⟨i⟩ : Nonempty (w' ≅ F.map w) := homMk_eq_iff.1 h
  let v := (F.mapFunctor Y.as X.as).objPreimage v'
  let j : v' ≅ F.map v := ((F.mapFunctor Y.as X.as).objObjPreimageIso v').symm
  obtain ⟨a⟩ := nonempty_adjunction_of_iso_left a i
  obtain ⟨a⟩ := nonempty_adjunction_of_iso_right a j
  obtain ⟨b⟩ := nonempty_adjunction_of_iso_left b j
  obtain ⟨b⟩ := nonempty_adjunction_of_iso_right b i
  obtain ⟨a, -⟩ := CobordismGeneral.Values.exists_adjunction_of_map F a
  obtain ⟨b, -⟩ := CobordismGeneral.Values.exists_adjunction_of_map F b
  exact ⟨w, v, ⟨a⟩, ⟨b⟩, rfl⟩

end StatementNotions.HomotopyOneCategory
