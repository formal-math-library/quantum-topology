import Canon.Other.Proofs.Category.MuegerCentre
import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Centralizers in semisimple braided categories

An object that centralizes the summands of a biproduct centralizes the biproduct. Hence, in a
semisimple braided category, transparency can be tested on simple objects, and the Müger centre is
trivial as soon as the unit is, up to isomorphism, its only simple object. We also compare
centralizers in a full braided subcategory with those in the ambient category.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Centralizing only depends on the isomorphism class of the first object. -/
theorem Centralizes.of_iso_left {X X' Y : C} (e : X ≅ X') (h : Centralizes X Y) :
    Centralizes X' Y :=
  (h.symm.of_iso_right e).symm

/-- An object that centralizes each summand of a biproduct centralizes the biproduct. -/
theorem Centralizes.of_isBilimit_right [Preadditive C] [MonoidalPreadditive C] {J : Type*}
    [Fintype J] {f : J → C} {b : Bicone f} (hb : b.IsBilimit) {X : C}
    (h : ∀ j, Centralizes X (f j)) : Centralizes X b.pt := by
  have total : X ◁ 𝟙 b.pt = ∑ j, X ◁ b.π j ≫ X ◁ b.ι j := by
    rw [← IsBilimit.total hb, whiskerLeft_sum]
    exact Finset.sum_congr rfl fun j _ => whiskerLeft_comp X _ _
  unfold Centralizes
  rw [← Category.id_comp (_ ≫ _), ← whiskerLeft_id, total, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, Centralizes.whiskerLeft_comp_monodromy X (b.ι j),
    ← Category.assoc (β_ X _).hom,
    show (β_ X (f j)).hom ≫ (β_ (f j) X).hom = 𝟙 _ from h j, Category.id_comp]

section Semisimple

variable [Preadditive C] [MonoidalPreadditive C] [IsSemisimpleCategory C]

/-- In a semisimple category an object that centralizes every simple object centralizes every
object. -/
theorem Centralizes.of_forall_simple {X : C} (h : ∀ Y : C, Simple Y → Centralizes X Y) (Y : C) :
    Centralizes X Y := by
  obtain ⟨n, f, hf, b, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimpleCategory.isSemisimpleObject Y
  exact (Centralizes.of_isBilimit_right hb fun i => h _ (hf i)).of_iso_right e.symm

/-- In a semisimple category transparency can be tested on the simple objects. -/
theorem muegerCentre_iff_simple {X : C} :
    muegerCentre C X ↔ ∀ Y : C, Simple Y → Centralizes X Y :=
  ⟨fun h Y _ => muegerCentre_iff.mp h Y,
    fun h => muegerCentre_iff.mpr (Centralizes.of_forall_simple h)⟩

omit [MonoidalPreadditive C] in
/-- A semisimple category has trivial Müger centre if its only simple transparent object is the
unit, up to isomorphism. -/
theorem hasTrivialMuegerCentre_of_simple
    (h : ∀ X : C, Simple X → muegerCentre C X → Nonempty (X ≅ 𝟙_ C)) :
    HasTrivialMuegerCentre C := by
  intro X hX
  obtain ⟨n, f, hf, b, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimpleCategory.isSemisimpleObject X
  have hi : ∀ i, Nonempty (f i ≅ 𝟙_ C) := fun i =>
    h _ (hf i) ((muegerCentre C).prop_of_retract
      ⟨b.ι i ≫ e.inv, e.hom ≫ b.π i, by simp [b.ι_π]⟩ hX)
  let u : ∀ i, f i ≅ 𝟙_ C := fun i => (hi i).some
  refine ⟨n,
    { pt := b.pt
      π := fun i => b.π i ≫ (u i).hom
      ι := fun i => (u i).inv ≫ b.ι i
      ι_π := fun i j => ?_ }, ⟨isBilimitOfTotal _ ?_⟩, ⟨e⟩⟩
  · rcases eq_or_ne i j with rfl | hij
    · simp [bicone_ι_π_self_assoc]
    · simp [bicone_ι_π_ne_assoc b hij, hij]
  · simpa using IsBilimit.total hb

omit [MonoidalPreadditive C] in
/-- In a semisimple category with simple unit, the Müger centre is trivial exactly when every
simple transparent object is isomorphic to the unit. -/
theorem hasTrivialMuegerCentre_iff_simple [HasKernels C] [Simple (𝟙_ C)] :
    HasTrivialMuegerCentre C ↔
      ∀ X : C, Simple X → muegerCentre C X → Nonempty (X ≅ 𝟙_ C) := by
  refine ⟨fun h X hX hX' => ?_, hasTrivialMuegerCentre_of_simple⟩
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h X hX'
  by_contra hne
  refine id_nonzero X ?_
  rw [← cancel_mono e.hom]
  refine hb.isLimit.hom_ext fun ⟨j⟩ => ?_
  have h0 : e.hom ≫ b.π j = 0 := by
    by_contra h0
    have := isIso_of_hom_simple h0
    exact hne ⟨asIso (e.hom ≫ b.π j)⟩
  simpa using h0

end Semisimple

section FullSubcategory

variable {P : ObjectProperty C} [P.IsMonoidal]

/-- Two objects of a full monoidal subcategory centralize each other exactly when they do so in
the ambient category. -/
theorem centralizes_fullSubcategory_iff (X Y : P.FullSubcategory) :
    Centralizes X Y ↔ Centralizes X.obj Y.obj :=
  ⟨fun h => congrArg (fun f : X ⊗ Y ⟶ X ⊗ Y => f.hom) h, fun h => P.hom_ext h⟩

/-- An object is transparent in a full monoidal subcategory exactly when it lies in the
centralizer of that subcategory. -/
theorem muegerCentre_fullSubcategory_iff (X : P.FullSubcategory) :
    muegerCentre P.FullSubcategory X ↔ centralizer P X.obj :=
  ⟨fun h Y hY => (centralizes_fullSubcategory_iff X ⟨Y, hY⟩).mp (muegerCentre_iff.mp h ⟨Y, hY⟩),
    fun h => muegerCentre_iff.mpr fun Y =>
      (centralizes_fullSubcategory_iff X Y).mpr (h Y.obj Y.property)⟩

end FullSubcategory

end Canon
