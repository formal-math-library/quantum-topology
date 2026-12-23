import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The part on which an involution is minus one

In an idempotent complete additive category in which `2` is invertible an involution of the
identity splits every object into the part that it fixes and the part that it negates.  Maps from a
negated object factor through the negated part, so they vanish if they do so to negated retracts.

## Main results

* `SatakeTheory.exists_negatedPart`: the negated part as a retract.
* `SatakeTheory.subsingleton_hom_of_negatedParts`: maps out of negated objects.
-/

open CategoryTheory Idempotents

namespace SatakeTheory

variable {C : Type*} [Category* C] [Preadditive C] {t : ∀ X : C, X ⟶ X}
  (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ t Y = t X ≫ f) (htt : ∀ X, t X ≫ t X = 𝟙 X)

include hnat in
/-- A retract through maps that the involution negates is negated. -/
theorem eq_neg_id_of_retract {X Y : C} {i : X ⟶ Y} {r : Y ⟶ X} (h : i ≫ r = 𝟙 X)
    (hi : i ≫ t Y = -i) : t X = -𝟙 X := by
  calc t X = (t X ≫ i) ≫ r := by rw [Category.assoc, h, Category.comp_id]
    _ = -𝟙 X := by rw [← hnat, hi, Preadditive.neg_comp, h]

variable [IsIdempotentComplete C] (h2 : ∀ X : C, IsIso (𝟙 X + 𝟙 X))

include hnat htt h2 in
/-- **The negated part** of an object: a retract that the involution negates, through which every
map that it negates factors. -/
theorem exists_negatedPart (Y : C) :
    ∃ (G : C) (i : G ⟶ Y) (r : Y ⟶ G), i ≫ r = 𝟙 G ∧ t G = -𝟙 G ∧
      ∀ {X : C} (f : X ⟶ Y), f ≫ t Y = -f → f ≫ r ≫ i = f := by
  have := h2 Y
  let c : Y ⟶ Y := inv (𝟙 Y + 𝟙 Y)
  let d : Y ⟶ Y := 𝟙 Y - t Y
  have htd : t Y ≫ d = -d := by simp [d, Preadditive.comp_sub, htt]
  have hd : d ≫ d = (𝟙 Y + 𝟙 Y) ≫ d := by
    rw [show d ≫ d = d - t Y ≫ d by simp [d, Preadditive.sub_comp], htd]
    simp [Preadditive.add_comp]
  have hcd : d ≫ c = c ≫ d := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    simp
  have he : (c ≫ d) ≫ c ≫ d = c ≫ d := by
    rw [Category.assoc, ← Category.assoc d c d, hcd, Category.assoc, hd, IsIso.inv_hom_id_assoc]
  obtain ⟨G, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split Y (c ≫ d) he
  have hi : i ≫ t Y = -i := by
    have hdt : d ≫ t Y = -d := by rw [hnat, htd]
    calc i ≫ t Y = i ≫ (r ≫ i) ≫ t Y := by rw [Category.assoc, reassoc_of% hir]
      _ = -(i ≫ r ≫ i) := by
        rw [hri, Category.assoc, hdt, Preadditive.comp_neg, Preadditive.comp_neg]
      _ = -i := by rw [reassoc_of% hir]
  refine ⟨G, i, r, hir, eq_neg_id_of_retract hnat hir hi, fun {X} f hf => ?_⟩
  rw [hri, ← hcd, ← Category.assoc]
  have : f ≫ d = f ≫ (𝟙 Y + 𝟙 Y) := by
    simp [d, Preadditive.comp_sub, Preadditive.comp_add, hf]
  rw [this, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

include hnat htt h2 in
/-- **There is one map from a negated object** when there is one to each negated retract of the
target. -/
theorem subsingleton_hom_of_negatedParts {X Y : C} (hX : t X = -𝟙 X)
    (h : ∀ (G : C) (i : G ⟶ Y) (r : Y ⟶ G), i ≫ r = 𝟙 G → t G = -𝟙 G → Subsingleton (X ⟶ G)) :
    Subsingleton (X ⟶ Y) := by
  obtain ⟨G, i, r, hir, hG, hfac⟩ := exists_negatedPart hnat htt h2 Y
  have hneg : ∀ f : X ⟶ Y, f ≫ t Y = -f := fun f => by
    rw [hnat, hX, Preadditive.neg_comp, Category.id_comp]
  have := h G i r hir hG
  refine ⟨fun f g => ?_⟩
  rw [← hfac f (hneg f), ← hfac g (hneg g), ← Category.assoc, ← Category.assoc,
    Subsingleton.elim (f ≫ r) (g ≫ r)]

end SatakeTheory
