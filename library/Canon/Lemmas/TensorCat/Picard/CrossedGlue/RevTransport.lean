/-
Braided autoequivalences for the reversed braiding.
-/
import Canon.Lemmas.TensorCat.Picard.PicardTransportData

/-!
# Braided autoequivalences and the reversed braiding

The braided autoequivalences of a braided category are those of the category with the reversed
braiding, composed in the same way.

* `TensorCat.revAut`, `TensorCat.revAutMap`: a braided autoequivalence, and a morphism of them,
  for the reversed braiding.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid

open Functor.LaxMonoidal

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [inst : BraidedCategory C.carrier]

variable (C) in
/-- Braided autoequivalences for the reversed braiding. -/
abbrev RevAutGroupoid : Type (w + 1) :=
  @BraidedAutGroupoid k _ C.carrier _ _ (reverseBraiding C.carrier) _ _

omit inst

-- The braiding is implicit below, so that it is found from the arguments.
variable {inst : BraidedCategory C.carrier}

/-- A braided autoequivalence is one for the reversed braiding. -/
def revAut (F : BraidedAutGroupoid k C.carrier) : RevAutGroupoid C :=
  ⟨⟨F.of.obj, F.of.property.1, F.of.property.2.1, F.of.property.2.2.1, fun X Y => by
    have := F.of.property.1.2
    have h := F.of.property.2.2.2 Y X
    change μ F.of.obj.toFunctor X Y ≫ F.of.obj.map (β_ Y X).inv =
      (β_ (F.of.obj.obj Y) (F.of.obj.obj X)).inv ≫ μ F.of.obj.toFunctor Y X
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]⟩⟩

/-- A morphism of braided autoequivalences, for the reversed braiding. -/
def revAutMap {F G : BraidedAutGroupoid k C.carrier} (f : F ⟶ G) : revAut F ⟶ revAut G :=
  ⟨ObjectProperty.isoMk _ ((ObjectProperty.ι _).mapIso f.iso)⟩

/-- Reversing respects composition. -/
theorem revAutMap_comp {F G H : BraidedAutGroupoid k C.carrier} (f : F ⟶ G) (g : G ⟶ H) :
    revAutMap (f ≫ g) = revAutMap f ≫ revAutMap g :=
  let := reverseBraiding C.carrier
  hom_ext fun _ => rfl

/-- Reversing respects whiskering on the right. -/
theorem revAutMap_whiskerRight {F G : BraidedAutGroupoid k C.carrier} (f : F ⟶ G)
    (H : BraidedAutGroupoid k C.carrier) : revAutMap (f ▷ H) = revAutMap f ▷ revAut H :=
  let := reverseBraiding C.carrier
  hom_ext fun _ => rfl

/-- Reversing respects whiskering on the left. -/
theorem revAutMap_whiskerLeft (H : BraidedAutGroupoid k C.carrier)
    {F G : BraidedAutGroupoid k C.carrier} (f : F ⟶ G) :
    revAutMap (H ◁ f) = revAut H ◁ revAutMap f :=
  let := reverseBraiding C.carrier
  hom_ext fun _ => rfl

/-- Reversing respects the associator. -/
theorem revAutMap_associator (F G H : BraidedAutGroupoid k C.carrier) :
    revAutMap (α_ F G H).hom = (α_ (revAut F) (revAut G) (revAut H)).hom :=
  let := reverseBraiding C.carrier
  hom_ext fun _ => rfl

end TensorCat

end
