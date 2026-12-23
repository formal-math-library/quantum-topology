/-
Classes of objects closed under tensor products, direct sums and direct summands, and fully faithful
monoidal functors.
-/
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Generated classes and fully faithful monoidal functors

Let `F : C ⥤ D` be a fully faithful additive monoidal functor of preadditive monoidal categories,
`C` with split idempotents, and let `P` be a class of objects of `C` closed under tensor products,
direct sums and retracts.  Then so is the class `P.map F` of the objects isomorphic to some `F X`
with `X` in `P` (`CategoryTheory.ObjectProperty.isMonoidal_map`, `isStableUnderRetracts_map`,
`map_pt`), and `X` is in `P` when `F X` is in `P.map F` (`prop_of_map`).
-/

universe v v' u u'

namespace CategoryTheory.ObjectProperty

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
  (P : ObjectProperty C)

variable {P} in
/-- A class closed under isomorphisms contains the objects whose images are in its image under a
fully faithful functor. -/
theorem prop_of_map [F.Full] [F.Faithful] [P.IsClosedUnderIsomorphisms] {X : C}
    (h : P.map F (F.obj X)) : P X := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := h
  exact P.prop_of_iso (F.preimageIso e) hY

/-- The image of a class closed under tensor products is closed under tensor products. -/
theorem isMonoidal_map [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] [P.IsMonoidal] :
    (P.map F).IsMonoidal where
  prop_unit := ⟨_, P.prop_unit, ⟨(Functor.Monoidal.εIso F).symm⟩⟩
  prop_tensor _ _ := by
    rintro ⟨X, hX, ⟨e⟩⟩ ⟨Y, hY, ⟨e'⟩⟩
    exact ⟨_, P.prop_tensor hX hY, ⟨(Functor.Monoidal.μIso F X Y).symm ≪≫ (e ⊗ᵢ e')⟩⟩

/-- The image of a class closed under retracts under a fully faithful functor from a category with
split idempotents is closed under retracts. -/
theorem isStableUnderRetracts_map [F.Full] [F.Faithful] [IsIdempotentComplete C]
    [P.IsStableUnderRetracts] : (P.map F).IsStableUnderRetracts where
  of_retract {M N} r := by
    rintro ⟨X, hX, ⟨e⟩⟩
    let r' : Retract M (F.obj X) := r.trans (Retract.ofIso e.symm)
    obtain ⟨Y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X
      (F.preimage (r'.r ≫ r'.i)) (F.map_injective (by simp))
    have h : F.map p ≫ F.map i = r'.r ≫ r'.i := by rw [← F.map_comp, hpi, F.map_preimage]
    refine ⟨Y, P.prop_of_retract ⟨i, p, hip⟩ hX, ⟨⟨F.map i ≫ r'.r, r'.i ≫ F.map p, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, ← reassoc_of% h, ← F.map_comp, ← F.map_comp, ← F.map_comp, hip,
        Category.comp_id, hip, F.map_id]
    · rw [Category.assoc, reassoc_of% h, r'.retract_assoc, r'.retract]

/-- The image of a class closed under direct sums under an additive functor is closed under direct
sums. -/
theorem map_pt [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [F.Additive]
    (hP : ∀ (X Y : C) (b : BinaryBicone X Y), b.IsBilimit → P X → P Y → P b.pt) {M N : D}
    (b : BinaryBicone M N) (hb : b.IsBilimit) (hM : P.map F M) (hN : P.map F N) :
    P.map F b.pt := by
  obtain ⟨X, hX, ⟨e⟩⟩ := hM
  obtain ⟨Y, hY, ⟨e'⟩⟩ := hN
  refine ⟨X ⊞ Y, hP X Y _ (BinaryBiproduct.isBilimit X Y) hX hY,
    ⟨⟨F.map biprod.fst ≫ e.hom ≫ b.inl + F.map biprod.snd ≫ e'.hom ≫ b.inr,
      b.fst ≫ e.inv ≫ F.map biprod.inl + b.snd ≫ e'.inv ≫ F.map biprod.inr, ?_, ?_⟩⟩⟩
  · simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, b.inl_fst_assoc,
      b.inl_snd_assoc, b.inr_fst_assoc, b.inr_snd_assoc, zero_comp, comp_zero, add_zero, zero_add,
      Iso.hom_inv_id_assoc]
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  · simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, ← F.map_comp_assoc,
      biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd, F.map_id, F.map_zero,
      zero_comp, comp_zero, add_zero, zero_add, Category.id_comp, Iso.inv_hom_id_assoc]
    exact IsBilimit.binary_total hb

variable (Q : ObjectProperty D)

/-- The inverse image of a class closed under tensor products and isomorphisms is closed under
tensor products. -/
theorem isMonoidal_inverseImage [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]
    [Q.IsMonoidal] [Q.IsClosedUnderIsomorphisms] : (Q.inverseImage F).IsMonoidal where
  prop_unit := Q.prop_of_iso (Functor.Monoidal.εIso F) Q.prop_unit
  prop_tensor X Y hX hY := Q.prop_of_iso (Functor.Monoidal.μIso F X Y) (Q.prop_tensor hX hY)

/-- The inverse image of a class closed under retracts is closed under retracts. -/
theorem isStableUnderRetracts_inverseImage [Q.IsStableUnderRetracts] :
    (Q.inverseImage F).IsStableUnderRetracts where
  of_retract r h := Q.prop_of_retract (r.map F) h

end CategoryTheory.ObjectProperty
