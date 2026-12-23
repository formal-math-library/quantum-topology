/-
A replete full subcategory that is a modular category is closed under direct sums and retracts.
-/
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Modular subcategories are the replete ones

A modular category has direct sums and splits idempotents. So a class of objects that is closed
under isomorphisms, tensor products and duals and contains the unit object is closed under direct
sums and retracts as soon as its full subcategory is modular.

* `TensorCat.isModularSubcategory_iff_isClosedUnderIsomorphisms`: the closure under direct sums and
  retracts in the definition of a modular subcategory may be replaced by repleteness.
* `TensorCat.isModularSubcategory_iff_forall_mono`: in a fusion category it may be replaced by the
  closure under direct sums and subobjects.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section Closure

variable {C : Type u} [Category.{v} C] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]

/-- A replete full subcategory that splits idempotents is closed under retracts. -/
theorem isStableUnderRetracts_of_isIdempotentComplete [IsIdempotentComplete P.FullSubcategory] :
    P.IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    let y : P.FullSubcategory := ⟨Y, hY⟩
    obtain ⟨z, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split y
      (ObjectProperty.homMk (r.r ≫ r.i)) (by ext; simp)
    have h₁' : i.hom ≫ e.hom = 𝟙 _ := congrArg (·.hom) h₁
    have h₂' : e.hom ≫ i.hom = r.r ≫ r.i := congrArg (·.hom) h₂
    refine P.prop_of_iso (X := z.obj) ⟨i.hom ≫ r.r, r.i ≫ e.hom, ?_, ?_⟩ z.property
    · rw [Category.assoc, ← Category.assoc r.r, ← h₂', Category.assoc, h₁', Category.comp_id, h₁']
    · rw [Category.assoc, ← Category.assoc e.hom, h₂', Category.assoc, r.retract, Category.comp_id,
        r.retract]

/-- A replete full subcategory with direct sums of two objects is closed under these. -/
theorem prop_pt_of_hasBinaryBiproducts [Preadditive C] [HasBinaryBiproducts P.FullSubcategory]
    {X Y : C} (b : BinaryBicone X Y) (hb : b.IsBilimit) (hX : P X) (hY : P Y) : P b.pt := by
  let x : P.FullSubcategory := ⟨X, hX⟩
  let y : P.FullSubcategory := ⟨Y, hY⟩
  let c := BinaryBiproduct.bicone x y
  have h₁ : c.inl.hom ≫ c.fst.hom = 𝟙 X := congrArg (·.hom) c.inl_fst
  have h₂ : c.inr.hom ≫ c.snd.hom = 𝟙 Y := congrArg (·.hom) c.inr_snd
  have h₃ : c.inl.hom ≫ c.snd.hom = 0 := congrArg (·.hom) c.inl_snd
  have h₄ : c.inr.hom ≫ c.fst.hom = 0 := congrArg (·.hom) c.inr_fst
  have h₅ : c.fst.hom ≫ c.inl.hom + c.snd.hom ≫ c.inr.hom = 𝟙 c.pt.obj :=
    congrArg (·.hom) (IsBilimit.binary_total (BinaryBiproduct.isBilimit x y))
  refine P.prop_of_iso (X := c.pt.obj) ⟨c.fst.hom ≫ b.inl + c.snd.hom ≫ b.inr,
    b.fst ≫ c.inl.hom + b.snd ≫ c.inr.hom, ?_, ?_⟩ c.pt.property
  · simp [h₅]
  · simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, reassoc_of% h₁,
      reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, zero_comp, comp_zero, add_zero, zero_add]
    exact (congrArg₂ (fun f g => b.fst ≫ f + b.snd ≫ g) (Category.id_comp _)
      (Category.id_comp _)).trans (IsBilimit.binary_total hb)

end Closure

section Modular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A class of objects is a modular subcategory exactly when it is closed under isomorphisms, tensor
products and duals, contains the unit object and has a full subcategory that is a modular category:
the closure under direct sums and retracts follows. -/
theorem isModularSubcategory_iff_isClosedUnderIsomorphisms (θ : 𝟭 C ≅ 𝟭 C) (P : ObjectProperty C) :
    IsModularSubcategory k θ P ↔
      ∃ (_ : P.IsClosedUnderIsomorphisms) (_ : P.IsMonoidal) (h : ∀ X : C, P X → P Xᘁ),
        @IsModular k _ P.FullSubcategory _ _ _ _ _ (P.rightRigidFullSubcategory h)
          (restrictTwist P θ) := by
  constructor
  · rintro ⟨hmon, hret, -, h, hm⟩
    exact ⟨inferInstance, hmon, h, hm⟩
  · rintro ⟨hiso, hmon, h, hm⟩
    let _ := P.rightRigidFullSubcategory h
    have hF : IsFusion k P.FullSubcategory := hm.1.1
    have : HasBinaryBiproducts P.FullSubcategory := by
      have := IsLocallyFinite.hasFiniteBiproducts k P.FullSubcategory
      exact hasBinaryBiproducts_of_finite_biproducts _
    have : IsIdempotentComplete P.FullSubcategory := by
      obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := P.FullSubcategory)
      exact Idempotents.isIdempotentComplete_of_abelian _
    exact ⟨hmon, isStableUnderRetracts_of_isIdempotentComplete P,
      fun b hb hX hY => prop_pt_of_hasBinaryBiproducts P b hb hX hY, h, hm⟩

/-- The modular subcategories of a fusion category are the classes of objects that are closed under
tensor products, subobjects, direct sums and duals, contain the unit object and have a full
subcategory that is a modular category: a subobject is a retract. -/
theorem isModularSubcategory_iff_forall_mono [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) (P : ObjectProperty C) :
    IsModularSubcategory k θ P ↔
      ∃ (_ : P.IsMonoidal) (_ : ∀ {X Y : C} (i : X ⟶ Y) [Mono i], P Y → P X)
        (_ : ∀ (X Y : C) [HasBinaryBiproduct X Y], P X → P Y → P (X ⊞ Y))
        (h : ∀ X : C, P X → P Xᘁ),
        @IsModular k _ P.FullSubcategory _ _ _ _ _ (P.rightRigidFullSubcategory h)
          (restrictTwist P θ) := by
  constructor
  · rintro ⟨hmon, hret, hsum, h, hm⟩
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    refine ⟨hmon, fun {X Y} i _ hY => ?_, fun X Y _ hX hY =>
      hsum (BinaryBiproduct.bicone X Y) (BinaryBiproduct.isBilimit X Y) hX hY, h, hm⟩
    obtain ⟨⟨r, hr⟩⟩ := (IsSemisimple.isSplitMono_of_mono i).exists_splitMono
    exact P.prop_of_retract ⟨i, r, hr⟩ hY
  · rintro ⟨hmon, hsub, -, h, hm⟩
    exact (isModularSubcategory_iff_isClosedUnderIsomorphisms k θ P).2
      ⟨⟨fun e hX => hsub e.inv hX⟩, hmon, h, hm⟩

end Modular

end TensorCat
