import Canon.Other.Proofs.Lemmas.Category.Grading.AdjointSubcategory
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The part of an object lying in a tensor subcategory

In a semisimple category every object `X` has a direct summand `S.part X` lying in a tensor
subcategory `S` through which every morphism between `X` and an object of `S` factors. Taking this
part is a functor adjoint to the inclusion on both sides, and as `S` is closed under duals the
factorisation also holds after tensoring with an object of `S`.
-/

open CategoryTheory MonoidalCategory

namespace Canon.TensorSubcategory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [IsSemisimpleCategory C] (S : TensorSubcategory C)

/-- Every object has a direct summand in the subcategory through which the morphisms between it and
objects of the subcategory factor. -/
theorem exists_part (X : C) : ∃ (Y : C) (r : Retract Y X), S.prop Y ∧
    (∀ (W : C), S.prop W → ∀ f : W ⟶ X, f ≫ r.r ≫ r.i = f) ∧
      ∀ (W : C), S.prop W → ∀ g : X ⟶ W, r.r ≫ r.i ≫ g = g := by
  classical
  obtain ⟨n, f, p, s, hf, hsp, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject X).exists_total
  let I := Finset.univ.filter fun i => S.prop (f i)
  let e : X ⟶ X := ∑ i ∈ I, p i ≫ s i
  have hto : ∀ (W : C), S.prop W → ∀ g : W ⟶ X, g ≫ e = g := fun W hW g => by
    conv_rhs => rw [← Category.comp_id g, ← htot, Preadditive.comp_sum]
    rw [Preadditive.comp_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    by_cases h0 : g ≫ p i = 0
    · rw [reassoc_of% h0, Limits.zero_comp]
    · have := hf i
      have := epi_of_nonzero_to_simple h0
      exact absurd (show i ∈ I from
        Finset.mem_filter.2 ⟨Finset.mem_univ i, S.prop.prop_of_epi (g ≫ p i) hW⟩) hi
  have hfrom : ∀ (W : C), S.prop W → ∀ g : X ⟶ W, e ≫ g = g := fun W hW g => by
    conv_rhs => rw [← Category.id_comp g, ← htot, Preadditive.sum_comp]
    rw [Preadditive.sum_comp]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    by_cases h0 : s i ≫ g = 0
    · rw [Category.assoc, h0, Limits.comp_zero]
    · have := hf i
      have := mono_of_nonzero_from_simple h0
      exact absurd (show i ∈ I from
        Finset.mem_filter.2 ⟨Finset.mem_univ i, S.prop.prop_of_mono (s i ≫ g) hW⟩) hi
  have he : e ≫ e = e := by
    conv_lhs => arg 1; unfold e
    rw [Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i hi => by
      rw [Category.assoc, hto _ (Finset.mem_filter.1 hi).2]
  obtain ⟨Y, ι, π, hιπ, hπι⟩ := IsIdempotentComplete.idempotents_split X e he
  refine ⟨Y, ⟨ι, π, hιπ⟩, S.prop_of_forall_simple fun Z _ ⟨r⟩ => ?_, fun W hW g => ?_,
    fun W hW g => ?_⟩
  · have hι : ι ≫ e = ι := by rw [← hπι, reassoc_of% hιπ]
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ I, r.i ≫ ι ≫ p i ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      refine id_nonzero Z ?_
      rw [← r.retract, ← Category.id_comp r.r, ← hιπ, ← hι]
      simp only [e, Preadditive.comp_sum, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun i hi => by
        rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% (hall i hi),
          Limits.zero_comp]
    have := hf i
    have := isIso_of_hom_simple hne
    exact S.prop.prop_of_iso (asIso (r.i ≫ ι ≫ p i)).symm (Finset.mem_filter.1 hi).2
  · change g ≫ π ≫ ι = g
    rw [hπι, hto W hW g]
  · change π ≫ ι ≫ g = g
    rw [reassoc_of% hπι, hfrom W hW g]

/-- The part of an object lying in the subcategory. -/
noncomputable def part (X : C) : C :=
  (S.exists_part X).choose

/-- The part lying in the subcategory as a direct summand. -/
noncomputable def partRetract (X : C) : Retract (S.part X) X :=
  (S.exists_part X).choose_spec.choose

/-- The inclusion of the part lying in the subcategory. -/
noncomputable def partι (X : C) : S.part X ⟶ X :=
  (S.partRetract X).i

/-- The projection to the part lying in the subcategory. -/
noncomputable def partπ (X : C) : X ⟶ S.part X :=
  (S.partRetract X).r

@[reassoc (attr := simp)]
theorem partι_π (X : C) : S.partι X ≫ S.partπ X = 𝟙 _ :=
  (S.partRetract X).retract

theorem part_prop (X : C) : S.prop (S.part X) :=
  (S.exists_part X).choose_spec.choose_spec.1

/-- A morphism from an object of the subcategory lands in the part lying in it. -/
@[reassoc]
theorem comp_part {W X : C} (hW : S.prop W) (f : W ⟶ X) : f ≫ S.partπ X ≫ S.partι X = f :=
  (S.exists_part X).choose_spec.choose_spec.2.1 W hW f

/-- A morphism to an object of the subcategory factors through the part lying in it. -/
@[reassoc]
theorem part_comp {X W : C} (hW : S.prop W) (g : X ⟶ W) : S.partπ X ≫ S.partι X ≫ g = g :=
  (S.exists_part X).choose_spec.choose_spec.2.2 W hW g

/-- The part lying in the subcategory, as a functor to it. -/
@[simps]
noncomputable def partFunctor : C ⥤ S.prop.FullSubcategory where
  obj X := ⟨S.part X, S.part_prop X⟩
  map {X Y} f := ObjectProperty.homMk (S.partι X ≫ f ≫ S.partπ Y)
  map_id X := ObjectProperty.hom_ext _ (by simp)
  map_comp {X Y Z} f g := ObjectProperty.hom_ext _ (by
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, Category.assoc]
    rw [← Category.assoc (S.partι X) f (S.partπ Y ≫ _),
      ← Category.assoc (S.partι X ≫ f) (S.partπ Y) (S.partι Y ≫ _), ← Category.assoc (S.partι X) f]
    simp only [Category.assoc]
    rw [S.part_comp (S.part_prop Z) (g ≫ S.partπ Z)])

instance : S.partFunctor.Additive where
  map_add {X Y f g} := ObjectProperty.hom_ext _ (by
    change S.partι X ≫ (f + g) ≫ S.partπ Y =
      S.partι X ≫ f ≫ S.partπ Y + S.partι X ≫ g ≫ S.partπ Y
    simp)

/-- A morphism to an object of the subcategory out of a product with one of the subcategory on the
left factors through the part of the other factor lying in it. -/
theorem whiskerLeft_part_comp {Z X W : C} (hZ : S.prop Z) (hW : S.prop W) (g : Z ⊗ X ⟶ W) :
    Z ◁ (S.partπ X ≫ S.partι X) ≫ g = g := by
  refine (tensorLeftHomEquiv X (ᘁZ) Z W).injective ?_
  have h : ∀ (f : X ⟶ X), tensorLeftHomEquiv X (ᘁZ) Z W (Z ◁ f ≫ g) =
      f ≫ tensorLeftHomEquiv X (ᘁZ) Z W g := fun f => by
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, MonoidalCategory.whiskerLeft_comp]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc]
  rw [h, Category.assoc, S.part_comp (S.prop_tensor _ _ (S.prop_leftDual _ hZ) hW)]

/-- A morphism to an object of the subcategory out of a product with one of the subcategory on the
right factors through the part of the other factor lying in it. -/
theorem whiskerRight_part_comp {Z X W : C} (hZ : S.prop Z) (hW : S.prop W) (g : X ⊗ Z ⟶ W) :
    (S.partπ X ≫ S.partι X) ▷ Z ≫ g = g := by
  refine (tensorRightHomEquiv X Z Zᘁ W).injective ?_
  have h : ∀ (f : X ⟶ X), tensorRightHomEquiv X Z Zᘁ W (f ▷ Z ≫ g) =
      f ≫ tensorRightHomEquiv X Z Zᘁ W g := fun f => by
    simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc]
  rw [h, Category.assoc, S.part_comp (S.prop_tensor _ _ hW (S.prop_rightDual _ hZ))]

end Canon.TensorSubcategory
