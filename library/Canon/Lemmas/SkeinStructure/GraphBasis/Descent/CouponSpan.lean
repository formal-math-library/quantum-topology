/-
The images under a change of the field span the skein category with coupons.
-/
import Canon.Lemmas.Homfly.SUNSkein.EndUnit
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.CouponExtension

/-!
# The morphisms over the larger field

## Main results

* `SkeinStructure.GraphBasis.span_range_couponExtension`: over the larger field every morphism is
  a combination of images.
-/

open CategoryTheory MonoidalCategory Homfly Functor.LaxMonoidal Functor.OplaxMonoidal
open TangleB (FT)
open TensorCat (WithCoupons)
open Homfly.CouponSkeinCategory (inclusion couponClass)

universe w w'

noncomputable section

namespace SkeinStructure.GraphBasis

variable {K₁ : Type w} [Field K₁] {K₂ : Type w'} [Field K₂] (φ : K₁ →+* K₂) {N : ℕ}
  (x s : K₁ˣ)

/-- The span of the images of the morphisms between two objects. -/
abbrev imageSpan (X Y : CouponSkeinCategory K₁ N x s) :
    Submodule K₂ ((couponExtension φ x s).obj X ⟶ (couponExtension φ x s).obj Y) :=
  Submodule.span K₂ (Set.range fun f : X ⟶ Y => (couponExtension φ x s).map f)

/-- The spans are closed under composition. -/
theorem comp_mem_imageSpan {X Y Z : CouponSkeinCategory K₁ N x s}
    {f : (couponExtension φ x s).obj X ⟶ (couponExtension φ x s).obj Y}
    (hf : f ∈ imageSpan φ x s X Y)
    {g : (couponExtension φ x s).obj Y ⟶ (couponExtension φ x s).obj Z}
    (hg : g ∈ imageSpan φ x s Y Z) : f ≫ g ∈ imageSpan φ x s X Z := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨b, rfl⟩ := hg
      exact Submodule.subset_span ⟨a ≫ b, Functor.map_comp _ _ _⟩
    | zero => rw [Limits.comp_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [Preadditive.comp_add]; exact add_mem h h'
    | smul r _ _ h => rw [Linear.comp_smul]; exact Submodule.smul_mem _ r h
  | zero => rw [Limits.zero_comp]; exact zero_mem _
  | add _ _ _ _ h h' => rw [Preadditive.add_comp]; exact add_mem h h'
  | smul r _ _ h => rw [Linear.smul_comp]; exact Submodule.smul_mem _ r h

/-- The spans are closed under juxtaposition. -/
theorem tensor_mem_imageSpan {X Y X' Y' : CouponSkeinCategory K₁ N x s}
    {f : (couponExtension φ x s).obj X ⟶ (couponExtension φ x s).obj Y}
    (hf : f ∈ imageSpan φ x s X Y)
    {g : (couponExtension φ x s).obj X' ⟶ (couponExtension φ x s).obj Y'}
    (hg : g ∈ imageSpan φ x s X' Y') :
    δ (couponExtension φ x s) X X' ≫ (f ⊗ₘ g) ≫ μ (couponExtension φ x s) Y Y' ∈
      imageSpan φ x s (X ⊗ X') (Y ⊗ Y') := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨b, rfl⟩ := hg
      exact Submodule.subset_span ⟨a ⊗ₘ b, Functor.Monoidal.map_tensor _ _ _⟩
    | zero =>
      rw [MonoidalPreadditive.tensor_zero, Limits.zero_comp, Limits.comp_zero]
      exact zero_mem _
    | add _ _ _ _ h h' =>
      rw [MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.comp_add]
      exact add_mem h h'
    | smul r _ _ h =>
      rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
        ← MonoidalCategory.tensorHom_def, Linear.smul_comp, Linear.comp_smul]
      exact Submodule.smul_mem _ r h
  | zero =>
    rw [MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero]
    exact zero_mem _
  | add _ _ _ _ h h' =>
    rw [MonoidalPreadditive.add_tensor, Preadditive.add_comp, Preadditive.comp_add]
    exact add_mem h h'
  | smul r _ _ h =>
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      ← MonoidalCategory.tensorHom_def, Linear.smul_comp, Linear.comp_smul]
    exact Submodule.smul_mem _ r h

/-- The class of a tangle with coupons is in the span of the images. -/
theorem couponClass_mem_imageSpan {X Y : CouponTangle K₂ N} (f : X ⟶ Y) :
    ((couponClass (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s)).map f :
        (couponExtension (N := N) φ x s).obj ((inclusion x s).obj (WithCoupons.ends X)) ⟶
          (couponExtension (N := N) φ x s).obj ((inclusion x s).obj (WithCoupons.ends Y))) ∈
      imageSpan φ x s _ _ := by
  induction f using WithCoupons.hom_induction with
  | of t => exact Submodule.subset_span ⟨_, couponExtension_map_inclusion φ x s t⟩
  | coupon c =>
    cases c with
    | true => exact Submodule.subset_span ⟨_, couponExtension_map_couponIn φ x s⟩
    | false => exact Submodule.subset_span ⟨_, couponExtension_map_couponOut φ x s⟩
  | comp f g hf hg =>
    exact Eq.mpr (congrArg (· ∈ imageSpan φ x s _ _) ((couponClass _ _).map_comp f g))
      (comp_mem_imageSpan φ x s hf hg)
  | tensor f g hf hg =>
    have h := tensor_mem_imageSpan φ x s hf hg
    change (𝟙 _ ≫ _ ≫ 𝟙 _) ∈ _ at h
    exact Eq.mpr (congrArg (· ∈ imageSpan φ x s _ _)
      (CouponSkeinCategory.couponClass_tensorHom _ _ f g))
      (Eq.mp (congrArg (· ∈ imageSpan φ x s _ _)
        ((Category.id_comp _).trans (Category.comp_id _))) h)

/-- **Over the larger field every morphism between images is a combination of images.** -/
theorem span_range_couponExtension (X Y : CouponSkeinCategory K₁ N x s) :
    imageSpan φ x s X Y = ⊤ := by
  refine eq_top_iff.2 fun f hf => ?_
  clear hf
  obtain ⟨g, rfl⟩ := (couponSkeinIdeal K₂ N (Units.map (φ : K₁ →* K₂) x)
    (Units.map (φ : K₁ →* K₂) s)).quotientFunctor_map_surjective
      (withCouponObj ⟨WithCoupons.ends X.as.obj⟩ : FreeLinear K₂ (CouponTangle K₂ N))
      (withCouponObj ⟨WithCoupons.ends Y.as.obj⟩) f
  induction g using FreeLinear.hom_induction with
  | zero => rw [Functor.map_zero]; exact zero_mem _
  | add f g hf hg => rw [Functor.map_add]; exact add_mem hf hg
  | smul r f hf => rw [Functor.map_smul]; exact Submodule.smul_mem _ r hf
  | hsingle g => exact couponClass_mem_imageSpan φ x s g

end SkeinStructure.GraphBasis

end
