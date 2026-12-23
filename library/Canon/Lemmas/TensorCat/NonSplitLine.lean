import Canon.TensorCat.Simples
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Simple objects that are not split: the complex lines over the real numbers

In a linear monoidal category over a field `k` whose simple objects have endomorphisms other
than the scalars, a morphism into a product is no longer in a unique way a sum of composites
through the simple objects: the composition map from
`⨁_l Hom(W, Z ⊗ X_l) ⊗ Hom(X_l, Y)` to `Hom(W, Z ⊗ Y)` is not injective. This file proves
this for any linear map with the values of the composition map, and gives the example of the
lines over the complex numbers as a category over the real numbers.

## Main definitions and statements

* `TensorCat.not_injective_of_comp_whiskerLeft_notMem_span`: the composition map is not
  injective when an endomorphism of `X_l` moves a morphism `W ⟶ Z ⊗ X_l` out of its line.
* `TensorCat.NonSplitLine`: the category with one object whose endomorphisms are the complex
  numbers, a monoidal category over the real numbers.
* `TensorCat.NonSplitLine.surjective_of_apply_lof_tmul`: its composition map is onto.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory TensorProduct DirectSum

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [DecidableEq (SimpleClass C)]

/-- If the pure tensors `a' ⊗ b` and `a ⊗ b'` of vector spaces over a field are equal and `a'`
is not a multiple of `a`, then `b = 0`. -/
theorem eq_zero_of_tmul_eq_tmul_of_notMem_span {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {a a' : V} {b b' : W} (ha : a' ∉ Submodule.span k {a})
    (h : a' ⊗ₜ[k] b = a ⊗ₜ[k] b') : b = 0 := by
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have hfa : f a = 0 := by
    have : f a ∈ (Submodule.span k {a}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self a)
    rwa [hf', Submodule.mem_bot] at this
  have h2 := congrArg ((TensorProduct.lid k W).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.lid_tmul, hfa, zero_smul] at h2
  exact (smul_eq_zero.1 h2).resolve_left hf

/-- A linear map on `⨁_l Hom(W, Z ⊗ X_l) ⊗ Hom(X_l, Y)` that sends `a ⊗ b` to `a ≫ (Z ◁ b)` is
not injective when the simple objects are not split: if an endomorphism `t` of `X_l` moves a
morphism `a : W ⟶ Z ⊗ X_l` out of its line and `b : X_l ⟶ Y` is not zero, then
`(a ≫ (Z ◁ t)) ⊗ b` and `a ⊗ (t ≫ b)` are different vectors with the same composite. -/
theorem not_injective_of_comp_whiskerLeft_notMem_span (W Z Y : C)
    (R : (⨁ l : SimpleClass C, (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) →ₗ[k] (W ⟶ Z ⊗ Y))
    (hR : ∀ l a b, R (DirectSum.lof k (SimpleClass C)
      (fun l => (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) l (a ⊗ₜ[k] b)) = a ≫ Z ◁ b)
    (l : SimpleClass C) (a : W ⟶ Z ⊗ l.out) (t : l.out ⟶ l.out) (b : l.out ⟶ Y)
    (ha : a ≫ Z ◁ t ∉ Submodule.span k {a}) (hb : b ≠ 0) : ¬ Function.Injective R := by
  intro hinj
  have h : R (DirectSum.lof k (SimpleClass C) (fun l => (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) l
        ((a ≫ Z ◁ t) ⊗ₜ[k] b)) =
      R (DirectSum.lof k (SimpleClass C) (fun l => (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) l
        (a ⊗ₜ[k] (t ≫ b))) := by
    rw [hR, hR, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact hb (eq_zero_of_tmul_eq_tmul_of_notMem_span ha
    (DirectSum.of_injective (β := fun l => (W ⟶ Z ⊗ l.out) ⊗[k] (l.out ⟶ Y)) l (hinj h)))

end General

/-- The lines over the complex numbers, up to isomorphism, as a category over the real numbers:
one object, whose endomorphisms are the complex numbers. -/
structure NonSplitLine : Type where

namespace NonSplitLine

/-- The morphisms of `NonSplitLine` are the complex numbers, composed by multiplication. -/
instance : Category NonSplitLine where
  Hom _ _ := ℂ
  id _ := (1 : ℂ)
  comp := fun (f g : ℂ) => f * g
  id_comp := fun (f : ℂ) => one_mul f
  comp_id := fun (f : ℂ) => mul_one f
  assoc := fun (f g h : ℂ) => mul_assoc f g h

/-- The morphisms of `NonSplitLine` are added as complex numbers. -/
instance : Preadditive NonSplitLine where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℂ)
  add_comp := fun _ _ _ (f f' g : ℂ) => add_mul f f' g
  comp_add := fun _ _ _ (f g g' : ℂ) => mul_add f g g'

/-- The real numbers act on the morphisms of `NonSplitLine` by multiplication of complex numbers. -/
instance : Linear ℝ NonSplitLine where
  homModule _ _ := inferInstanceAs (Module ℝ ℂ)
  smul_comp := fun _ _ _ (r : ℝ) (f g : ℂ) => smul_mul_assoc r f g
  comp_smul := fun _ _ _ (f : ℂ) (r : ℝ) (g : ℂ) => mul_smul_comm r f g

/-- The tensor product of `NonSplitLine`: on morphisms it is the product of complex numbers, and the
associator and the unitors are identities. -/
instance : MonoidalCategory NonSplitLine where
  tensorObj _ _ := ⟨⟩
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom := fun (f g : ℂ) => f * g
  tensorUnit := ⟨⟩
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := one_mul (1 : ℂ)
  tensorHom_comp_tensorHom := fun (f₁ f₂ g₁ g₂ : ℂ) => mul_mul_mul_comm f₁ f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality := fun (f₁ f₂ f₃ : ℂ) =>
    (mul_one (f₁ * f₂ * f₃)).trans ((mul_assoc f₁ f₂ f₃).trans (one_mul _).symm)
  leftUnitor_naturality := fun (f : ℂ) => (mul_one f).trans (one_mul f).symm
  rightUnitor_naturality := fun (f : ℂ) => (mul_one f).trans (one_mul f).symm
  pentagon _ _ _ _ := one_mul ((1 : ℂ) * 1)
  triangle _ _ := mul_one (1 : ℂ)

/-- The tensor product of `NonSplitLine` is additive in each variable. -/
instance : MonoidalPreadditive NonSplitLine where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

/-- The tensor product of `NonSplitLine` is linear over the real numbers in each variable. -/
instance : MonoidalLinear ℝ NonSplitLine where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

/-- Every object of `NonSplitLine` is simple: a morphism to it is an isomorphism exactly when it is
a nonzero complex number. -/
instance (X : NonSplitLine) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro h hf
      have h1 : ∀ g z : ℂ, z = 0 → g * z = 1 → False := fun g z hz hgz =>
        zero_ne_one ((mul_zero g).symm.trans ((congrArg (g * ·) hz).symm.trans hgz))
      exact h1 (inv f) f hf (IsIso.inv_hom_id f)
    · intro hf
      have h2 : ∀ z : ℂ, z ≠ 0 → z * z⁻¹ = 1 ∧ z⁻¹ * z = 1 := fun z hz =>
        ⟨mul_inv_cancel₀ hz, inv_mul_cancel₀ hz⟩
      exact ⟨⟨(Inv.inv (α := ℂ) f : ℂ), h2 f hf⟩⟩

/-- All simple objects of `NonSplitLine` are isomorphic: there is at most one class of simple
objects. -/
instance : Subsingleton (SimpleClass NonSplitLine) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound ⟨Iso.refl _⟩⟩

/-- The imaginary unit, as an endomorphism of the object, moves the identity out of its real
line. -/
theorem one_comp_whiskerLeft_I_notMem_span (W Z X : NonSplitLine) :
    (show W ⟶ Z ⊗ X from (1 : ℂ)) ≫ Z ◁ (show X ⟶ X from Complex.I) ∉
      Submodule.span ℝ {(show W ⟶ Z ⊗ X from (1 : ℂ))} := by
  intro h
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
  have h2 : (r • (1 : ℂ) : ℂ) = 1 * Complex.I := hr
  have h3 := congrArg Complex.im h2
  simp at h3

/-- A linear map on `⨁_l Hom(W, Z ⊗ X_l) ⊗ Hom(X_l, Y)` that sends `a ⊗ b` to `a ≫ (Z ◁ b)` is
onto: the complex number `c` is the composite of `c` and `1`. -/
theorem surjective_of_apply_lof_tmul [DecidableEq (SimpleClass NonSplitLine)]
    (W Z Y : NonSplitLine)
    (R : (⨁ l : SimpleClass NonSplitLine, (W ⟶ Z ⊗ l.out) ⊗[ℝ] (l.out ⟶ Y)) →ₗ[ℝ]
      (W ⟶ Z ⊗ Y))
    (hR : ∀ l a b, R (DirectSum.lof ℝ (SimpleClass NonSplitLine)
      (fun l => (W ⟶ Z ⊗ l.out) ⊗[ℝ] (l.out ⟶ Y)) l (a ⊗ₜ[ℝ] b)) = a ≫ Z ◁ b) :
    Function.Surjective R := fun c =>
  ⟨DirectSum.lof ℝ (SimpleClass NonSplitLine) (fun l => (W ⟶ Z ⊗ l.out) ⊗[ℝ] (l.out ⟶ Y))
    (SimpleClass.mk ⟨⟩) ((show W ⟶ Z ⊗ (SimpleClass.mk ⟨⟩ : SimpleClass NonSplitLine).out from c)
      ⊗ₜ[ℝ] (show (SimpleClass.mk ⟨⟩ : SimpleClass NonSplitLine).out ⟶ Y from (1 : ℂ))),
    (hR _ _ _).trans (mul_one (show ℂ from c))⟩

end NonSplitLine

end TensorCat
