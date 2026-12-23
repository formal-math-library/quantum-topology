import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Sheaves of modules

A presheaf of modules is a sheaf, if its presheaf of sets is a sheaf. No universe has to be large.

## Main results

* `WebsterWilliamson.isSheaf_of_isSheaf_forget`
-/

universe w v u u'

open CategoryTheory

/-- A presheaf of modules is a sheaf, if its presheaf of sets is a sheaf. -/
theorem WebsterWilliamson.isSheaf_of_isSheaf_forget {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {R : Type u'} [Ring R] {P : Cᵒᵖ ⥤ ModuleCat.{w} R}
    (h : Presieve.IsSheaf J (P ⋙ forget (ModuleCat R))) : Presheaf.IsSheaf J P := by
  intro E X S hS x hx
  let x' {Y : C} (f : Y ⟶ X) (hf : S f) : E ⟶ P.obj (.op Y) := x f hf
  have key (e : E) : ∃ s : P.obj (.op X), ∀ ⦃Y : C⦄ (f : Y ⟶ X) (hf : S f),
      P.map f.op s = x' f hf e :=
    (h S hS (fun Y f hf ↦ x' f hf e) fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦
      ConcreteCategory.congr_hom (hx g₁ g₂ h₁ h₂ w) e).exists
  choose s hs' using key
  have hs {a b : P.obj (.op X)} (hab : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → P.map f.op a = P.map f.op b) :
      a = b := (h S hS).isSeparatedFor.ext hab
  refine ⟨ModuleCat.ofHom ⟨⟨s, fun a b ↦ hs fun Y f hf ↦ ?_⟩, fun r a ↦ hs fun Y f hf ↦ ?_⟩,
    fun Y f hf ↦ ModuleCat.hom_ext (LinearMap.ext fun e ↦ hs' e f hf),
    fun y hy ↦ ModuleCat.hom_ext (LinearMap.ext fun e ↦ hs fun Y f hf ↦ ?_)⟩
  · simp [hs' _ f hf]
  · simp [hs' _ f hf]
  · exact (ConcreteCategory.congr_hom (hy f hf) e).trans (hs' e f hf).symm
