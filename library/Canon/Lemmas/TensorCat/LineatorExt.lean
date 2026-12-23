/-
Lineators determine the linear structures of a functor, and a bimodule functor is
determined by its underlying functor and its lineators.
-/
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.TensorCat.BimoduleFunctor

/-!
# Extensionality for linear structures and bimodule functors

Mathlib's structures `F.LeftLinear C` and `F.RightLinear D` on a functor carry a lineator
`δ` and its inverse `μ`. This file shows that the lineator alone determines the structure,
and draws two consequences.

* `TensorCat.leftLinear_ext`, `TensorCat.rightLinear_ext`: two linear structures on a
  functor with the same lineators are equal.
* `TensorCat.BimoduleFunctor.ext_of_δ`: two bimodule functors with the same underlying
  functor and the same lineators are equal.
* `TensorCat.app_eq_of_leftLinearId`: a natural transformation of the identity functor of a
  monoidal category that commutes with the identity lineators of the action of the category
  on itself is determined by its component at the unit object.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M N : Type u} [Category.{v} M] [Category.{v} N]

/-- Two left linear structures on a functor with the same lineators are equal: the inverse
of the lineator is determined by it. -/
theorem leftLinear_ext [MonoidalLeftAction C M] [MonoidalLeftAction C N] {F : M ⥤ N}
    (a b : F.LeftLinear C)
    (h : ∀ (c : C) (m : M), (letI := a; δₗ F c m) = (letI := b; δₗ F c m)) : a = b := by
  have hμ : ∀ (c : C) (m : M), (letI := a; μₗ F c m) = (letI := b; μₗ F c m) := by
    intro c m
    have h1 := a.μₗ_comp_δₗ c m
    have h2 := b.δₗ_comp_μₗ c m
    have h3 := h c m
    calc (letI := a; μₗ F c m)
        = (letI := a; μₗ F c m) ≫ ((letI := b; δₗ F c m) ≫ (letI := b; μₗ F c m)) := by
          rw [h2, Category.comp_id]
      _ = ((letI := a; μₗ F c m) ≫ (letI := a; δₗ F c m)) ≫ (letI := b; μₗ F c m) := by
          rw [Category.assoc, h3]
      _ = (letI := b; μₗ F c m) := by rw [h1, Category.id_comp]
  cases a with | @mk la oa ha1 ha2 =>
  cases b with | @mk lb ob hb1 hb2 =>
  cases la with | mk μa _ _ _ _ =>
  cases lb with | mk μb _ _ _ _ =>
  cases oa with | mk δa _ _ _ _ =>
  cases ob with | mk δb _ _ _ _ =>
  have e1 : μa = μb := funext fun c => funext fun m => hμ c m
  have e2 : δa = δb := funext fun c => funext fun m => h c m
  subst e1 e2
  rfl

/-- Two right linear structures on a functor with the same lineators are equal. -/
theorem rightLinear_ext [MonoidalRightAction C M] [MonoidalRightAction C N] {F : M ⥤ N}
    (a b : F.RightLinear C)
    (h : ∀ (m : M) (c : C), (letI := a; δᵣ F m c) = (letI := b; δᵣ F m c)) : a = b := by
  have hμ : ∀ (m : M) (c : C), (letI := a; μᵣ F m c) = (letI := b; μᵣ F m c) := by
    intro m c
    have h1 := a.μᵣ_comp_δᵣ m c
    have h2 := b.δᵣ_comp_μᵣ m c
    have h3 := h m c
    calc (letI := a; μᵣ F m c)
        = (letI := a; μᵣ F m c) ≫ ((letI := b; δᵣ F m c) ≫ (letI := b; μᵣ F m c)) := by
          rw [h2, Category.comp_id]
      _ = ((letI := a; μᵣ F m c) ≫ (letI := a; δᵣ F m c)) ≫ (letI := b; μᵣ F m c) := by
          rw [Category.assoc, h3]
      _ = (letI := b; μᵣ F m c) := by rw [h1, Category.id_comp]
  cases a with | @mk la oa ha1 ha2 =>
  cases b with | @mk lb ob hb1 hb2 =>
  cases la with | mk μa _ _ _ _ =>
  cases lb with | mk μb _ _ _ _ =>
  cases oa with | mk δa _ _ _ _ =>
  cases ob with | mk δb _ _ _ _ =>
  have e1 : μa = μb := funext fun m => funext fun c => hμ m c
  have e2 : δa = δb := funext fun m => funext fun c => h m c
  subst e1 e2
  rfl

/-- A natural transformation of the identity functor of a monoidal category that commutes
with the identity lineators of the action of the category on itself is determined by its
component at the unit object: its component at `c` is `c ◁ η 𝟙`, read through the right
unitor. -/
theorem app_eq_of_leftLinearId (η : 𝟭 C ⟶ 𝟭 C)
    (h : letI := leftLinearId (C := C) (M := C)
      ∀ c m : C, δₗ (𝟭 C) c m ≫ (c ⊴ₗ η.app m) = η.app (c ⊙ₗ m) ≫ δₗ (𝟭 C) c m) (c : C) :
    η.app c = (ρ_ c).inv ≫ (c ◁ η.app (𝟙_ C)) ≫ (ρ_ c).hom := by
  have h1 : c ◁ η.app (𝟙_ C) = η.app (c ⊗ 𝟙_ C) :=
    (Category.id_comp _).symm.trans ((h c (𝟙_ C)).trans (Category.comp_id _))
  have hn : (ρ_ c).hom ≫ η.app c = η.app (c ⊗ 𝟙_ C) ≫ (ρ_ c).hom := η.naturality (ρ_ c).hom
  rw [h1, ← hn, Iso.inv_hom_id_assoc]

end Linear

section Bimodule

variable {k : Type w} [Field k]
variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u}
  [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]

/-- Two bimodule functors with the same underlying functor and the same lineators are
equal. -/
theorem BimoduleFunctor.ext_of_δ (F G : BimoduleFunctor k C D M N)
    (h : F.toFunctor = G.toFunctor)
    (hl : ∀ (c : C) (m : M), HEq (δₗ F.toFunctor c m) (δₗ G.toFunctor c m))
    (hr : ∀ (m : M) (d : D), HEq (δᵣ F.toFunctor m d) (δᵣ G.toFunctor m d)) :
    F = G := by
  cases F with | @mk T l r e mid =>
  cases G with | @mk T' l' r' e' mid' =>
  dsimp only at h
  subst h
  have e1 : l = l' := leftLinear_ext l l' fun c m => eq_of_heq (hl c m)
  have e2 : r = r' := rightLinear_ext r r' fun m d => eq_of_heq (hr m d)
  subst e1 e2
  rfl

end Bimodule

end TensorCat
