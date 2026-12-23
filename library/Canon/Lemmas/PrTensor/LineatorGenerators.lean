/-
Natural transformations of module functors out of Deligne–Kelly products: compatibility with
the lineators is detected on the objects `(a₁ ⊠ a₂) ⊙ (m ⊠ n)`.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.Tensor
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Compatibility with lineators, detected on generators

Let a monoidal category `C`, presented as a Deligne–Kelly product of `A₁` and `A₂`, act on
`P` and on `P'`, cocontinuously and linearly in each variable, let `P` be presented as a
Deligne–Kelly product of `M` and `N`, and let `H`, `H' : P ⥤ P'` be cocontinuous linear
functors with lineators for the two actions. A natural transformation `φ : H ⟶ H'` commutes
with the lineators at all objects as soon as it does at the objects `a₁ ⊠ a₂` of `C` and
`m ⊠ n` of `P`.

* `PrTensorLemmas.δₗ_comp_actionHomRight_eq_of_generators`: for left actions.
* `PrTensorLemmas.δᵣ_comp_actionHomLeft_eq_of_generators`: for right actions.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe u

variable {k : Type u} [Field k]
variable {A₁ : Type (u + 1)} [Category.{u} A₁] [Preadditive A₁] [Linear k A₁]
variable {A₂ : Type (u + 1)} [Category.{u} A₂] [Preadditive A₂] [Linear k A₂]
variable {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
  [IsLocallyPresentable.{u} P']

section Left

variable [MonoidalLeftAction C P] [MonoidalLeftAction C P']

/-- A natural transformation between cocontinuous linear functors with lineators for left
actions of `C` commutes with the lineators as soon as it does at the objects `a₁ ⊠ a₂` of `C`
and `m ⊠ n` of the source. -/
theorem δₗ_comp_actionHomRight_eq_of_generators {T : A₁ ⥤ A₂ ⥤ C}
    (hT : IsDeligneKellyProduct k T) {E : M ⥤ N ⥤ P} (hE : IsDeligneKellyProduct k E)
    (hP : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C P))
    (hP' : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C P'))
    {H H' : P ⥤ P'} [H.LeftLinear C] [H'.LeftLinear C] (hH : IsCocontinuousLinear k H)
    (hH' : IsCocontinuousLinear k H') (φ : H ⟶ H')
    (h : ∀ (a₁ : A₁) (a₂ : A₂) (m : M) (n : N),
      δₗ H ((T.obj a₁).obj a₂) ((E.obj m).obj n) ≫
          ((T.obj a₁).obj a₂ ⊴ₗ φ.app ((E.obj m).obj n)) =
        φ.app ((T.obj a₁).obj a₂ ⊙ₗ (E.obj m).obj n) ≫
          δₗ H' ((T.obj a₁).obj a₂) ((E.obj m).obj n))
    (c : C) (p : P) :
    δₗ H c p ≫ (c ⊴ₗ φ.app p) = φ.app (c ⊙ₗ p) ≫ δₗ H' c p := by
  -- first all `p`, for `c = a₁ ⊠ a₂`
  have h₁ : ∀ (a₁ : A₁) (a₂ : A₂) (p : P),
      δₗ H ((T.obj a₁).obj a₂) p ≫ ((T.obj a₁).obj a₂ ⊴ₗ φ.app p) =
        φ.app ((T.obj a₁).obj a₂ ⊙ₗ p) ≫ δₗ H' ((T.obj a₁).obj a₂) p := by
    intro a₁ a₂ p
    let c := (T.obj a₁).obj a₂
    let L₁ : MonoidalLeftAction.actionLeft P c ⋙ H ⟶ H' ⋙ MonoidalLeftAction.actionLeft P' c :=
      { app := fun p => δₗ H c p ≫ (c ⊴ₗ φ.app p)
        naturality := fun p p' f => by
          change H.map (c ⊴ₗ f) ≫ δₗ H c p' ≫ (c ⊴ₗ φ.app p') =
            (δₗ H c p ≫ (c ⊴ₗ φ.app p)) ≫ (c ⊴ₗ H'.map f)
          rw [δₗ_naturality_right_assoc, Category.assoc,
            ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
            φ.naturality] }
    let L₂ : MonoidalLeftAction.actionLeft P c ⋙ H ⟶ H' ⋙ MonoidalLeftAction.actionLeft P' c :=
      { app := fun p => φ.app (c ⊙ₗ p) ≫ δₗ H' c p
        naturality := fun p p' f => by
          change H.map (c ⊴ₗ f) ≫ φ.app (c ⊙ₗ p') ≫ δₗ H' c p' =
            (φ.app (c ⊙ₗ p) ≫ δₗ H' c p) ≫ (c ⊴ₗ H'.map f)
          rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
            δₗ_naturality_right] }
    have h₂ : L₁ = L₂ := hE.natTrans_ext (IsCocontinuousLinear.comp k (hP.1 c) hH)
      (IsCocontinuousLinear.comp k hH' (hP'.1 c))
      fun m n => h a₁ a₂ m n
    exact congrArg (fun t => t.app p) h₂
  -- then all `c`
  let K₁ : (MonoidalLeftAction.curriedAction C P).flip.obj p ⋙ H ⟶
      (MonoidalLeftAction.curriedAction C P').flip.obj (H'.obj p) :=
    { app := fun c => δₗ H c p ≫ (c ⊴ₗ φ.app p)
      naturality := fun c c' f => by
        change H.map (f ⊵ₗ p) ≫ δₗ H c' p ≫ (c' ⊴ₗ φ.app p) =
          (δₗ H c p ≫ (c ⊴ₗ φ.app p)) ≫ (f ⊵ₗ H'.obj p)
        rw [δₗ_naturality_left_assoc, Category.assoc, MonoidalLeftAction.action_exchange] }
  let K₂ : (MonoidalLeftAction.curriedAction C P).flip.obj p ⋙ H ⟶
      (MonoidalLeftAction.curriedAction C P').flip.obj (H'.obj p) :=
    { app := fun c => φ.app (c ⊙ₗ p) ≫ δₗ H' c p
      naturality := fun c c' f => by
        change H.map (f ⊵ₗ p) ≫ φ.app (c' ⊙ₗ p) ≫ δₗ H' c' p =
          (φ.app (c ⊙ₗ p) ≫ δₗ H' c p) ≫ (f ⊵ₗ H'.obj p)
        rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
          δₗ_naturality_left] }
  have h₃ : K₁ = K₂ := hT.natTrans_ext (IsCocontinuousLinear.comp k (hP.2 p) hH) (hP'.2 (H'.obj p))
    fun a₁ a₂ => h₁ a₁ a₂ p
  exact congrArg (fun t => t.app c) h₃

end Left

section Right

variable [MonoidalRightAction C P] [MonoidalRightAction C P']

/-- A natural transformation between cocontinuous linear functors with lineators for right
actions of `C` commutes with the lineators as soon as it does at the objects `a₁ ⊠ a₂` of `C`
and `m ⊠ n` of the source. -/
theorem δᵣ_comp_actionHomLeft_eq_of_generators {T : A₁ ⥤ A₂ ⥤ C}
    (hT : IsDeligneKellyProduct k T) {E : M ⥤ N ⥤ P} (hE : IsDeligneKellyProduct k E)
    (hP : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C P))
    (hP' : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C P'))
    {H H' : P ⥤ P'} [H.RightLinear C] [H'.RightLinear C] (hH : IsCocontinuousLinear k H)
    (hH' : IsCocontinuousLinear k H') (φ : H ⟶ H')
    (h : ∀ (m : M) (n : N) (b₁ : A₁) (b₂ : A₂),
      δᵣ H ((E.obj m).obj n) ((T.obj b₁).obj b₂) ≫
          (φ.app ((E.obj m).obj n) ⊵ᵣ (T.obj b₁).obj b₂) =
        φ.app ((E.obj m).obj n ⊙ᵣ (T.obj b₁).obj b₂) ≫
          δᵣ H' ((E.obj m).obj n) ((T.obj b₁).obj b₂))
    (p : P) (c : C) :
    δᵣ H p c ≫ (φ.app p ⊵ᵣ c) = φ.app (p ⊙ᵣ c) ≫ δᵣ H' p c := by
  have h₁ : ∀ (b₁ : A₁) (b₂ : A₂) (p : P),
      δᵣ H p ((T.obj b₁).obj b₂) ≫ (φ.app p ⊵ᵣ (T.obj b₁).obj b₂) =
        φ.app (p ⊙ᵣ (T.obj b₁).obj b₂) ≫ δᵣ H' p ((T.obj b₁).obj b₂) := by
    intro b₁ b₂ p
    let c := (T.obj b₁).obj b₂
    let L₁ : MonoidalRightAction.actionRight P c ⋙ H ⟶
        H' ⋙ MonoidalRightAction.actionRight P' c :=
      { app := fun p => δᵣ H p c ≫ (φ.app p ⊵ᵣ c)
        naturality := fun p p' f => by
          change H.map (f ⊵ᵣ c) ≫ δᵣ H p' c ≫ (φ.app p' ⊵ᵣ c) =
            (δᵣ H p c ≫ (φ.app p ⊵ᵣ c)) ≫ (H'.map f ⊵ᵣ c)
          rw [δᵣ_naturality_left_assoc, Category.assoc,
            ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
            φ.naturality] }
    let L₂ : MonoidalRightAction.actionRight P c ⋙ H ⟶
        H' ⋙ MonoidalRightAction.actionRight P' c :=
      { app := fun p => φ.app (p ⊙ᵣ c) ≫ δᵣ H' p c
        naturality := fun p p' f => by
          change H.map (f ⊵ᵣ c) ≫ φ.app (p' ⊙ᵣ c) ≫ δᵣ H' p' c =
            (φ.app (p ⊙ᵣ c) ≫ δᵣ H' p c) ≫ (H'.map f ⊵ᵣ c)
          rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
            δᵣ_naturality_left] }
    have h₂ : L₁ = L₂ := hE.natTrans_ext (IsCocontinuousLinear.comp k (hP.1 c) hH)
      (IsCocontinuousLinear.comp k hH' (hP'.1 c))
      fun m n => h m n b₁ b₂
    exact congrArg (fun t => t.app p) h₂
  let K₁ : (MonoidalRightAction.curriedAction C P).flip.obj p ⋙ H ⟶
      (MonoidalRightAction.curriedAction C P').flip.obj (H'.obj p) :=
    { app := fun c => δᵣ H p c ≫ (φ.app p ⊵ᵣ c)
      naturality := fun c c' f => by
        change H.map (p ⊴ᵣ f) ≫ δᵣ H p c' ≫ (φ.app p ⊵ᵣ c') =
          (δᵣ H p c ≫ (φ.app p ⊵ᵣ c)) ≫ (H'.obj p ⊴ᵣ f)
        rw [δᵣ_naturality_right_assoc, Category.assoc, ← MonoidalRightAction.action_exchange] }
  let K₂ : (MonoidalRightAction.curriedAction C P).flip.obj p ⋙ H ⟶
      (MonoidalRightAction.curriedAction C P').flip.obj (H'.obj p) :=
    { app := fun c => φ.app (p ⊙ᵣ c) ≫ δᵣ H' p c
      naturality := fun c c' f => by
        change H.map (p ⊴ᵣ f) ≫ φ.app (p ⊙ᵣ c') ≫ δᵣ H' p c' =
          (φ.app (p ⊙ᵣ c) ≫ δᵣ H' p c) ≫ (H'.obj p ⊴ᵣ f)
        rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
          δᵣ_naturality_right] }
  have h₃ : K₁ = K₂ := hT.natTrans_ext (IsCocontinuousLinear.comp k (hP.2 p) hH) (hP'.2 (H'.obj p))
    fun b₁ b₂ => h₁ b₁ b₂ p
  exact congrArg (fun t => t.app c) h₃

end Right

end PrTensorLemmas
