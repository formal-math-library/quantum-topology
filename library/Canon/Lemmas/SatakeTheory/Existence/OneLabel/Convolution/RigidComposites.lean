/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.IrreducibleProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.DerivedProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.RigidProducts

/-!
# Natural endomorphisms of products on smooth schemes that compose

Quasi-coherent D-modules on irreducible smooth schemes that compose have only constants as natural
endomorphisms of their threefold products and of the inverse images along composites.

## Main results

* `SatakeTheory.hasRigidProducts_of_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsSatake

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

section

variable {P R T W : SmoothSpace k} [P.toOver.left.IsSeparated] [R.toOver.left.IsSeparated]
  [T.toOver.left.IsSeparated]

/-- Inverse images of external products of quasi-coherent modules. -/
theorem hasScalarEndomorphisms_restrictPairs [IrreducibleSpace W.toOver.left]
    (f : W ⟶ ((smoothExternalSystem k).tensor.obj P).obj R)
    (hE : ∀ A B, isQuasicoherentDModule P.toOver A → isQuasicoherentDModule R.toOver B →
      isQuasicoherentDModule (((smoothExternalSystem k).tensor.obj P).obj R).toOver
        ((((smoothExternalSystem k).ext P R).obj A).obj B))
    (hf : ∀ A, isQuasicoherentDModule (((smoothExternalSystem k).tensor.obj P).obj R).toOver A →
      isQuasicoherentDModule W.toOver (((smoothPullbackSystem k).pull f).obj A)) :
    HasScalarEndomorphisms k (restrictPairs hE ⋙ restrictFunctor hf) :=
  hasScalarEndomorphisms_pullbackProduct f hE hf

/-- Threefold external products of quasi-coherent modules. -/
theorem hasScalarEndomorphisms_restrictTriples
    [IrreducibleSpace (((smoothExternalSystem k).tensor.obj
      (((smoothExternalSystem k).tensor.obj P).obj R)).obj T).toOver.left]
    (hE : ∀ A B, isQuasicoherentDModule P.toOver A → isQuasicoherentDModule R.toOver B →
      isQuasicoherentDModule (((smoothExternalSystem k).tensor.obj P).obj R).toOver
        ((((smoothExternalSystem k).ext P R).obj A).obj B))
    (hE' : ∀ A C, isQuasicoherentDModule (((smoothExternalSystem k).tensor.obj P).obj R).toOver A →
      isQuasicoherentDModule T.toOver C →
      isQuasicoherentDModule (((smoothExternalSystem k).tensor.obj
        (((smoothExternalSystem k).tensor.obj P).obj R)).obj T).toOver
        ((((smoothExternalSystem k).ext _ T).obj A).obj C)) :
    HasScalarEndomorphisms k
      ((restrictPairs hE).prod (𝟭 (isQuasicoherentDModule T.toOver).FullSubcategory) ⋙
        restrictPairs hE') :=
  hasScalarEndomorphisms_tripleProduct hE hE'

end

section

variable {P R T W : SmoothSpace k} [P.toOver.left.IsSeparated] [R.toOver.left.IsSeparated]
  [T.toOver.left.IsSeparated] [IrreducibleSpace W.toOver.left] {Q₁ : ObjectProperty P.Modules}
  {Q₂ : ObjectProperty R.Modules}
  {Q₃ : ObjectProperty (((smoothExternalSystem k).tensor.obj P).obj R).Modules}
  {Q : ObjectProperty W.Modules} (h₁ : Q₁ = isQuasicoherentDModule P.toOver)
  (h₂ : Q₂ = isQuasicoherentDModule R.toOver) (h₃ : Q₃ = isQuasicoherentDModule _)
  (h : Q = isQuasicoherentDModule W.toOver)

include h₁ h

/-- Inverse images of quasi-coherent modules. -/
theorem hasScalarEndomorphisms_restrictPullback_of_eq (f : W ⟶ P)
    (hf : ∀ A, Q₁ A → Q (((smoothPullbackSystem k).pull f).obj A)) :
    HasScalarEndomorphisms k (restrictFunctor hf) := by
  subst h₁ h
  exact hasScalarEndomorphisms_restrictPullback f hf

include h₂ h₃

/-- Inverse images of external products of quasi-coherent modules. -/
theorem hasScalarEndomorphisms_pullbackProduct_of_eq
    (f : W ⟶ ((smoothExternalSystem k).tensor.obj P).obj R)
    (hE : ∀ A B, Q₁ A → Q₂ B → Q₃ ((((smoothExternalSystem k).ext P R).obj A).obj B))
    (hf : ∀ A, Q₃ A → Q (((smoothPullbackSystem k).pull f).obj A)) :
    HasScalarEndomorphisms k (restrictPairs hE ⋙ restrictFunctor hf) := by
  subst h₁ h₂ h₃ h
  exact hasScalarEndomorphisms_restrictPairs f hE hf

end

/-- Threefold external products of quasi-coherent modules. -/
theorem hasScalarEndomorphisms_tripleProduct_of_eq {P R T : SmoothSpace k}
    [P.toOver.left.IsSeparated] [R.toOver.left.IsSeparated] [T.toOver.left.IsSeparated]
    [IrreducibleSpace (((smoothExternalSystem k).tensor.obj
      (((smoothExternalSystem k).tensor.obj P).obj R)).obj T).toOver.left]
    {Q₁ : ObjectProperty P.Modules} {Q₂ : ObjectProperty R.Modules} {Q₃ : ObjectProperty T.Modules}
    {Q₁₂ : ObjectProperty (((smoothExternalSystem k).tensor.obj P).obj R).Modules}
    {Q : ObjectProperty (((smoothExternalSystem k).tensor.obj
      (((smoothExternalSystem k).tensor.obj P).obj R)).obj T).Modules}
    (h₁ : Q₁ = isQuasicoherentDModule P.toOver) (h₂ : Q₂ = isQuasicoherentDModule R.toOver)
    (h₃ : Q₃ = isQuasicoherentDModule T.toOver) (h₁₂ : Q₁₂ = isQuasicoherentDModule _)
    (h : Q = isQuasicoherentDModule _)
    (hE : ∀ A B, Q₁ A → Q₂ B → Q₁₂ ((((smoothExternalSystem k).ext P R).obj A).obj B))
    (hE' : ∀ A C, Q₁₂ A → Q₃ C → Q ((((smoothExternalSystem k).ext _ T).obj A).obj C)) :
    HasScalarEndomorphisms k
      ((restrictPairs hE).prod (𝟭 Q₃.FullSubcategory) ⋙ restrictPairs hE') := by
  subst h₁ h₂ h₃ h₁₂ h
  exact hasScalarEndomorphisms_restrictTriples hE hE'

/-- **Quasi-coherent D-modules on irreducible smooth schemes that compose** have only constants as
natural endomorphisms of their products. -/
theorem hasRigidProducts_of_eq {Y : ℕ → ℕ → SmoothSpace k}
    (μ : ∀ {a b c}, a ≤ b → b ≤ c →
      (((smoothExternalSystem k).tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c))
    (hY : ∀ {a b}, a ≤ b → IrreducibleSpace (Y a b).toOver.left ∧ (Y a b).toOver.left.IsSeparated)
    {Q : ∀ P : SmoothSpace k, ObjectProperty P.Modules}
    (hQ : ∀ P, Q P = isQuasicoherentDModule P.toOver)
    (hf : ∀ {P W : SmoothSpace k} (f : P ⟶ W) (A : W.Modules), Q W A →
      Q P (((smoothPullbackSystem k).pull f).obj A))
    (hE : ∀ {P R : SmoothSpace k} (A : P.Modules) (B : R.Modules), Q P A → Q R B →
      Q _ ((((smoothExternalSystem k).ext P R).obj A).obj B)) :
    HasRigidProducts k Q hf hE μ := by
  have key {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) :
      IrreducibleSpace (((smoothExternalSystem k).tensor.obj
        (((smoothExternalSystem k).tensor.obj (Y c e)).obj (Y b c))).obj (Y a b)).toOver.left := by
    have := (hY hab).1
    have := (hY hbc).1
    have := (hY hce).1
    have : IrreducibleSpace (((smoothExternalSystem k).tensor.obj (Y c e)).obj
        (Y b c)).toOver.left := irreducibleSpace_prod (Y c e).toOver (Y b c).toOver
    exact irreducibleSpace_prod (((smoothExternalSystem k).tensor.obj (Y c e)).obj (Y b c)).toOver
      (Y a b).toOver
  refine ⟨fun {a b c e} hab hbc hce => ?_, fun {a b c e} hab hbc hce => ?_,
    fun {a b c e} hab hbc hce => ?_, fun {a b c e} hab hbc hce => ?_⟩
  · have := key hab hbc hce
    have := (hY (hab.trans (hbc.trans hce))).2
    exact hasScalarEndomorphisms_restrictPullback_of_eq (hQ _) (hQ _) _ _
  · have := key hab hbc hce
    have := (hY (hbc.trans hce)).2
    have := (hY hab).2
    exact hasScalarEndomorphisms_pullbackProduct_of_eq (hQ _) (hQ _) (hQ _) (hQ _) _ _ _
  · have := (hY hab).1
    have := (hY hbc).1
    have := (hY hce).1
    have : IrreducibleSpace (((smoothExternalSystem k).tensor.obj (Y b c)).obj
        (Y a b)).toOver.left := irreducibleSpace_prod (Y b c).toOver (Y a b).toOver
    have : IrreducibleSpace (((smoothExternalSystem k).tensor.obj (Y c e)).obj
        (((smoothExternalSystem k).tensor.obj (Y b c)).obj (Y a b))).toOver.left :=
      irreducibleSpace_prod (Y c e).toOver
        (((smoothExternalSystem k).tensor.obj (Y b c)).obj (Y a b)).toOver
    have := (hY (hab.trans hbc)).2
    have := (hY hce).2
    exact hasScalarEndomorphisms_pullbackProduct_of_eq (hQ _) (hQ _) (hQ _) (hQ _) _ _ _
  · have := key hab hbc hce
    have := (hY hab).2
    have := (hY hbc).2
    have := (hY hce).2
    exact hasScalarEndomorphisms_tripleProduct_of_eq (hQ _) (hQ _) (hQ _) (hQ _) (hQ _) _ _

end SatakeTheory

end
