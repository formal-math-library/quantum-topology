/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.PushResolution
import Canon.Lemmas.OblomkovRozansky.StabilisationResolution

/-!
# Tools for chains of stages

The action left on the bottom of a split space by an action preserving the monomials, the action
on the generators of a pulled back factorisation, and a change of the values of the fixed forms
along an equivariant isomorphism.

## Main definitions

* `MatrixFactorization.gradedPart`.

## Main results

* `MatrixFactorization.EquivariantFactorization.generatorAction_pullbackObj`.
* `MatrixFactorization.BorelSpace.Projection.isResolvedBy_congrValues`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization

section Graded

variable {ι : Type} [LinearOrder ι] [Fintype ι] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {M : Type*} [Monoid M] {Φ : W ≃ₗ[ℂ] (Finset ι → V)}
  {ρ : M →* Module.End ℂ W}

/-- The action on the bottom of an action preserving the monomials. -/
def gradedPart (hgr : ∀ x A A', A ≠ A' → ∀ v, componentAt Φ A' (ρ x (monomialAt Φ A v)) = 0) :
    M →* Module.End ℂ V where
  toFun x := bottomPart Φ (ρ x)
  map_one' := LinearMap.ext fun v => by
    simp [bottomPart, componentAt_monomialAt_self]
  map_mul' x y := LinearMap.ext fun v => by
    show componentAt Φ ∅ ((ρ (x * y)) (monomialAt Φ ∅ v)) =
      componentAt Φ ∅ (ρ x (monomialAt Φ ∅ (componentAt Φ ∅ (ρ y (monomialAt Φ ∅ v)))))
    rw [← apply_monomialAt_of_graded (hgr y), map_mul, Module.End.mul_apply]

omit [Fintype ι] in
theorem gradedPart_apply
    (hgr : ∀ x A A', A ≠ A' → ∀ v, componentAt Φ A' (ρ x (monomialAt Φ A v)) = 0) (x : M) :
    gradedPart hgr x = bottomPart Φ (ρ x) :=
  rfl

end Graded

namespace EquivariantFactorization

variable {n ℓ ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {S' : BorelSpace G R₀ n ℓ'} {F : S.Point → ℂ}

/-- The torus and the parity act on a pulled back factorisation through the restricted torus. -/
theorem generatorAction_pullbackObj (φ : BorelSpace.Morphism S' S)
    (X : MixedFactorization S F) (p : ScaledTorus n ℓ' × ℤˣ) :
    (φ.pullbackObj X).generatorAction p =
      X.generatorAction (restrictTorus n φ.copies p.1, p.2) := by
  obtain ⟨s, u⟩ := p
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [generatorAction, signedAction_one_right]
    rfl
  · simp only [generatorAction, signedAction_neg_one]
    rfl

end EquivariantFactorization

namespace BorelSpace.Projection

open EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}
  {X : MixedFactorization S F} {Z : SubMulAction (EquivGroup G n (ℓ + 1)) S'.Point}
  {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {ρ : ScaledTorus n (ℓ + 1) × ℤˣ →* Module.End ℂ V}
  {ρ' : ScaledTorus n (ℓ + 1) × ℤˣ →* Module.End ℂ V'}

/-- A resolution of fixed forms carried along an equivariant isomorphism of the values. -/
theorem isResolvedBy_congrValues (π : Projection S' S) (e : V ≃ₗ[ℂ] V')
    (he : ∀ x v, e (ρ x v) = ρ' x (e v))
    (h : X.IsResolvedBy (π.locusInvariantsAction Z ρ)
      (π.fixedEnd (intertwinesUpTo_locusOperator_zero ρ))) :
    X.IsResolvedBy (π.locusInvariantsAction Z ρ')
      (π.fixedEnd (intertwinesUpTo_locusOperator_zero ρ')) := by
  have hsym : ∀ x v, e.symm (ρ' x v) = ρ x (e.symm v) := fun x v =>
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  let f : S'.LocusForms Z V →ₗ[ℂ] S'.LocusForms Z V' :=
    (S'.locusBaseChange Z e.toLinearMap).restrictScalars ℂ
  have hfi : IntertwinesUpTo (S'.locusAction Z ρ) (S'.locusAction Z ρ') 1 f := fun s y => by
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    exact (locusBaseChange_locusAction (fun w => he s w) y).symm
  let g := (π.isFixedPart_locusInvariants Z ρ').restrictModuleHom
    (π.isFixedPart_locusInvariants Z ρ) hfi
  have hf : IsModuleHom (Ω := S'.InvariantForms) (S'.locusAction Z ρ) (S'.locusAction Z ρ')
      (S'.locusOperator Z 0) (S'.locusOperator Z 0) f := by
    refine ⟨fun ω y => (S'.locusBaseChange Z e.toLinearMap).map_smul ω y, fun y => ?_, hfi⟩
    obtain ⟨x, rfl⟩ := (S'.vanishingForms Z V).mkQ_surjective y
    simp only [f, LinearMap.restrictScalars_apply, locusOperator_toLocus, locusBaseChange_toLocus]
    induction x with
    | zero => simp
    | tmul ω v => simp [columnOperator]
    | add a b ha hb => simp only [map_add, ha, hb]
  refine h.map (IsAcyclicMap.of_bijective ((π.isFixedPart_locusInvariants Z ρ').isModuleHom_restrictModuleHom
    (π.isFixedPart_locusInvariants Z ρ) (π.coe_fixedEnd _) (π.coe_fixedEnd _) hf) ?_)
  have hg : ∀ x, (g x : S'.LocusForms Z V') = S'.locusBaseChange Z e.toLinearMap x :=
    (π.isFixedPart_locusInvariants Z ρ').map_restrictModuleHom
      (π.isFixedPart_locusInvariants Z ρ) hfi
  refine ⟨fun x x' hx => Subtype.ext ?_, fun y => ?_⟩
  · have h := congrArg (fun w : π.locusInvariants Z ρ' =>
      S'.locusBaseChange Z e.symm.toLinearMap (w : S'.LocusForms Z V')) hx
    rw [hg, hg] at h
    refine ext_locusEval fun T z => ?_
    have h' := congrArg (fun w => S'.locusEval Z V w T z) h
    simpa using h'
  · refine ⟨⟨S'.locusBaseChange Z e.symm.toLinearMap y, fun c => ?_⟩, Subtype.ext ?_⟩
    · have hy := y.2 c
      simp only [MonoidHom.one_apply, one_smul, MonoidHom.comp_apply] at hy ⊢
      rw [← locusBaseChange_locusAction (fun w => hsym _ w), hy]
    · rw [hg]
      exact ext_locusEval fun T z => by simp

end BorelSpace.Projection

end MatrixFactorization
