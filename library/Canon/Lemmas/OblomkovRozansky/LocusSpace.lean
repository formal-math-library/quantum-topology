/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.LocusComap
import Canon.Lemmas.OblomkovRozansky.PushLocusForms
import Canon.Lemmas.OblomkovRozansky.SectionRetraction

/-!
# Forms on an invariant subset as forms of a space

With a section to `G`, the invariant functions on an invariant subset `Z` are restrictions of
invariant functions, so the forms on `Z` with values in a vector space are the free module on it
over the invariant forms of `Z` as a space, compatibly with semilinear operators and the torus.

## Main definitions

* `MatrixFactorization.BorelSpace.inclusion`: the map of the space `Z` into the whole space.
* `MatrixFactorization.BorelSpace.locusPullback`: forms on `Z` as forms of the space `Z`.

## Main results

* `MatrixFactorization.BorelSpace.locusPullback_bijective`,
  `MatrixFactorization.BorelSpace.locusPullback_operator`.
* `MatrixFactorization.BorelSpace.Projection.isFixedPart_locusPullback`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ) (Z : SubMulAction (EquivGroup G n ℓ) S.Point)
  [Fact (S.IsClosedLocus Z)] (V : Type*) [AddCommGroup V] [Module ℂ V]

/-- The inclusion of an invariant subset as a map of spaces. -/
def inclusion : Morphism (S.restrictSpace Z) S where
  toFun z := z.1
  copies := RelEmbedding.refl _
  regular a ha := ⟨a, ha, rfl⟩
  map_smul _ _ := rfl

variable {S Z V}

theorem mapCopy_inclusion :
    Root.mapCopy (n := n) (S.inclusion Z).copies = Function.Embedding.refl _ :=
  Function.Embedding.ext fun _ => Root.ext rfl rfl rfl

/-- The coefficients of a form restricted to `Z`. -/
theorem tensorToForms_inclusion (x : S.InvariantForms ⊗[ℂ] V) (T : Finset (Root n ℓ))
    (z : (S.restrictSpace Z).Point) :
    tensorToForms (Root n ℓ) (S.restrictSpace Z).leftInvariants V
        ((S.inclusion Z).invariantComap.toLinearMap.rTensor V x) T z =
      tensorToForms (Root n ℓ) S.leftInvariants V x T z.1 := by
  rw [Morphism.tensorToForms_rTensor_invariantComap]
  conv_lhs => rw [← Finset.map_refl (s := T), ← mapCopy_inclusion (S := S) (Z := Z)]
  simp [Morphism.comap, Forms.comap_apply_map]
  rfl

/-- A map on a subset factors through the inclusion. -/
theorem Morphism.invariantComap_restrict {ℓ' : ℕ} {T : BorelSpace G R₀ n ℓ'} (φ : Morphism S T)
    (ω : T.InvariantForms) :
    (φ.restrict Z).invariantComap ω = (S.inclusion Z).invariantComap (φ.invariantComap ω) := by
  refine ScalarForms.ext (funext fun U => funext fun z => ?_)
  have h := tensorToForms_inclusion (V := ℂ) (φ.invariantComap ω ⊗ₜ (1 : ℂ)) U z
  simp only [LinearMap.rTensor_tmul, tensorToForms_tmul, smul_eq_mul, mul_one,
    AlgHom.toLinearMap_apply] at h
  rw [h]
  simp only [coeff_invariantComap, comap]
  by_cases hU : ∃ W : Finset (Root n ℓ'), U = W.map (Root.mapCopy φ.copies)
  · obtain ⟨W, rfl⟩ := hU
    rw [Forms.comap_apply_map]
    exact congrFun (Forms.comap_apply_map (e := Root.mapCopy φ.copies) _ _ W) z
  · push Not at hU
    rw [Forms.comap_apply_of_forall_ne _ _ hU]
    exact congrFun (Forms.comap_apply_of_forall_ne (e := Root.mapCopy φ.copies) _ _ hU) z

variable (S Z V) in
/-- The forms on `Z` as forms of the space `Z`. -/
def locusPullback : S.LocusForms Z V →ₗ[ℂ] (S.restrictSpace Z).InvariantForms ⊗[ℂ] V :=
  ((S.vanishingForms Z V).restrictScalars ℂ).liftQ
    ((S.inclusion Z).invariantComap.toLinearMap.rTensor V)
    (fun _ hx => tensorToForms_injective (funext fun T => funext fun z =>
      (tensorToForms_inclusion _ T z).trans
        ((hx T z.1 z.2).trans (by simp)))) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ (S.vanishingForms Z V)).symm.toLinearMap

theorem locusPullback_toLocus (x : S.InvariantForms ⊗[ℂ] V) :
    S.locusPullback Z V (S.toLocus Z V x) =
      (S.inclusion Z).invariantComap.toLinearMap.rTensor V x :=
  rfl

/-- It is semilinear along restriction. -/
theorem locusPullback_smul (ω : S.InvariantForms) (y : S.LocusForms Z V) :
    S.locusPullback Z V (ω • y) = (S.inclusion Z).invariantComap ω • S.locusPullback Z V y := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  rw [← map_smul, locusPullback_toLocus, locusPullback_toLocus,
    Morphism.rTensor_invariantComap_smul]

/-- It intertwines the torus and the parity. -/
theorem locusPullback_locusAction (ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V)
    (p : ScaledTorus n ℓ × ℤˣ) (y : S.LocusForms Z V) :
    S.locusPullback Z V (S.locusAction Z ρ p y) =
      tensorAction (S.restrictSpace Z).invariantAction ρ p (S.locusPullback Z V y) := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  rw [locusAction_toLocus, locusPullback_toLocus, locusPullback_toLocus]
  induction x with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul ω v =>
    simp only [tensorAction_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      (S.inclusion Z).invariantAction_invariantComap]
    rfl

/-- It carries semilinear operators that agree on the constant forms into each other. -/
theorem locusPullback_operator {D : Module.End ℂ (S.LocusForms Z V)}
    {D' : Module.End ℂ ((S.restrictSpace Z).InvariantForms ⊗[ℂ] V)}
    (hD : ∀ (ω : S.InvariantForms) y,
      D (ω • y) = S.invariantCe ω • y + ScalarForms.parity ω • D y)
    (hD' : ∀ (ω : (S.restrictSpace Z).InvariantForms) y,
      D' (ω • y) = (S.restrictSpace Z).invariantCe ω • y + ScalarForms.parity ω • D' y)
    (h : ∀ v, S.locusPullback Z V (D (S.toLocus Z V ((1 : S.InvariantForms) ⊗ₜ v))) =
      D' ((1 : (S.restrictSpace Z).InvariantForms) ⊗ₜ v))
    (y : S.LocusForms Z V) : S.locusPullback Z V (D y) = D' (S.locusPullback Z V y) := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  induction x with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul ω v =>
    rw [show ω ⊗ₜ[ℂ] v = ω • ((1 : S.InvariantForms) ⊗ₜ[ℂ] v) by
        rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, hD, map_add, locusPullback_smul, locusPullback_smul, locusPullback_smul, h, hD',
      Morphism.invariantComap_invariantCe, Morphism.invariantComap_parity, locusPullback_toLocus,
      LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]

/-- It is injective. -/
theorem locusPullback_injective : Function.Injective (S.locusPullback Z V) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  refine toLocus_eq_zero_iff.2 fun T z hz => ?_
  rw [← tensorToForms_inclusion x T (⟨z, hz⟩ : (S.restrictSpace Z).Point), ← locusPullback_toLocus,
    hy]
  simp

end BorelSpace

/-- With a section, the invariant functions on an invariant subset extend. -/
theorem StrongSection.exists_eq_on {S : BorelSpace G R₀ n ℓ} (γ : StrongSection S)
    {Z : SubMulAction (EquivGroup G n ℓ) S.Point} [Fact (S.IsClosedLocus Z)] {a : Z → ℂ}
    (ha : a ∈ (S.restrictSpace Z).leftInvariants) :
    ∃ b : S.leftInvariants, ∀ z : Z, (b : S.Point → ℂ) z.1 = a z := by
  obtain ⟨⟨b, hb, rfl⟩, hinv⟩ := ha
  refine ⟨γ.retraction ⟨b, hb⟩, fun z => ?_⟩
  exact hinv (γ.toFun z.1)⁻¹ z

namespace BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {Z : SubMulAction (EquivGroup G n ℓ) S.Point}
  [Fact (S.IsClosedLocus Z)] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- With a section it is bijective. -/
theorem locusPullback_bijective (γ : StrongSection S) :
    Function.Bijective (S.locusPullback Z V) := by
  refine ⟨locusPullback_injective, fun y => ?_⟩
  induction y with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u + v, map_add _ _ _⟩
  | tmul ω v =>
    choose b hb using fun T => γ.exists_eq_on (Z := Z) (regularMaps_complex.1 (ω.coeff_mem T))
    refine ⟨S.toLocus Z V
      (ScalarForms.mk (fun T => (b T : S.Point → ℂ))
        (fun T => regularMaps_complex.2 (b T).2) ⊗ₜ v), tensorToForms_injective ?_⟩
    funext T z
    rw [locusPullback_toLocus, tensorToForms_inclusion]
    simp only [tensorToForms_tmul]
    exact congrArg (· • v) (hb T z)

namespace Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} (π : Projection S' S)
  {Z' : SubMulAction (EquivGroup G n (ℓ + 1)) S'.Point} [Fact (S'.IsClosedLocus Z')]
  (ρ : ScaledTorus n (ℓ + 1) × ℤˣ →* Module.End ℂ V)

/-- The fixed forms on `Z'` are the invariant part of the free module on the space `Z'`. -/
theorem isFixedPart_locusPullback (γ : StrongSection S') :
    IsFixedPart (π.toMorphism.restrict Z').invariantComap
      ((extendTorus n π.copy).prodMap (MonoidHom.id ℤˣ))
      ((MonoidHom.inl (ScaledTorus n (ℓ + 1)) ℤˣ).comp (copyTorusHom n π.copy))
      (π.locusInvariantsAction Z' ρ) (tensorAction (S'.restrictSpace Z').invariantAction ρ)
      (S'.locusPullback Z' V ∘ₗ (π.locusInvariants Z' ρ).subtype) where
  injective := locusPullback_injective.comp Subtype.val_injective
  range_eq := by
    ext y
    obtain ⟨y, rfl⟩ := (locusPullback_bijective γ).2 y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx⟩ c
      rw [← hx, LinearMap.comp_apply, MonoidHom.one_apply, one_smul, MonoidHom.comp_apply,
        ← locusPullback_locusAction]
      exact congrArg _ ((π.isFixedPart_locusInvariants Z' ρ).fixed x c)
    · refine ⟨⟨y, fun c => locusPullback_injective ?_⟩, rfl⟩
      simp only [MonoidHom.comp_apply, MonoidHom.one_apply, one_smul]
      rw [locusPullback_locusAction]
      simpa using hy c
  map_scalar ω x := by
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, coe_smul_locusInvariants,
      locusPullback_smul, Morphism.invariantComap_restrict]
  map_action p x := locusPullback_locusAction ρ _ _

end Projection

end BorelSpace

end MatrixFactorization
