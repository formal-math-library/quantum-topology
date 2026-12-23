/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.PushResolution
import Canon.Lemmas.OblomkovRozansky.StabilisationResolution

/-!
# Multiplication by an invertible semi-invariant

An invariant function that is invertible on an invariant subset, fixed there by the root subgroups
and multiplied by a character under the torus gives an isomorphism of the forms on the subset with
two actions that differ by this character, and of their parts fixed by one copy of the torus.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `MatrixFactorization.BorelSpace.locusMul`: multiplication on the forms.
* `MatrixFactorization.BorelSpace.Projection.exists_isAcyclicMap_mul`: it carries an acyclic map
  into fixed forms with one action to one into those with the other.
-/

noncomputable section

open OblomkovRozansky TensorProduct
open MatrixFactorization.EquivariantFactorization (IsAcyclicMap)

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {Z : SubMulAction (EquivGroup G n ℓ) S.Point} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {s t : S.leftInvariants} (hst : ∀ z ∈ Z, s.1 z * t.1 z = 1)

/-- A function that is `1` on the subset multiplies forms on it trivially. -/
theorem ofFunction_smul_eq_self {a : S.leftInvariants} (ha : ∀ z ∈ Z, a.1 z = 1)
    (y : S.LocusForms Z V) :
    ScalarForms.ofFunction (Root n ℓ) S.leftInvariants a • y = y := by
  have h := smul_eq_zero_of_vanishes (Z := Z) (V := V)
    (ω := ScalarForms.ofFunction (Root n ℓ) S.leftInvariants (a - 1)) (fun T z hz => by
      rw [ScalarForms.coeff_ofFunction]
      by_cases hT : T = ∅
      · subst hT
        simp [Forms.single_apply_self, ha z hz]
      · simp [Forms.single_apply_ne hT]) y
  rwa [map_sub, map_one, sub_smul, one_smul, sub_eq_zero] at h

variable (V) in
/-- Multiplication by an invertible function. -/
def locusMul : S.LocusForms Z V ≃ₗ[ℂ] S.LocusForms Z V where
  toFun y := ScalarForms.ofFunction (Root n ℓ) S.leftInvariants s • y
  invFun y := ScalarForms.ofFunction (Root n ℓ) S.leftInvariants t • y
  map_add' := smul_add _
  map_smul' c y := smul_comm _ c y
  left_inv y := by
    simp only [smul_smul, ← map_mul]
    exact ofFunction_smul_eq_self (fun z hz => (mul_comm _ _).trans (hst z hz)) y
  right_inv y := by
    simp only [smul_smul, ← map_mul]
    exact ofFunction_smul_eq_self hst y

theorem locusMul_apply (y : S.LocusForms Z V) :
    locusMul V hst y = ScalarForms.ofFunction (Root n ℓ) S.leftInvariants s • y :=
  rfl

variable {ρ₀ ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V} {κ : ScaledTorus n ℓ × ℤˣ → ℂ}
  (hρ : ∀ x v, ρ x v = κ x • ρ₀ x v)
  (hκ : ∀ x, ∀ z ∈ Z, κ x * s.1 ((torusIncl G n ℓ x.1)⁻¹ • z) = s.1 z)
  (hfix : ∀ (r : Root n ℓ) (a : ℂ), ∀ z ∈ Z,
    s.1 ((rootSubgroup (G := G) r a)⁻¹ • z) = s.1 z)

include hρ in
/-- Actions differing by a scalar differ so on the forms. -/
theorem locusAction_eq_smul (x : ScaledTorus n ℓ × ℤˣ) (y : S.LocusForms Z V) :
    S.locusAction Z ρ x y = κ x • S.locusAction Z ρ₀ x y := by
  obtain ⟨w, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  induction w with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | tmul ω v =>
    rw [locusAction_toLocus, locusAction_toLocus, tensorAction_tmul, tensorAction_tmul, hρ,
      tmul_smul]
    exact LinearMap.map_smul_of_tower _ _ _

include hκ in
/-- The torus multiplies the function by the inverse character. -/
theorem smul_invariantAction_ofFunction (x : ScaledTorus n ℓ × ℤˣ) (y : S.LocusForms Z V) :
    κ x • S.invariantAction x (ScalarForms.ofFunction (Root n ℓ) S.leftInvariants s) • y =
      ScalarForms.ofFunction (Root n ℓ) S.leftInvariants s • y := by
  rw [← smul_assoc, ← sub_eq_zero, ← sub_smul]
  refine smul_eq_zero_of_vanishes (fun T z hz => ?_) y
  obtain ⟨x, u⟩ := x
  have hu : S.invariantAction (x, u) (ScalarForms.ofFunction (Root n ℓ) S.leftInvariants s) =
      S.invariantTorusAction x (ScalarForms.ofFunction (Root n ℓ) S.leftInvariants s) := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [invariantAction_one_right]
    · rw [invariantAction_neg_one, ScalarForms.parity_ofFunction]
  rw [hu, map_sub, map_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    coeff_invariantTorusAction, formsAction_apply, Pi.smul_apply, mapRep_apply,
    MonoidHom.one_apply, Module.End.one_apply, ScalarForms.coeff_ofFunction]
  by_cases hT : T = ∅
  · subst hT
    rw [Forms.single_apply_self, monomialWeight, Finset.prod_empty, MonoidHom.one_apply,
      Units.val_one, one_smul, smul_eq_mul, hκ (x, u) z hz, sub_self]
  · simp [Forms.single_apply_ne hT]

include hρ hκ hfix in
/-- Multiplication is a map of modules. -/
theorem isModuleHom_locusMul :
    IsModuleHom (Ω := S.InvariantForms) (S.locusAction Z ρ₀) (S.locusAction Z ρ)
      (S.locusOperator Z 0) (S.locusOperator Z 0) (locusMul V hst).toLinearMap where
  map_smul' ω y := by
    simp only [LinearEquiv.coe_coe, locusMul_apply, smul_smul,
      (ScalarForms.commute_ofFunction s ω).eq]
  comm y := by
    simp only [LinearEquiv.coe_coe, locusMul_apply, locusOperator_smul,
      invariantCe_ofFunction_smul_eq_zero s hfix, ScalarForms.parity_ofFunction, zero_add]
  intertwines x y := by
    simp only [LinearEquiv.coe_coe, locusMul_apply, MonoidHom.one_apply, Units.val_one, one_smul]
    rw [locusAction_smul, locusAction_eq_smul hρ, smul_comm,
      smul_invariantAction_ofFunction hκ]

namespace Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {Z' : SubMulAction (EquivGroup G n (ℓ + 1)) S'.Point}
  {F : S.Point → ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] [Module S.InvariantForms M]
  [IsScalarTower ℂ S.InvariantForms M] {ρM : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ M}
  {DM : Module.End ℂ M}

/-- **Multiplication by an invertible semi-invariant carries an acyclic map into fixed forms to
one into those of the twisted action.** -/
theorem exists_isAcyclicMap_mul (π : Projection S' S) {s t : S'.leftInvariants}
    (hst : ∀ z ∈ Z', s.1 z * t.1 z = 1)
    {ρ₀ ρ : ScaledTorus n (ℓ + 1) × ℤˣ →* Module.End ℂ V}
    {κ : ScaledTorus n (ℓ + 1) × ℤˣ → ℂ} (hρ : ∀ x v, ρ x v = κ x • ρ₀ x v)
    (hκ : ∀ x, ∀ z ∈ Z', κ x * s.1 ((torusIncl G n (ℓ + 1) x.1)⁻¹ • z) = s.1 z)
    (hfix : ∀ (r : Root n (ℓ + 1)) (a : ℂ), ∀ z ∈ Z',
      s.1 ((rootSubgroup (G := G) r a)⁻¹ • z) = s.1 z)
    {f : M →ₗ[ℂ] π.locusInvariants Z' ρ₀}
    (hf : IsAcyclicMap F ρM (π.locusInvariantsAction Z' ρ₀) DM
      (π.fixedEnd (intertwinesUpTo_locusOperator_zero ρ₀)) f) :
    ∃ g : M →ₗ[ℂ] π.locusInvariants Z' ρ,
      IsAcyclicMap F ρM (π.locusInvariantsAction Z' ρ) DM
        (π.fixedEnd (intertwinesUpTo_locusOperator_zero ρ)) g := by
  have hm := isModuleHom_locusMul (V := V) hst hρ hκ hfix
  let m := (π.isFixedPart_locusInvariants Z' ρ).restrictModuleHom
    (π.isFixedPart_locusInvariants Z' ρ₀) hm.intertwines
  have hmv : ∀ x, (m x : S'.LocusForms Z' V) = locusMul V hst x :=
    (π.isFixedPart_locusInvariants Z' ρ).map_restrictModuleHom
      (π.isFixedPart_locusInvariants Z' ρ₀) hm.intertwines
  have hP := π.isFixedPart_locusInvariants Z' ρ
  refine ⟨_, (IsAcyclicMap.of_bijective (hP.isModuleHom_restrictModuleHom
    (π.isFixedPart_locusInvariants Z' ρ₀) (π.coe_fixedEnd _) (π.coe_fixedEnd _) hm)
    ⟨fun x y h => Subtype.ext ((locusMul V hst).injective ?_), fun y => ?_⟩).comp hf⟩
  · rw [← hmv, ← hmv]
    exact congrArg Subtype.val h
  · refine ⟨⟨(locusMul V hst).symm y.1, fun c => (locusMul V hst).injective ?_⟩,
      Subtype.ext ((hmv _).trans ((locusMul V hst).apply_symm_apply _))⟩
    have hc := y.2 c
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, one_smul] at hc ⊢
    have h := hm.intertwines
      (MonoidHom.inl (ScaledTorus n (ℓ + 1)) ℤˣ (copyTorusHom n π.copy c))
      ((locusMul V hst).symm y.1)
    simp only [MonoidHom.one_apply, Units.val_one, one_smul, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at h
    rw [← h, LinearEquiv.apply_symm_apply, hc]

end Projection

end MatrixFactorization.BorelSpace
