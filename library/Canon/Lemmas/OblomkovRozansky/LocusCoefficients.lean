/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.KoszulAugmentation

/-!
# Values, coefficients and restrictions of forms on an invariant subset

The forms on `Z` with values in `V` are determined by their values at the points of `Z`. Linear
maps of the values and restriction to a smaller subset act on them, linearly over the forms.

## Main definitions

* `MatrixFactorization.BorelSpace.locusEval`, `MatrixFactorization.BorelSpace.locusBaseChange`,
  `MatrixFactorization.BorelSpace.locusRestrict`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {Z Z₂ : SubMulAction (EquivGroup G n ℓ) S.Point} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

variable (S Z V) in
/-- The values of a form on `Z` at the points of `Z`. -/
def locusEval : S.LocusForms Z V →ₗ[ℂ] Finset (Root n ℓ) → Z → V :=
  ((S.vanishingForms Z V).restrictScalars ℂ).liftQ
    ((LinearMap.pi fun T => LinearMap.pi fun z : Z =>
        (LinearMap.proj (R := ℂ) (φ := fun _ : S.Point => V) z.1) ∘ₗ
          (LinearMap.proj (R := ℂ) (φ := fun _ : Finset (Root n ℓ) => S.Point → V) T)) ∘ₗ
      tensorToForms (Root n ℓ) S.leftInvariants V)
    (fun _ hx => funext fun T => funext fun z => hx T z.1 z.2) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ (S.vanishingForms Z V)).symm.toLinearMap

theorem locusEval_toLocus (x : S.InvariantForms ⊗[ℂ] V) (T : Finset (Root n ℓ)) (z : Z) :
    S.locusEval Z V (S.toLocus Z V x) T z =
      tensorToForms (Root n ℓ) S.leftInvariants V x T z.1 :=
  rfl

theorem locusEval_injective : Function.Injective (S.locusEval Z V) :=
  (injective_iff_map_eq_zero _).2 fun y hy => by
    obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
    exact toLocus_eq_zero_iff.2 fun T z hz => congrFun (congrFun hy T) ⟨z, hz⟩

theorem ext_locusEval {y y' : S.LocusForms Z V}
    (h : ∀ T z, S.locusEval Z V y T z = S.locusEval Z V y' T z) : y = y' :=
  locusEval_injective (funext fun T => funext (h T))

/-- Scalars act on the values by the product of forms. -/
theorem locusEval_smul (ω : S.InvariantForms) (y : S.LocusForms Z V) (T : Finset (Root n ℓ))
    (z : Z) :
    S.locusEval Z V (ω • y) T z = Forms.mul (LinearMap.lsmul ℂ V) LinearMap.id
      (fun U (w : Z) => ω.coeff U w.1) (S.locusEval Z V y) T z := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  rw [← map_smul, locusEval_toLocus]
  have h := congrArg Subtype.val (formsInEquiv_smul ω x)
  rw [coe_formsInEquiv] at h
  rw [h, coe_smul_formsIn, coe_formsInEquiv]
  rfl

/-- A multiple of a constant. -/
theorem locusEval_smul_of_single {ω : S.InvariantForms} {y : S.LocusForms Z V} {g : Z → V}
    (hy : S.locusEval Z V y = Forms.single ∅ g) (T : Finset (Root n ℓ)) (z : Z) :
    S.locusEval Z V (ω • y) T z = ω.coeff T z.1 • g z := by
  rw [locusEval_smul, hy, Forms.mul_single_empty]
  rfl

theorem locusEval_one_tmul (v : V) :
    S.locusEval Z V (S.toLocus Z V ((1 : S.InvariantForms) ⊗ₜ v)) = Forms.single ∅ fun _ => v := by
  funext T z
  rw [locusEval_toLocus]
  by_cases h : T = ∅
  · subst h
    simp [ScalarForms.coeff_one, Forms.single_apply_self]
  · simp [ScalarForms.coeff_one, Forms.single_apply_ne h]

/-- Forms that vanish on `Z` as multiples of any form vanish there. -/
theorem smul_eq_zero_of_vanishes {ω : S.InvariantForms}
    (hω : ∀ T, ∀ z ∈ Z, ω.coeff T z = 0) (y : S.LocusForms Z V) : ω • y = 0 :=
  ext_locusEval fun T z => by
    rw [locusEval_smul, map_zero]
    exact Finset.sum_eq_zero fun U _ => by simp [hω _ z.1 z.2]

variable (S Z) in
/-- A linear map of the values, on the forms on `Z`. -/
def locusBaseChange (f : W →ₗ[ℂ] V) : S.LocusForms Z W →ₗ[S.InvariantForms] S.LocusForms Z V :=
  (S.vanishingForms Z W).mapQ (S.vanishingForms Z V) (f.baseChange S.InvariantForms)
    fun _ hx T z hz => by rw [tensorToForms_baseChange, hx T z hz, map_zero]

theorem locusBaseChange_toLocus (f : W →ₗ[ℂ] V) (x : S.InvariantForms ⊗[ℂ] W) :
    S.locusBaseChange Z f (S.toLocus Z W x) = S.toLocus Z V (f.baseChange S.InvariantForms x) :=
  rfl

@[simp]
theorem locusEval_locusBaseChange (f : W →ₗ[ℂ] V) (y : S.LocusForms Z W)
    (T : Finset (Root n ℓ)) (z : Z) :
    S.locusEval Z V (S.locusBaseChange Z f y) T z = f (S.locusEval Z W y T z) := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z W).mkQ_surjective y
  exact tensorToForms_baseChange f x T z.1

variable (S V) in
/-- Restriction to a smaller subset. -/
def locusRestrict (h : Z₂ ≤ Z) : S.LocusForms Z V →ₗ[S.InvariantForms] S.LocusForms Z₂ V :=
  (S.vanishingForms Z V).mapQ (S.vanishingForms Z₂ V) LinearMap.id
    fun _ hx T z hz => hx T z (h hz)

theorem locusRestrict_toLocus (h : Z₂ ≤ Z) (x : S.InvariantForms ⊗[ℂ] V) :
    S.locusRestrict V h (S.toLocus Z V x) = S.toLocus Z₂ V x :=
  rfl

theorem locusEval_locusRestrict (h : Z₂ ≤ Z) (y : S.LocusForms Z V)
    (T : Finset (Root n ℓ)) (z : Z₂) :
    S.locusEval Z₂ V (S.locusRestrict V h y) T z = S.locusEval Z V y T ⟨z.1, h z.2⟩ := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  rfl

/-- An equivariant linear map of the values intertwines. -/
theorem locusBaseChange_locusAction {ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ W}
    {ρ' : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V} {f : W →ₗ[ℂ] V}
    {s : ScaledTorus n ℓ × ℤˣ} (hf : ∀ w, f (ρ s w) = ρ' s (f w)) (y : S.LocusForms Z W) :
    S.locusBaseChange Z f (S.locusAction Z ρ s y) =
      S.locusAction Z ρ' s (S.locusBaseChange Z f y) := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z W).mkQ_surjective y
  rw [locusAction_toLocus, locusBaseChange_toLocus, locusBaseChange_toLocus, locusAction_toLocus]
  refine congrArg _ ?_
  induction x with
  | zero => simp
  | tmul ω w => simp [tensorAction_tmul, hf]
  | add a b ha hb => simp [ha, hb]

theorem locusRestrict_locusAction (h : Z₂ ≤ Z) (ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V)
    (s : ScaledTorus n ℓ × ℤˣ) (y : S.LocusForms Z V) :
    S.locusRestrict V h (S.locusAction Z ρ s y) =
      S.locusAction Z₂ ρ s (S.locusRestrict V h y) := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  rw [locusAction_toLocus, locusRestrict_toLocus, locusRestrict_toLocus, locusAction_toLocus]

end MatrixFactorization.BorelSpace
