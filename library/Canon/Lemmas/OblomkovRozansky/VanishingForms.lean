/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.InvariantForms
import Canon.Lemmas.OblomkovRozansky.RestrictedCochains
import Canon.Lemmas.OblomkovRozansky.FreeModuleCone
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Forms on an invariant subset with values in a vector space

The invariant forms with values in `V` that vanish on an invariant subset `Z` are stable under
every operator that is semilinear for the Chevalley–Eilenberg differential and under the torus.
The quotient is the module of forms on `Z` with values in `V`, the target of the augmentation of a
Koszul stabilisation with coefficients.

## Main definitions

* `MatrixFactorization.BorelSpace.vanishingForms`, `MatrixFactorization.BorelSpace.LocusForms`.
* `MatrixFactorization.BorelSpace.locusMap`: operators on the quotient.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} (S : BorelSpace G R₀ n ℓ)
  (Z : SubMulAction (EquivGroup G n ℓ) S.Point) (V : Type*) [AddCommGroup V] [Module ℂ V]

/-- The invariant forms with values in `V` that vanish on `Z`. -/
def vanishingForms : Submodule S.InvariantForms (S.InvariantForms ⊗[ℂ] V) where
  carrier := {x | ∀ T, ∀ z ∈ Z, tensorToForms (Root n ℓ) S.leftInvariants V x T z = 0}
  add_mem' {a b} ha hb T z hz := by simp [ha T z hz, hb T z hz]
  zero_mem' T z _ := by simp
  smul_mem' c x hx T z hz := by
    have h := congrArg Subtype.val (formsInEquiv_smul c x)
    rw [coe_formsInEquiv] at h
    rw [h, coe_smul_formsIn, coe_formsInEquiv, Forms.mul]
    exact Finset.sum_eq_zero fun U _ => by simp [hx _ z hz]

variable {S Z V}

theorem tmul_mem_vanishingForms {ω : S.InvariantForms} (hω : ∀ T, ∀ z ∈ Z, ω.coeff T z = 0)
    (v : V) : ω ⊗ₜ v ∈ S.vanishingForms Z V := fun T z hz => by simp [hω T z hz]

/-- Forms vanishing on `Z` are sums of scalar forms vanishing there times vectors. -/
theorem vanishingForms_induction {p : S.InvariantForms ⊗[ℂ] V → Prop}
    (hadd : ∀ x y, p x → p y → p (x + y)) (h0 : p 0)
    (htmul : ∀ (ω : S.InvariantForms) v, (∀ T, ∀ z ∈ Z, ω.coeff T z = 0) → p (ω ⊗ₜ v))
    {x : S.InvariantForms ⊗[ℂ] V} (hx : x ∈ S.vanishingForms Z V) : p x := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  have hc : ∀ i T, ∀ z ∈ Z, (TensorProduct.equivFinsuppOfBasisRight b x i).coeff T z = 0 :=
    fun i T z hz => by rw [coord_tensorToForms, hx T z hz, map_zero]
  rw [← (TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply x,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum]
  exact Finset.sum_induction _ p hadd h0 fun i _ => htmul _ _ (hc i)

/-- The differential preserves vanishing on `Z`. -/
theorem coeff_invariantCe_eq_zero {ω : S.InvariantForms} (hω : ∀ T, ∀ z ∈ Z, ω.coeff T z = 0)
    (T : Finset (Root n ℓ)) {z : S.Point} (hz : z ∈ Z) : (S.invariantCe ω).coeff T z = 0 := by
  have hm := mem_cochains_of_mem_invariantCochains ω.coeff_mem
  have h := restrictForm_ce (Z := S.closureLocus Z)
    (isRationalRep_trivial (n := n) (ℓ := ℓ) (R₀ := R₀)) hm
  have h0 : S.restrictForm (S.closureLocus Z) ω.coeff = 0 := funext fun U => funext fun w =>
    w.2 _ (regularMaps_complex.1 (hm U)) (hω U)
  rw [h0] at h
  have h1 := congrFun (congrFun h T) ⟨z, fun _ _ h => h z hz⟩
  rw [coeff_invariantCe]
  refine h1.trans ?_
  simp [BorelSpace.ce, ceOn_zero isRationalRep_trivial]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Semilinear operators preserve vanishing on `Z`. -/
theorem semilinear_mem_vanishingForms {D : Module.End ℂ (S.InvariantForms ⊗[ℂ] V)}
    (hD : ∀ (ω : S.InvariantForms) x, D (ω • x) = S.invariantCe ω • x + ScalarForms.parity ω • D x)
    {x : S.InvariantForms ⊗[ℂ] V} (hx : x ∈ S.vanishingForms Z V) :
    D x ∈ S.vanishingForms Z V := by
  refine vanishingForms_induction (p := fun y => D y ∈ S.vanishingForms Z V)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) (by simp) (fun ω v hω => ?_) hx
  rw [show ω ⊗ₜ[ℂ] v = ω • ((1 : S.InvariantForms) ⊗ₜ[ℂ] v) by
    rw [smul_tmul', smul_eq_mul, mul_one], hD, smul_tmul', smul_eq_mul, mul_one]
  refine add_mem (tmul_mem_vanishingForms (fun T z hz => coeff_invariantCe_eq_zero hω T hz) v)
    fun T z hz => ?_
  have h := congrArg Subtype.val (formsInEquiv_smul (ScalarForms.parity ω)
    (D ((1 : S.InvariantForms) ⊗ₜ v)))
  rw [coe_formsInEquiv] at h
  rw [h, coe_smul_formsIn, Forms.mul]
  exact Finset.sum_eq_zero fun U _ => by simp [Forms.totalSign, hω _ z hz]

/-- The torus and the parity preserve vanishing on `Z`. -/
theorem tensorAction_mem_vanishingForms (ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V)
    (s : ScaledTorus n ℓ × ℤˣ) {x : S.InvariantForms ⊗[ℂ] V} (hx : x ∈ S.vanishingForms Z V) :
    tensorAction S.invariantAction ρ s x ∈ S.vanishingForms Z V := by
  refine vanishingForms_induction
    (p := fun y => tensorAction S.invariantAction ρ s y ∈ S.vanishingForms Z V)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) (by simp) (fun ω v hω => ?_) hx
  rw [tensorAction_tmul]
  refine tmul_mem_vanishingForms (fun T z hz => ?_) _
  obtain ⟨s, u⟩ := s
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [invariantAction_one_right, coeff_invariantTorusAction, formsAction_apply,
      hω T _ (Z.smul_mem (torusIncl G n ℓ s)⁻¹ hz)]
  · simp [invariantAction_neg_one, coeff_invariantTorusAction, formsAction_apply,
      Forms.totalSign, hω T _ (Z.smul_mem (torusIncl G n ℓ s)⁻¹ hz)]

variable (S Z V)

/-- The invariant forms on `Z` with values in `V`. -/
abbrev LocusForms : Type _ :=
  (S.InvariantForms ⊗[ℂ] V) ⧸ S.vanishingForms Z V

/-- The class of a form on `Z`. -/
abbrev toLocus : S.InvariantForms ⊗[ℂ] V →ₗ[S.InvariantForms] S.LocusForms Z V :=
  (S.vanishingForms Z V).mkQ

variable {S Z V}

theorem toLocus_eq_zero_iff {x : S.InvariantForms ⊗[ℂ] V} :
    S.toLocus Z V x = 0 ↔ x ∈ S.vanishingForms Z V :=
  Submodule.Quotient.mk_eq_zero _

/-- An operator that preserves vanishing on `Z`, on the forms on `Z`. -/
def locusMap (L : Module.End ℂ (S.InvariantForms ⊗[ℂ] V))
    (hL : ∀ x ∈ S.vanishingForms Z V, L x ∈ S.vanishingForms Z V) :
    Module.End ℂ (S.LocusForms Z V) :=
  ((S.vanishingForms Z V).restrictScalars ℂ).liftQ
    (((S.vanishingForms Z V).mkQ.restrictScalars ℂ) ∘ₗ L)
    (fun x hx => (Submodule.Quotient.mk_eq_zero _).2 (hL x hx)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ (S.vanishingForms Z V)).symm.toLinearMap

@[simp]
theorem locusMap_mk (L : Module.End ℂ (S.InvariantForms ⊗[ℂ] V))
    (hL : ∀ x ∈ S.vanishingForms Z V, L x ∈ S.vanishingForms Z V)
    (x : S.InvariantForms ⊗[ℂ] V) :
    locusMap L hL (Submodule.Quotient.mk x) = Submodule.Quotient.mk (L x) :=
  rfl

variable (S Z) in
/-- The torus and the parity on the forms on `Z`. -/
def locusAction (ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V) :
    ScaledTorus n ℓ × ℤˣ →* Module.End ℂ (S.LocusForms Z V) where
  toFun s := locusMap (tensorAction S.invariantAction ρ s)
    fun _ => tensorAction_mem_vanishingForms ρ s
  map_one' := LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
    simp
  map_mul' s s' := LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
    simp

theorem locusAction_toLocus (ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V)
    (s : ScaledTorus n ℓ × ℤˣ) (x : S.InvariantForms ⊗[ℂ] V) :
    S.locusAction Z ρ s (S.toLocus Z V x) =
      S.toLocus Z V (tensorAction S.invariantAction ρ s x) := by
  simp [locusAction]

/-- The action is compatible with the scalars. -/
theorem locusAction_smul (ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V)
    (s : ScaledTorus n ℓ × ℤˣ) (α : S.InvariantForms) (y : S.LocusForms Z V) :
    S.locusAction Z ρ s (α • y) = S.invariantAction s α • S.locusAction Z ρ s y := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  rw [← map_smul, locusAction_toLocus, locusAction_toLocus,
    tensorAction_smul invariantAction_mul, map_smul]

/-- The forms on `Z` are the sum of their weight spaces. -/
theorem iSup_weightVectors_locusAction {ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V}
    (hρ : ⨆ χ, weightVectors ρ χ = ⊤) :
    ⨆ ψ, weightVectors (S.locusAction Z ρ) ψ = ⊤ := by
  refine eq_top_iff.2 fun y hy => ?_
  clear hy
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  have hx : x ∈ ⨆ ψ, weightVectors (tensorAction S.invariantAction ρ) ψ :=
    iSup_weightVectors_tensorAction (iSup_weightVectors_invariantAction (S := S)) hρ ▸
      Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem ψ v hv =>
    refine Submodule.mem_iSup_of_mem ψ fun s => ?_
    rw [locusAction_toLocus, hv s, LinearMap.map_smul_of_tower]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv

end MatrixFactorization.BorelSpace
