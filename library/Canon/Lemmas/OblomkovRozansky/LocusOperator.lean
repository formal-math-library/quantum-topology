/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.InvariantComap
import Canon.Lemmas.OblomkovRozansky.LocusCoefficients

/-!
# Semilinear operators given on constant forms

A linear map from the values to the forms with values extends to one operator that is semilinear
for the Chevalley–Eilenberg differential. On the forms on an invariant subset it squares to a
function if it does so on constants, and it has the weight of `t` if it does so on constants. An
invariant function fixed on the subset by the root subgroups is closed there.

## Main definitions

* `MatrixFactorization.BorelSpace.columnOperator`, `MatrixFactorization.BorelSpace.locusOperator`.

## Main results

* `MatrixFactorization.BorelSpace.isSemilinearFactor_locusOperator`,
  `MatrixFactorization.BorelSpace.intertwinesUpTo_locusOperator`.
* `MatrixFactorization.BorelSpace.invariantCe_ofFunction_smul_eq_zero`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {Z : SubMulAction (EquivGroup G n ℓ) S.Point} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The differential kills constants. -/
theorem invariantCe_one : S.invariantCe 1 = 0 := by
  simpa using invariantCe_mul (S := S) 1 1

/-- The differential has the weight of `t`. -/
theorem intertwinesUpTo_invariantCe :
    IntertwinesUpTo S.invariantAction S.invariantAction (degreeCharacter n ℓ 1) S.invariantCe := by
  rintro ⟨s, u⟩ x
  have h : ∀ y : S.InvariantForms,
      (s.2.2 : ℂ) • S.invariantTorusAction s (S.invariantCe y) =
        S.invariantCe (S.invariantTorusAction s y) := fun y => ScalarForms.ext <| by
    rw [map_smul, coeff_invariantTorusAction, coeff_invariantCe, coeff_invariantCe,
      coeff_invariantTorusAction, formsAction_eq_formRep]
    exact (ceOn_formRep (s := ((1 : G), s)) isRationalRep_trivial Finset.univ
      (mem_cochains_of_mem_invariantCochains y.coeff_mem)).symm
  have ht : (s.2.2 : ℂ) ≠ 0 := s.2.2.ne_zero
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [invariantAction_one_right, ← h, smul_smul]
    simp [degreeCharacter, ht]
  · simp only [invariantAction_neg_one, parity_invariantCe, map_neg, ← h, smul_smul]
    simp [degreeCharacter, ht]

variable (S) in
/-- The semilinear operator with the given values on constants. -/
def columnOperator (u : W →ₗ[ℂ] S.InvariantForms ⊗[ℂ] W) :
    Module.End ℂ (S.InvariantForms ⊗[ℂ] W) :=
  S.invariantCe.rTensor W + extend ScalarForms.parity u

/-- The operator is semilinear. -/
theorem columnOperator_smul (u : W →ₗ[ℂ] S.InvariantForms ⊗[ℂ] W) (ω : S.InvariantForms)
    (x : S.InvariantForms ⊗[ℂ] W) :
    S.columnOperator u (ω • x) =
      S.invariantCe ω • x + ScalarForms.parity ω • S.columnOperator u x := by
  simp only [columnOperator, LinearMap.add_apply, extend_smul, smul_add, ← add_assoc]
  congr 1
  induction x with
  | zero => simp
  | tmul α v =>
    simp [smul_tmul', smul_eq_mul, invariantCe_mul, add_tmul]
  | add a b ha hb =>
    simp only [smul_add, map_add, ha, hb]
    abel

/-- Its values on constants. -/
theorem columnOperator_one_tmul (u : W →ₗ[ℂ] S.InvariantForms ⊗[ℂ] W) (v : W) :
    S.columnOperator u ((1 : S.InvariantForms) ⊗ₜ v) = u v := by
  simp [columnOperator, invariantCe_one]

variable (S Z) in
/-- The semilinear operator with the given values on constants, on the forms on `Z`. -/
def locusOperator (u : W →ₗ[ℂ] S.InvariantForms ⊗[ℂ] W) : Module.End ℂ (S.LocusForms Z W) :=
  locusMap (S.columnOperator u) fun _ hx =>
    semilinear_mem_vanishingForms (columnOperator_smul u) hx

variable (u : W →ₗ[ℂ] S.InvariantForms ⊗[ℂ] W)

theorem locusOperator_toLocus (x : S.InvariantForms ⊗[ℂ] W) :
    S.locusOperator Z u (S.toLocus Z W x) = S.toLocus Z W (S.columnOperator u x) :=
  locusMap_mk _ _ x

theorem locusOperator_one_tmul (v : W) :
    S.locusOperator Z u (S.toLocus Z W ((1 : S.InvariantForms) ⊗ₜ v)) =
      S.toLocus Z W (u v) := by
  rw [locusOperator_toLocus, columnOperator_one_tmul]

/-- The operator on the forms on `Z` is semilinear. -/
theorem locusOperator_smul (ω : S.InvariantForms) (y : S.LocusForms Z W) :
    S.locusOperator Z u (ω • y) =
      S.invariantCe ω • y + ScalarForms.parity ω • S.locusOperator Z u y := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z W).mkQ_surjective y
  rw [← map_smul, locusOperator_toLocus, locusOperator_toLocus, columnOperator_smul, map_add,
    map_smul, map_smul]

variable {u}

/-- It squares to a function if it does so on constants. -/
theorem isSemilinearFactor_locusOperator {a : S.leftInvariants}
    (h : ∀ v, S.locusOperator Z u (S.toLocus Z W (u v)) =
      ScalarForms.ofFunction (Root n ℓ) S.leftInvariants a •
        S.toLocus Z W ((1 : S.InvariantForms) ⊗ₜ v)) :
    IsSemilinearFactor ScalarForms.parity S.invariantCe
      (ScalarForms.ofFunction (Root n ℓ) S.leftInvariants a) (S.locusOperator Z u) where
  map_smul := locusOperator_smul u
  sq y := by
    obtain ⟨x, rfl⟩ := (S.vanishingForms Z W).mkQ_surjective y
    induction x with
    | zero => simp
    | add b c hb hc => simp only [map_add, hb, hc, smul_add]
    | tmul ω v =>
      rw [show ω ⊗ₜ[ℂ] v = ω • ((1 : S.InvariantForms) ⊗ₜ[ℂ] v) by
        rw [smul_tmul', smul_eq_mul, mul_one], map_smul, locusOperator_smul, map_add,
        locusOperator_smul, locusOperator_smul, locusOperator_one_tmul, h,
        invariantCe_invariantCe, parity_invariantCe, ScalarForms.parity_parity, zero_smul,
        zero_add, neg_smul, smul_smul, smul_smul, (ScalarForms.commute_ofFunction a ω).eq]
      abel

/-- It has the weight of `t` if it does so on constants. -/
theorem intertwinesUpTo_locusOperator {ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ W}
    (h : ∀ s v, S.locusAction Z ρ s (S.toLocus Z W (u v)) =
      (degreeCharacter n ℓ 1 s : ℂ) • S.toLocus Z W (u (ρ s v))) :
    IntertwinesUpTo (S.locusAction Z ρ) (S.locusAction Z ρ) (degreeCharacter n ℓ 1)
      (S.locusOperator Z u) := fun s y => by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z W).mkQ_surjective y
  induction x with
  | zero => simp
  | add b c hb hc => simp only [map_add, hb, hc, smul_add]
  | tmul ω v =>
    have e : S.locusAction Z ρ s (S.toLocus Z W ((1 : S.InvariantForms) ⊗ₜ v)) =
        S.toLocus Z W ((1 : S.InvariantForms) ⊗ₜ ρ s v) := by
      rw [locusAction_toLocus, tensorAction_tmul, invariantAction_one]
    rw [show ω ⊗ₜ[ℂ] v = ω • ((1 : S.InvariantForms) ⊗ₜ[ℂ] v) by
      rw [smul_tmul', smul_eq_mul, mul_one], map_smul, locusOperator_smul, map_add,
      locusAction_smul, locusAction_smul, locusAction_smul, e, locusOperator_smul,
      locusOperator_one_tmul, locusOperator_one_tmul, h, intertwinesUpTo_invariantCe,
      ← parity_invariantAction, smul_assoc, smul_add]
    congr 1
    exact smul_comm _ _ _

/-- An invariant function fixed on `Z` by the root subgroups is closed on `Z`. -/
theorem invariantCe_ofFunction_smul_eq_zero (a : S.leftInvariants)
    (h : ∀ (r : Root n ℓ) (t : ℂ), ∀ z ∈ Z,
      (a : S.Point → ℂ) ((rootSubgroup (G := G) r t)⁻¹ • z) = (a : S.Point → ℂ) z)
    (y : S.LocusForms Z W) :
    S.invariantCe (ScalarForms.ofFunction (Root n ℓ) S.leftInvariants a) • y = 0 := by
  refine smul_eq_zero_of_vanishes (fun T z hz => ?_) y
  have hm : Forms.single ∅ (a : S.Point → ℂ) ∈ S.cochains ℂ :=
    single_mem_cochains _ (regularMaps_complex.2 a.2.1)
  let Z' := S.closureLocus Z
  have h1 := congrFun (congrFun
    (restrictForm_ce (Z := Z') (isRationalRep_trivial (n := n) (ℓ := ℓ) (R₀ := R₀)) hm) T)
    ⟨z, fun _ _ h0 => h0 z hz⟩
  rw [coeff_invariantCe, ScalarForms.coeff_ofFunction]
  refine h1.trans ?_
  have hr : S.restrictForm Z' (Forms.single ∅ (a : S.Point → ℂ)) =
      Forms.single ∅ fun w : (S.restrictSpace Z').Point => (a : S.Point → ℂ) w.1 := by
    funext U w
    by_cases hU : U = ∅
    · subst hU; simp [restrictForm, Forms.single_apply_self]
    · simp [restrictForm, Forms.single_apply_ne hU]
  have hlie : ∀ r, (S.restrictSpace Z').lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r
      (fun w : (S.restrictSpace Z').Point => (a : S.Point → ℂ) w.1) = 0 := fun r => by
    rw [lie, show (fun t => (S.restrictSpace Z').mapRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)
      (rootSubgroup r t) fun w : (S.restrictSpace Z').Point => (a : S.Point → ℂ) w.1) =
        fun _ w => (a : S.Point → ℂ) w.1 from funext fun t => funext fun w => by
      rw [mapRep_apply, MonoidHom.one_apply, Module.End.one_apply]
      exact sub_eq_zero.1 (w.2 _ (sub_mem (section_mem_of_mem_prodRing (S.regular_smul a.1 a.2.1)
        (rootSubgroup r t)⁻¹) a.2.1) fun v hv => sub_eq_zero.2 (h r t v hv))]
    exact curveDeriv_const _
  rw [hr, BorelSpace.ce, ceOn_single_empty, Finset.sum_eq_zero fun r _ => by
    rw [hlie, show Forms.single (V := ℂ) ∅ (0 : (S.restrictSpace Z').Point → ℂ) = 0 from
      funext fun U => ite_self _]
    exact funext fun U => funext fun w => by simp [Forms.ext]]
  rfl

end MatrixFactorization.BorelSpace
