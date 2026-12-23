/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CasimirContraction
import Canon.Lemmas.OblomkovRozansky.RootModule
import Canon.Lemmas.OblomkovRozansky.WeightedCechContraction

/-!
# Finiteness through the Casimir operator of one copy

Let the operators of a module with roots extend for one copy to matrix units that are linear over
the functions of a cover and have the weights of the torus.  The Casimir operator is then
homotopic on forms to a triangular operator, so the homology is finite-dimensional once, on the
weights of the cochains, a polynomial in the Casimir operator that is `1` modulo the polynomial of
the weight maps into the image of a module with finite-dimensional homology.

## Main definitions

* `MatrixFactorization.RootOperators.IsTorusMatrixUnit`: such matrix units.

## Main results

* `MatrixFactorization.RootModule.finiteDimensional_homology_of_casimir`.
-/

noncomputable section

open OblomkovRozansky LocalizedCech

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {ι : Type}

namespace RootOperators

/-- Matrix units for the roots of the copy `b`, linear over the functions of the cover and of the
weights of the torus. -/
structure IsTorusMatrixUnit (M : RootOperators S) (φ : S.CoverFamily ι) (b : Fin ℓ)
    (E : Fin n → Fin n → Module.End ℂ M.carrier) : Prop where
  toIsMatrixUnitAction : IsMatrixUnitAction M.operator b E
  map_smul : ∀ i j p m, E i j (φ.evalRing p • m) = φ.evalRing p • E i j m
  map_action : ∀ i j (x : ScaledTorus n ℓ × ℤˣ) m,
    E i j (M.action x m) = ((x.1.1 b j * (x.1.1 b i)⁻¹ : ℂˣ) : ℂ) • M.action x (E i j m)

variable {M : RootOperators S} {φ : S.CoverFamily ι} {b : Fin ℓ}
  {E : Fin n → Fin n → Module.End ℂ M.carrier}

namespace IsTorusMatrixUnit

variable (hE : M.IsTorusMatrixUnit φ b E)
include hE

theorem casimirOperator_smul (p : MvPolynomial ι ℂ) (m : M.carrier) :
    casimirOperator E (φ.evalRing p • m) = φ.evalRing p • casimirOperator E m := by
  simp only [casimirOperator, LinearMap.sum_apply, Module.End.mul_apply, hE.map_smul,
    Finset.smul_sum]

theorem casimirOperator_action (x : ScaledTorus n ℓ × ℤˣ) (m : M.carrier) :
    casimirOperator E (M.action x m) = M.action x (casimirOperator E m) := by
  simp only [casimirOperator, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hE.map_action, LinearMap.map_smul, hE.map_action, smul_smul, ← Units.val_mul,
    show x.1.1 b i * (x.1.1 b j)⁻¹ * (x.1.1 b j * (x.1.1 b i)⁻¹) = 1 by group, Units.val_one,
    one_smul]

theorem contractForms_lowerRoot_smul (p : MvPolynomial ι ℂ) (m : Finset (Root n ℓ) → M.carrier) :
    contractForms (lowerRoot E b) (φ.evalRing p • m) =
      φ.evalRing p • contractForms (lowerRoot E b) m := by
  have hC : ∀ a w, lowerRoot E b a (φ.evalRing p • w) = φ.evalRing p • lowerRoot E b a w :=
    fun a w => by
      unfold lowerRoot
      split_ifs
      · rw [hE.map_smul]
      · simp
  simp only [contractForms, LinearMap.sum_apply, Finset.smul_sum, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun a _ => funext fun T => ?_
  show lowerRoot E b a (formsInt a (φ.evalRing p • m) T) =
    φ.evalRing p • lowerRoot E b a (formsInt a m T)
  rw [← hC]
  refine congrArg _ ?_
  show (if a ∈ T then 0 else _ • (φ.evalRing p • m (insert a T))) =
    φ.evalRing p • (if a ∈ T then 0 else _ • m (insert a T))
  split_ifs
  · rw [smul_zero]
  · rw [smul_comm]

theorem contractForms_lowerRoot_action (x : FormsTorus n ℓ)
    (m : Finset (Root n ℓ) → M.carrier) :
    (formsDegree n ℓ x : ℂ) • contractForms (lowerRoot E b) (M.formsAction x m) =
      M.formsAction x (contractForms (lowerRoot E b) m) := by
  simp only [contractForms, LinearMap.sum_apply, Module.End.mul_apply, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => funext fun T => ?_
  show (formsDegree n ℓ x : ℂ) • lowerRoot E b a (formsInt a (M.formsAction x m) T) =
    (formWeight T x : ℂ) • M.action x.1 (lowerRoot E b a (formsInt a m T))
  rw [formsInt_formsAction, Units.smul_def, Pi.smul_apply, _root_.map_smul, formsAction_apply,
    _root_.map_smul, smul_smul, smul_smul]
  unfold lowerRoot
  split_ifs with ha
  · rw [hE.map_action, smul_smul]
    congr 1
    have h : rootScale a x.1.1 = x.1.1.1 b a.col * (x.1.1.1 b a.row)⁻¹ := by
      rw [← ha]; rfl
    rw [show x.1.1.1 b a.row * (x.1.1.1 b a.col)⁻¹ = (rootScale a x.1.1)⁻¹ by rw [h]; group,
      ← rootScale_mul_inv_generatorWeight a x]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · simp

end IsTorusMatrixUnit

end RootOperators

namespace RootModule

variable [LinearOrder ι] (M : RootModule S) {φ : S.CoverFamily ι} {b : Fin ℓ}
  {E : Fin n → Fin n → Module.End ℂ M.carrier}

/-- Polynomials in operators that agree agree. -/
theorem aeval_apply_eq_of_forall_eq {R W : Type*} [CommRing R] [Algebra ℂ R] [AddCommGroup W]
    [Module ℂ W] [Module R W] [IsScalarTower ℂ R W]
    {f : Module.End R W} {g : Module.End ℂ W} (h : ∀ x, f x = g x) (Q : Polynomial ℂ) (x : W) :
    Polynomial.aeval f Q x = Polynomial.aeval g Q x := by
  induction Q using Polynomial.induction_on generalizing x with
  | C c => simp [Algebra.algebraMap_eq_smul_one]
  | add P Q hP hQ => simp [hP, hQ]
  | monomial i c ih =>
    rw [pow_succ', mul_left_comm]
    simp only [map_mul _ Polynomial.X, Polynomial.aeval_X, Module.End.mul_apply, ih, h]

/-- **Finiteness through the Casimir operator.** -/
theorem finiteDimensional_homology_of_casimir
    (hE : M.toRootOperators.IsTorusMatrixUnit φ b E) (I : Finset ι)
    (c : FormsTorus n ℓ →* ℂˣ) (μ : Fin n → ℂ)
    (hμ : ∀ J ∈ cover I, ∀ k (m : Finset (Root n ℓ) → M.carrier),
      m ∈ (M.formsModule φ).weightSpace (c * formsDegree n ℓ ^ J.card *
        WeightedModule.weightProd φ.formsCharacter J ^ k) → m ∈ weightForms E b μ)
    {K : WeightedModule φ.formsCharacter (formsDegree n ℓ)}
    (Ψ : K.carrier →ₗ[MvPolynomial ι ℂ] (M.formsModule φ).carrier) (hΨ : Function.Injective Ψ)
    (hΨa : ∀ s m, (M.formsModule φ).action s (Ψ m) = Ψ (K.action s m))
    (hΨd : ∀ m, Ψ (K.differential m) = (M.formsModule φ).differential (Ψ m))
    (hK : FiniteDimensional ℂ (K.Homology I c))
    (hred : ∀ s : Finset (Finset (Root n ℓ) → M.carrier),
      (∀ m ∈ s, ∃ J ∈ cover I, ∃ k, m ∈ (M.formsModule φ).weightSpace (c *
        formsDegree n ℓ ^ J.card * WeightedModule.weightProd φ.formsCharacter J ^ k)) →
      ∃ Q : Polynomial ℂ, casimirPolynomial b μ ∣ 1 - Q ∧ ∀ m ∈ s,
        (fun T => Polynomial.aeval (casimirOperator E) Q (m T)) ∈ Set.range Ψ) :
    FiniteDimensional ℂ ((M.formsModule φ).Homology I c) := by
  let N := M.formsModule φ
  have : IsScalarTower ℂ (MvPolynomial ι ℂ) N.carrier := N.scalarTower
  let A : Module.End (MvPolynomial ι ℂ) N.carrier :=
    { toFun := formsMap (Root n ℓ) (casimirOperator E)
      map_add' := map_add _
      map_smul' := fun p m => funext fun T => hE.casimirOperator_smul p (m T) }
  let C : Module.End (MvPolynomial ι ℂ) N.carrier :=
    { toFun := contractForms (lowerRoot E b)
      map_add' := map_add _
      map_smul' := fun p m => hE.contractForms_lowerRoot_smul p m }
  let h : Module.End (MvPolynomial ι ℂ) N.carrier := C + C
  let d := N.differential
  let B : Module.End (MvPolynomial ι ℂ) N.carrier := A - (d * h + h * d)
  have hdd : d * d = 0 := M.formsModule_differential_mul_self φ
  have hAd : A * d = d * A := LinearMap.ext fun m => funext fun T =>
    rootDifferential_map (L := M.operator) (L' := M.operator) (casimirOperator E)
      (fun a w => LinearMap.congr_fun
        (commute_casimirOperator_operator hE.toIsMatrixUnitAction a).eq w) m T
  have hBd : B * d = d * B := by
    simp only [B, sub_mul, mul_sub, add_mul, mul_add, mul_assoc, hdd, mul_zero, ← mul_assoc d d,
      zero_mul, hAd, add_zero, zero_add]
  have hAa : ∀ x m, N.action x (A m) = A (N.action x m) := fun x m => funext fun T => by
    show (formWeight T x : ℂ) • M.action x.1 (casimirOperator E (m T)) =
      casimirOperator E ((formWeight T x : ℂ) • M.action x.1 (m T))
    rw [map_smul, hE.casimirOperator_action]
  have hha : ∀ x m, (formsDegree n ℓ x : ℂ) • h (N.action x m) = N.action x (h m) := fun x m => by
    have hC : (formsDegree n ℓ x : ℂ) • C (N.action x m) = N.action x (C m) :=
      hE.contractForms_lowerRoot_action x m
    simp only [h, LinearMap.add_apply, smul_add, map_add, hC]
  have hdha : ∀ x m, N.action x ((d * h + h * d) m) = (d * h + h * d) (N.action x m) :=
      fun x m => by
    have hne : (formsDegree n ℓ x : ℂ) ≠ 0 := Units.ne_zero _
    refine smul_right_injective _ hne ?_
    show (formsDegree n ℓ x : ℂ) • _ = (formsDegree n ℓ x : ℂ) • _
    simp only [LinearMap.add_apply, Module.End.mul_apply, map_add, smul_add]
    congr 1
    · rw [← LinearMap.map_smul_of_tower d, hha, N.differential_action]
    · rw [N.differential_action, LinearMap.map_smul_of_tower h, hha]
  have hBa : ∀ x m, N.action x (B m) = B (N.action x m) := fun x m => by
    simp only [B, LinearMap.sub_apply, map_sub, hAa, hdha]
  have hB : ∀ m, B m = casimirTriangular E M.operator b m := fun m => by
    show A m - (d (C m + C m) + (C (d m) + C (d m))) = _
    simp only [casimirTriangular, map_add]
    refine congrArg₂ (· - ·) rfl ?_
    show d (C m) + d (C m) + (C (d m) + C (d m)) = (2 : ℂ) • (d (C m) + C (d m))
    rw [two_smul]
    abel
  refine WeightedModule.finiteDimensional_homology_of_contraction A B h hAd hBd
    (sub_add_cancel A _).symm hAa hBa hha Ψ hΨ hΨa hΨd hK fun s hs => ?_
  obtain ⟨Q, ⟨R, hR⟩, hQ⟩ := hred s hs
  refine ⟨Q, fun m hm => ⟨?_, ?_⟩⟩
  · obtain ⟨z, hz⟩ := hQ m hm
    refine ⟨z, hz.trans ?_⟩
    rw [aeval_apply_eq_of_forall_eq (R := MvPolynomial ι ℂ) (W := N.carrier) (f := A)
      (g := show Module.End ℂ N.carrier from formsMap (Root n ℓ) (casimirOperator E))
      (fun _ => rfl) Q m]
    show _ = (Polynomial.aeval (formsMap (Root n ℓ) (casimirOperator E)) Q :
      Module.End ℂ (Finset (Root n ℓ) → M.carrier)) m
    rw [Polynomial.aeval_algHom_apply]
    rfl
  · obtain ⟨J, hJ, k, hk⟩ := hs m hm
    have h0 : Polynomial.aeval B (casimirPolynomial b μ) m = 0 := by
      rw [aeval_apply_eq_of_forall_eq (R := MvPolynomial ι ℂ) (W := N.carrier)
        (g := show Module.End ℂ N.carrier from casimirTriangular E M.operator b) hB]
      exact aeval_casimirTriangular_eq_zero hE.toIsMatrixUnitAction (hμ J hJ k m hk)
    rw [show Q = 1 - R * casimirPolynomial b μ by linear_combination -hR, map_sub, map_one,
      map_mul, LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply, h0, map_zero,
      sub_zero]

end RootModule

end MatrixFactorization
