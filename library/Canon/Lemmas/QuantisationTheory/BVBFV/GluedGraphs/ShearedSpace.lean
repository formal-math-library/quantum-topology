/-
A space of residual fields from two families of forms with a differential and a propagator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossPeriods
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Representatives
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Representatives
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Products
import Canon.Lemmas.FieldTheoryResults.BVBFV.TangentialPeriods

/-!
# Sheared spaces of residual fields

Two families of forms with the differential of a complex and a form on pairs whose derivative is
their kernel need not be dual: their pairing is `1 + A`.  By Stokes' theorem on `M × M` the classes
of the combinations are all classes and `A` maps cycles to boundaries, if `A` has square zero and
products zero with the differential.  So the family of the `A`-fields sheared by `A` is dual to
the other, and the two kernels differ by the derivative of a smooth form with the conditions.

## Main definitions

* `QuantisationTheory.BVBFV.combination`: the form of coefficients in a family.
* `QuantisationTheory.BVBFV.pairingShear`: the pairing of two families less one.
* `QuantisationTheory.BVBFV.IsPropagatedComplex`: the hypotheses.
* `QuantisationTheory.BVBFV.IsPropagatedComplex.shearedSpace`: the space.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology Classical
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV AcyclicPair

variable {n : ℕ} {P : PolarisedManifold n} {R : Type} [Fintype R] {deg : R → ℕ}

section Combination

variable {s : Set P.N} (ζ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s (deg r))

/-- The form of degree `q` with given coefficients in a family. -/
def combination (q : ℕ) :
    (R → ℝ) →ₗ[ℝ] relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q :=
  ∑ r, (LinearMap.proj r).smulRight
    ⟨degreeCast q (ζ r).1, degreeCast_mem_relativeForms q (ζ r)⟩

/-- The values of a combination. -/
theorem combination_apply (q : ℕ) (a : R → ℝ) (x : P.M)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (combination ζ q a).1 x w = ∑ r, a r * wedgeValue [⟨deg r, (ζ r).1 x⟩] w := by
  show evaluation x w (combination ζ q a) = _
  simp only [combination, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.coe_proj, Function.eval, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ => congrArg (a r * ·) (degreeCast_apply (ζ r).1 x w)

/-- **The derivative of a combination** in a family with the differential `D`. -/
theorem extDeriv_combination {D : R → R → ℝ}
    (hd : ∀ r x (w : Fin (deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (ζ r).1 x w =
        ∑ t, D r t * wedgeValue [⟨deg t, (ζ t).1 x⟩] w)
    {q : ℕ} {a : R → ℝ} (ha : ∀ r, deg r ≠ q → a r = 0) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (combination ζ q a).1 =
      (combination ζ (q + 1) fun t => ∑ r, a r * D r t).1 := by
  let T : R → relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q := fun r =>
    ⟨degreeCast q (ζ r).1, degreeCast_mem_relativeForms q (ζ r)⟩
  have hT : combination ζ q a = ∑ r, a r • T r := by
    simp [combination, T]
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hlin : Manifold.extDeriv (𝓡∂ (n + 1)) (combination ζ q a).1 x w =
      ∑ r, a r * Manifold.extDeriv (𝓡∂ (n + 1)) (T r).1 x w := by
    show formEval x w (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q
      (combination ζ q a)) = _
    simp only [hT, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun r _ => rfl
  refine hlin.trans (Eq.trans ?_ (combination_apply ζ (q + 1) _ x w).symm)
  refine Eq.trans ?_ (Eq.trans Finset.sum_comm
    (Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm))
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : deg r = q
  · subst hr
    simp only [T, degreeCast_self]
    rw [hd r x w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  · simp [ha r hr]

omit [Fintype R] in
/-- Two relative forms with the same values are equal. -/
theorem relativeForms_ext_apply {q : ℕ}
    {η η' : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q}
    (h : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))), η.1 x w = η'.1 x w) : η = η' :=
  Subtype.ext (funext fun x => ContinuousAlternatingMap.ext (h x))

end Combination

section Integrals

variable {i j : ℕ}

omit [Fintype R] in
/-- Reading in the complementary degree does not change the integral. -/
theorem wedgeIntegral_degreeCast {p : ℕ} (hij : i + j = n + 1)
    (θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ)
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) :
    P.wedgeIntegral θ (degreeCast j η) = P.wedgeIntegral θ η := by
  by_cases hp : p = j
  · subst hp
    rw [degreeCast_self]
  · rw [degreeCast_of_ne hp, P.wedgeIntegral_eq_zero_right θ rfl,
      P.wedgeIntegral_eq_zero_of_ne (by omega)]

/-- **The integral against a combination.** -/
theorem wedgeIntegral_combination (hij : i + j = n + 1)
    (θ : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart i)
    (χ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (deg r)) (a : R → ℝ) :
    P.wedgeIntegral θ.1 (combination χ j a).1 = ∑ r, a r * P.wedgeIntegral θ.1 (χ r).1 := by
  show integralForm j i θ (combination χ j a) = _
  simp only [combination, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.coe_proj, Function.eval, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ => congrArg (a r * ·) (wedgeIntegral_degreeCast hij _ _)

omit [Fintype R] in
/-- An external product of two smooth forms pairs with that of two forms of complementary degrees
to the product of the two integrals, up to a sign. -/
theorem pairing_castForm_externalWedge_smooth {p q : ℕ} (hpq : p + q = n + 1) (hij : i + j = n + 1)
    {a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a)
    {b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hb : IsSmoothForm (𝓡∂ (n + 1)) b)
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ)
    {φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : IsSmoothForm (𝓡∂ (n + 1)) φ) :
    pairing (P.orientation.prod P.orientation) (castForm hpq (externalWedge a b))
        (externalWedge θ φ) =
      (-1 : ℝ) ^ (i * (n + 1)) * (P.wedgeIntegral θ a * P.wedgeIntegral b φ) := by
  rw [show pairing (P.orientation.prod P.orientation) (castForm hpq (externalWedge a b))
      (externalWedge θ φ) = pairing (P.orientation.prod P.orientation)
        (externalWedge a b) (externalWedge θ φ) by
    rw [pairing, wedgeForms_castForm_left, integral_castForm]; rfl]
  by_cases hp : p = j
  · rw [pairing_externalWedge _ _ (by simp; omega) (by simp; omega)
      ((WedgeAlgebra.isSmoothForm_wedgeForms ha hθ).continuousInCharts)
      ((WedgeAlgebra.isSmoothForm_wedgeForms hb hφ).continuousInCharts)]
    have hsgn : pairing P.orientation a θ = (-1 : ℝ) ^ (p * i) * P.wedgeIntegral θ a := by
      rw [PolarisedManifold.wedgeIntegral, pairing, wedgeForms_comm,
        integral_smul_form _ _ _ (by simp; omega), integral_castForm]
    rw [hsgn, show i * (n + 1) = q * i + p * i by rw [← hpq]; ring, pow_add]
    show _ * (_ * pairing P.orientation b φ) = _ * (_ * pairing P.orientation b φ)
    ring
  · rw [pairing_externalWedge_eq_zero _ _ (by simp; omega) (by simp; omega),
      P.wedgeIntegral_eq_zero_of_ne (show p + i ≠ n + 1 by omega) θ a, zero_mul, mul_zero]

end Integrals

section Kernel

variable (χ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (deg r))
  (ψ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - deg r))

/-- The kernel of two families. -/
abbrev familyKernel : P.PairForm (n + 1) :=
  productSum (fun r => (-1 : ℝ) ^ (n + (n + 1) * deg r)) χ ψ (n + 1)

/-- **The kernel of two families with one differential is closed.** -/
theorem extDeriv_familyKernel {D : R → R → ℝ} (hD : ∀ r t, deg t ≠ deg r + 1 → D r t = 0)
    (hle : ∀ r, deg r ≤ n + 1)
    (hχ : ∀ r x (w : Fin (deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (χ r).1 x w =
        ∑ t, D r t * wedgeValue [⟨deg t, (χ t).1 x⟩] w)
    (hψ : ∀ t x (w : Fin (n + 1 - deg t + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (ψ t).1 x w =
        ∑ r, (-1) ^ (n + 1 + deg r) * D r t * wedgeValue [⟨n + 1 - deg r, (ψ r).1 x⟩] w) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (familyKernel χ ψ) = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext fun w => (extDeriv_productSum _ _ _ _ x w).trans ?_
  have hl : ∀ r, crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) (χ r).1 x.1) ((ψ r).1 x.2) w =
      ∑ t, D r t * crossValue ((χ t).1 x.1) ((ψ r).1 x.2) w := fun r => by
    have e : Manifold.extDeriv (𝓡∂ (n + 1)) (χ r).1 =
        ∑ t, D r t • degreeCast (deg r + 1) (χ t).1 :=
      funext fun y => ContinuousAlternatingMap.ext fun v => by
        refine (hχ r y v).trans (Eq.trans ?_ (map_sum (formEval y v) _ _).symm)
        exact Finset.sum_congr rfl fun t _ => (congrArg (_ * ·) (degreeCast_apply _ y v)).symm
    rw [e]
    exact crossValue_sum_degreeCast_left _ (fun t => (χ t).1)
      (fun t ht => Or.inr (not_imp_comm.1 (hD r t) ht)) _ _ w
  have hr : ∀ r, crossValue ((χ r).1 x.1) (Manifold.extDeriv (𝓡∂ (n + 1)) (ψ r).1 x.2) w =
      ∑ t, (-1) ^ (n + 1 + deg t) * D t r * crossValue ((χ r).1 x.1) ((ψ t).1 x.2) w := fun r => by
    have e : Manifold.extDeriv (𝓡∂ (n + 1)) (ψ r).1 =
        ∑ t, ((-1 : ℝ) ^ (n + 1 + deg t) * D t r) • degreeCast (n + 1 - deg r + 1) (ψ t).1 :=
      funext fun y => ContinuousAlternatingMap.ext fun v => by
        refine (hψ r y v).trans (Eq.trans ?_ (map_sum (formEval y v) _ _).symm)
        exact Finset.sum_congr rfl fun t _ => (congrArg (_ * ·) (degreeCast_apply _ y v)).symm
    rw [e]
    refine crossValue_sum_degreeCast_right _ (fun t => (ψ t).1) (fun t ht => Or.inr ?_) _ _ w
    have h := not_imp_comm.1 (hD t r) (right_ne_zero_of_mul ht)
    have := hle r
    omega
  simp only [hl, hr, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun r t => (-1 : ℝ) ^ (n + (n + 1) * deg r) * ((-1) ^ deg r *
    ((-1) ^ (n + 1 + deg t) * D t r * _))), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases h : D r t = 0
  · rw [h]; ring
  have e : (-1 : ℝ) ^ (n + (n + 1) * deg t) * ((-1) ^ deg t * (-1) ^ (n + 1 + deg r)) =
      -(-1) ^ (n + (n + 1) * deg r) := by
    rw [not_imp_comm.1 (hD r t) h, ← pow_add, ← pow_add,
      show n + (n + 1) * (deg r + 1) + (deg r + 1 + (n + 1 + deg r)) =
        n + (n + 1) * deg r + 1 + 2 * (n + 1 + deg r) by ring, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one, pow_succ, mul_neg_one]
  linear_combination (D r t * crossValue ((χ t).1 x.1) ((ψ r).1 x.2) w) * e

/-- **The periods of the kernel of two families.** -/
theorem pairing_familyKernel (hle : ∀ r, deg r ≤ n + 1) {i j : ℕ} (hij : i + j = n + 1)
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ)
    {φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : IsSmoothForm (𝓡∂ (n + 1)) φ) :
    pairing (P.orientation.prod P.orientation) (familyKernel χ ψ) (externalWedge θ φ) =
      -∑ r, P.wedgeIntegral θ (χ r).1 * P.wedgeIntegral (ψ r).1 φ := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hdim : n + 1 + (i + j) = finrank ℝ
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_prod, finrank_euclideanSpace_fin]; omega
  have hW : externalWedge θ φ ∈ compactFormsIn
      (unrestricted (I := II) (M := P.M × P.M)) univ (i + j) :=
    ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted (isSmoothForm_externalWedge hθ hφ) univ, univ,
      isCompact_univ, subset_rfl, fun z hz => absurd (mem_univ z) hz⟩
  let T : R → P.PairForm (n + 1) := fun r => if h : deg r + (n + 1 - deg r) = n + 1 then
    ((-1 : ℝ) ^ (n + (n + 1) * deg r)) • castForm h (externalWedge (χ r).1 (ψ r).1) else 0
  have hT : ∀ r, T r ∈ smoothFormsOn (unrestricted (I := II) (M := P.M × P.M)) univ (n + 1) :=
    fun r => by
    simp only [T]
    split
    next h =>
      exact IsSmoothForm.mem_smoothFormsOn_unrestricted (FieldTheoryResults.BV.isSmoothForm_of_mem_pairForms
        (Submodule.smul_mem _ _ (FieldTheoryResults.BV.externalWedge_mem_pairForms h _ _))) univ
    next => exact Submodule.zero_mem _
  have hsum : ∀ t : Finset R, pairing (P.orientation.prod P.orientation) (∑ r ∈ t, T r)
      (externalWedge θ φ) =
        ∑ r ∈ t, pairing (P.orientation.prod P.orientation) (T r) (externalWedge θ φ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul ℝ (0 : P.PairForm (n + 1)),
        pairing_smul_left _ hdim, zero_smul]
    | insert r t hr ih =>
      rw [Finset.sum_insert hr, Finset.sum_insert hr, pairing_add_left (P₁ := unrestricted)
        (P₂ := unrestricted) _ hdim isOpen_univ (hT r) (Submodule.sum_mem _ fun r _ => hT r) hW,
        ih]
  rw [show familyKernel χ ψ = ∑ r, T r from rfl, hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : deg r + (n + 1 - deg r) = n + 1 := by have := hle r; omega
  simp only [T, dif_pos h]
  rw [pairing_smul_left _ hdim,
    pairing_castForm_externalWedge_smooth h hij (χ r).2.1 (ψ r).2.1 hθ hφ, smul_eq_mul]
  by_cases hr : deg r = j
  swap
  · rw [P.wedgeIntegral_eq_zero_of_ne (show deg r + i ≠ n + 1 by omega)]
    ring
  have hsign : (-1 : ℝ) ^ (n + (n + 1) * deg r + i * (n + 1)) = -1 := by
    rw [hr, mul_comm i, add_assoc, ← mul_add, Nat.add_comm j i, hij]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Odd.neg_one_pow ⟨2 * m * m + 3 * m, by ring⟩
    · exact Odd.neg_one_pow ⟨2 * (m + 1) * (m + 1) + m, by ring⟩
  rw [← mul_assoc, ← pow_add, hsign, neg_one_mul]

/-- The pairing of two families less one. -/
def pairingShear (r s : R) : ℝ :=
  P.wedgeIntegral (ψ r).1 (χ s).1 - if r = s then 1 else 0

/-- The `A`-family sheared by the pairing less one. -/
def shearedFamily (s : R) : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (deg s) :=
  χ s - combination χ (deg s) fun u => pairingShear χ ψ u s

/-- Two families with the differential `D`, a form on pairs with the conditions of a propagator
whose derivative is their kernel, and a pairing less one of square zero whose products with the
differential vanish. -/
structure IsPropagatedComplex (D : R → R → ℝ) (η : P.PairForm n) : Prop where
  /-- The degrees are at most the dimension. -/
  deg_le : ∀ r, deg r ≤ n + 1
  /-- The differential raises the degree by one. -/
  differential_eq_zero : ∀ r t, deg t ≠ deg r + 1 → D r t = 0
  /-- It is that of the first family. -/
  extDeriv_fst : ∀ r x (w : Fin (deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
    Manifold.extDeriv (𝓡∂ (n + 1)) (χ r).1 x w =
      ∑ t, D r t * wedgeValue [⟨deg t, (χ t).1 x⟩] w
  /-- Its transpose is that of the second. -/
  extDeriv_snd : ∀ t x (w : Fin (n + 1 - deg t + 1) → EuclideanSpace ℝ (Fin (n + 1))),
    Manifold.extDeriv (𝓡∂ (n + 1)) (ψ t).1 x w =
      ∑ r, (-1) ^ (n + 1 + deg r) * D r t * wedgeValue [⟨n + 1 - deg r, (ψ r).1 x⟩] w
  /-- The shear has square zero. -/
  shear_shear : ∀ r t, ∑ s, pairingShear χ ψ r s * pairingShear χ ψ s t = 0
  /-- The differential after the shear vanishes. -/
  shear_differential : ∀ s t, ∑ r, pairingShear χ ψ r s * D r t = 0
  /-- The shear after the differential vanishes. -/
  differential_shear : ∀ r s, ∑ t, D s t * pairingShear χ ψ r t = 0
  /-- The form on pairs is smooth on two points. -/
  smooth_propagator : IsSmoothOnTwoPoints P η
  /-- It vanishes with the first point on `∂₁M`. -/
  propagator_aPart : ∀ z ∈ P.aPart, ∀ y : P.M, P.incl z ≠ y →
    ∀ (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
      η (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0
  /-- It vanishes with the second point on `∂₂M`. -/
  propagator_bPart : ∀ z ∈ P.bPart, ∀ x : P.M, x ≠ P.incl z →
    ∀ (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
      η (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0
  /-- Its derivative is the kernel of the families. -/
  extDeriv_propagator : ∀ x : P.M × P.M, x.1 ≠ x.2 →
    ∀ w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η x w =
        ∑ r, (-1) ^ (n + (n + 1) * deg r) * crossValue ((χ r).1 x.1) ((ψ r).1 x.2) w
  /-- It is normalised on small spheres. -/
  propagator_sphere : ∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y →
    Tendsto (fun r => chartSign P y *
      Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
        (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
      (𝓝[>] 0) (𝓝 1)

variable {χ ψ} {D : R → R → ℝ} {η : P.PairForm n} (h : IsPropagatedComplex χ ψ D η)
include h

omit [Fintype R] h in
/-- A pairing less one keeps the degree. -/
theorem pairingShear_eq_zero (hle : ∀ r, deg r ≤ n + 1) {r s : R} (hrs : deg r ≠ deg s) :
    pairingShear χ ψ r s = 0 := by
  have := hle r
  rw [pairingShear, P.wedgeIntegral_eq_zero_of_ne (by omega),
    if_neg fun e => hrs (congrArg deg e), sub_zero]

/-- **Integrals against the derivative of a form are its integrals after the differential.** -/
theorem IsPropagatedComplex.wedgeIntegral_extDeriv_eq {j : ℕ}
    (ν : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart j) (r : R) :
    P.wedgeIntegral (ψ r).1 (Manifold.extDeriv (𝓡∂ (n + 1)) ν.1) =
      ∑ t, P.wedgeIntegral (ψ t).1 ν.1 * D t r := by
  have hr := h.deg_le r
  by_cases hj : deg r = j + 1
  swap
  · rw [P.wedgeIntegral_eq_zero_of_ne (by omega)]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    by_cases ht : deg r = deg t + 1
    · have := h.deg_le t
      rw [P.wedgeIntegral_eq_zero_of_ne (by omega), zero_mul]
    · rw [h.differential_eq_zero t r ht, mul_zero]
  have he : Manifold.extDeriv (𝓡∂ (n + 1)) (ψ r).1 =
      (combination ψ (n + 1 - deg r + 1) fun t => (-1) ^ (n + 1 + deg t) * D t r).1 :=
    funext fun x => ContinuousAlternatingMap.ext fun w =>
      (h.extDeriv_snd r x w).trans (combination_apply ψ _ _ x w).symm
  have hs := wedgeIntegral_extDeriv (show n + 1 - deg r + j = n by omega) (ψ r) ν
  rw [he] at hs
  have hl : P.wedgeIntegral (combination ψ (n + 1 - deg r + 1)
      fun t => (-1 : ℝ) ^ (n + 1 + deg t) * D t r).1 ν.1 =
      ∑ t, (-1 : ℝ) ^ (n + 1 + deg t) * D t r * P.wedgeIntegral (ψ t).1 ν.1 := by
    show integralForm j _ (combination ψ _ _) ν = _
    simp only [combination, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
      LinearMap.coe_proj, Function.eval, map_sum, map_smul, smul_eq_mul, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : n + 1 - deg t = n + 1 - deg r + 1
    · refine congrArg ((-1 : ℝ) ^ (n + 1 + deg t) * D t r * ·) ?_
      show P.wedgeIntegral (degreeCast _ (ψ t).1) ν.1 = _
      rw [degreeCast, dif_pos ht, wedgeIntegral_castForm_left]
    · rw [h.differential_eq_zero t r (by have := h.deg_le t; omega)]
      ring
  rw [hl] at hs
  calc _ = -((-1 : ℝ) ^ (n + 1 - deg r)) *
        ∑ t, (-1 : ℝ) ^ (n + 1 + deg t) * D t r * P.wedgeIntegral (ψ t).1 ν.1 := by
        rw [hs, neg_mul_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
          one_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : deg r = deg t + 1
      · have e : -((-1 : ℝ) ^ (n + 1 - deg r)) * (-1) ^ (n + 1 + deg t) = 1 := by
          rw [neg_mul, ← pow_add, Odd.neg_one_pow ⟨n - deg t + deg t, by omega⟩, neg_neg]
        linear_combination (D t r * P.wedgeIntegral (ψ t).1 ν.1) * e
      · rw [h.differential_eq_zero t r ht]
        ring

/-- The integrals of a closed form against the second family are a cycle. -/
theorem IsPropagatedComplex.sum_wedgeIntegral_mul {j : ℕ} (α : P.closedA j) (r : R) :
    ∑ t, P.wedgeIntegral (ψ t).1 α.1.1 * D t r = 0 := by
  rw [← h.wedgeIntegral_extDeriv_eq α.1 r, P.extDeriv_eq_zero α,
    P.wedgeIntegral_eq_zero_right _ rfl]

/-- The conditions of the propagator on pull-backs. -/
theorem IsPropagatedComplex.vanishesOnParts : VanishesOnParts P univ η := by
  refine ⟨fun z hz y hne _ => ?_, fun z hz y hne _ => ?_⟩
  · ext v
    rw [pullback_apply, mfderiv_prodMap (P.smooth_incl.mdifferentiableAt (by simp))
      mdifferentiableAt_id, mfderiv_id]
    exact h.propagator_aPart z hz y hne (fun i => (v i).1) fun i => (v i).2
  · ext v
    rw [pullback_apply, mfderiv_prodMap mdifferentiableAt_id
      (P.smooth_incl.mdifferentiableAt (by simp)), mfderiv_id]
    exact h.propagator_bPart z hz y hne (fun i => (v i).2) fun i => (v i).1

/-- **The periods in integrals against the families.** -/
theorem IsPropagatedComplex.sum_wedgeIntegral {i j : ℕ} (hij : i + j = n + 1)
    (θ : P.closedB i) (hθ0 : ∀ z ∈ P.incl '' P.bPart, ∀ᶠ y in 𝓝 z, θ.1.1 y = 0)
    (φ : P.closedA j) (hφ0 : ∀ z ∈ P.incl '' P.aPart, ∀ᶠ y in 𝓝 z, φ.1.1 y = 0) :
    ∑ r, P.wedgeIntegral θ.1.1 (χ r).1 * P.wedgeIntegral (ψ r).1 φ.1.1 =
      P.wedgeIntegral θ.1.1 φ.1.1 := by
  have hp := pairing_parametrix_of_vanishesOnParts h.smooth_propagator h.vanishesOnParts
    h.propagator_sphere (D := familyKernel χ ψ) (isSmoothForm_productSum _ _ _ _)
    (extDeriv_familyKernel χ ψ h.differential_eq_zero h.deg_le h.extDeriv_fst h.extDeriv_snd)
    (fun p hp => ContinuousAlternatingMap.ext fun w =>
      (h.extDeriv_propagator p hp w).trans (productSum_apply _ _ _ _ p w).symm)
    hij θ.1.2.1 (P.extDeriv_eq_zero θ) hθ0 φ.1.2.1 (P.extDeriv_eq_zero φ) hφ0
  rw [pairing_familyKernel χ ψ h.deg_le hij θ.1.2.1 φ.1.2.1] at hp
  exact neg_injective hp

/-- The integrals of cohomologous forms differ by a boundary. -/
theorem IsPropagatedComplex.exists_boundary_of_classA_eq {q : ℕ} (α α' : P.closedA q)
    (hcl : P.classA q α = P.classA q α') :
    ∃ c : R → ℝ, ∀ r, P.wedgeIntegral (ψ r).1 α.1.1 - P.wedgeIntegral (ψ r).1 α'.1.1 =
      ∑ t, c t * D t r := by
  have hex : α.1.1 - α'.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q :=
    (Submodule.Quotient.mk_eq_zero _ (x := α - α')).1
      ((map_sub (P.classA q) α α').trans (sub_eq_zero.2 hcl))
  have hsub : ∀ r, P.wedgeIntegral (ψ r).1 α.1.1 - P.wedgeIntegral (ψ r).1 α'.1.1 =
      P.wedgeIntegral (ψ r).1 (α.1.1 - α'.1.1) :=
    fun r => (map_sub (integralForm q (n + 1 - deg r) (ψ r)) α.1 α'.1).symm
  cases q with
  | zero =>
    refine ⟨0, fun r => ?_⟩
    rw [hsub, P.wedgeIntegral_eq_zero_right _ ((Submodule.mem_bot ℝ).1 hex)]
    simp
  | succ m =>
    obtain ⟨ν, hν⟩ := hex
    exact ⟨_, fun r => (hsub r).trans ((congrArg (P.wedgeIntegral (ψ r).1) hν.symm).trans
      (h.wedgeIntegral_extDeriv_eq ν r))⟩

/-- The integrals of a combination of the first family are its coefficients and their shear. -/
theorem IsPropagatedComplex.wedgeIntegral_combination_fst {q : ℕ} {a : R → ℝ}
    (ha : ∀ r, deg r ≠ q → a r = 0) (u : R) :
    P.wedgeIntegral (ψ u).1 (combination χ q a).1 - a u =
      ∑ r, pairingShear χ ψ u r * a r := by
  by_cases hu : deg u = q
  · rw [wedgeIntegral_combination (by have := h.deg_le u; omega)]
    simp only [pairingShear, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact congrArg (· - _) (Finset.sum_congr rfl fun r _ => mul_comm _ _)
  · rw [P.wedgeIntegral_eq_zero_of_ne (by have := h.deg_le u; omega), ha u hu, sub_zero]
    refine (Finset.sum_eq_zero fun r _ => ?_).symm
    by_cases hr : deg r = q
    · rw [pairingShear_eq_zero h.deg_le (by omega), zero_mul]
    · rw [ha r hr, mul_zero]

/-- A closed form zero near `∂₁M` has the class of the combination with its integrals. -/
theorem IsPropagatedComplex.classA_eq_of_combination {q : ℕ} (φ β : P.closedA q)
    (hφ0 : ∀ z ∈ P.incl '' P.aPart, ∀ᶠ y in 𝓝 z, φ.1.1 y = 0)
    (hβ : β.1 = combination χ q fun r => P.wedgeIntegral (ψ r).1 φ.1.1) :
    P.classA q β = P.classA q φ := by
  by_cases hq : q ≤ n + 1
  swap
  · have hz : ∀ (α : P.closedA q) (y : P.M), α.1.1 y = 0 := fun α y =>
      form_eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin (n + 1)))
        (by rw [finrank_euclideanSpace_fin]; omega) (α.1.1 y)
    exact congrArg _ (Subtype.ext (Subtype.ext (funext fun y => (hz β y).trans (hz φ y).symm)))
  refine sub_eq_zero.1 ((map_sub (P.classA q) β φ).symm.trans ?_)
  refine P.eq_zero_of_wedgeIntegral_left (show n + 1 - q + q = n + 1 by omega) _ fun γ => ?_
  obtain ⟨repB, hB, hB0⟩ :=
    PolarisedManifold.exists_representatives P P.isClopen_aPart.compl (n + 1 - q)
  let θ : P.closedB (n + 1 - q) := repB (P.classB _ γ)
  obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing q (n + 1 - q)
  refine ((hΦ γ (β - φ)).symm.trans ((congrArg (fun y => Φ y (P.classA q (β - φ)))
    (hB (P.classB _ γ)).symm).trans (hΦ θ (β - φ)))).trans ?_
  refine (map_sub (integralForm q (n + 1 - q) θ.1) β.1 φ.1).trans (sub_eq_zero.2 ?_)
  rw [hβ]
  refine (wedgeIntegral_combination (by omega) θ.1 χ _).trans ?_
  exact (Finset.sum_congr rfl fun r _ => mul_comm _ _).trans
    (h.sum_wedgeIntegral (by omega) θ (hB0 _) φ hφ0)

/-- The combination with the integrals of a closed form is closed. -/
theorem IsPropagatedComplex.combination_mem_ker {q : ℕ} (φ : P.closedA q) :
    combination χ q (fun r => P.wedgeIntegral (ψ r).1 φ.1.1) ∈
      LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q) := by
  refine LinearMap.mem_ker.2 ((extDeriv_combination χ h.extDeriv_fst fun r hr =>
    P.wedgeIntegral_eq_zero_of_ne (by have := h.deg_le r; omega) _ _).trans ?_)
  rw [show (fun t => ∑ r, P.wedgeIntegral (ψ r).1 φ.1.1 * D r t) = 0 from
    funext fun t => h.sum_wedgeIntegral_mul φ t, map_zero]
  rfl

/-- **Every class is that of the combination with its integrals**, and the shear of these
integrals is a boundary. -/
theorem IsPropagatedComplex.exists_combination (q : ℕ) (x : P.cohomologyA q) :
    ∃ (φ : P.closedA q) (β : P.closedA q) (c : R → ℝ),
      P.classA q φ = x ∧ P.classA q β = x ∧
      β.1 = combination χ q (fun r => P.wedgeIntegral (ψ r).1 φ.1.1) ∧
      ∀ u, ∑ r, pairingShear χ ψ u r * P.wedgeIntegral (ψ r).1 φ.1.1 = ∑ t, c t * D t u := by
  obtain ⟨repA, hA, hA0⟩ := PolarisedManifold.exists_representatives P P.isClopen_aPart q
  have hcl := h.classA_eq_of_combination (repA x) ⟨_, h.combination_mem_ker (repA x)⟩ (hA0 x) rfl
  obtain ⟨c, hc⟩ := h.exists_boundary_of_classA_eq ⟨_, h.combination_mem_ker (repA x)⟩ (repA x) hcl
  exact ⟨repA x, ⟨_, h.combination_mem_ker (repA x)⟩, c, hA x, hcl.trans (hA x), rfl,
    fun u => (h.wedgeIntegral_combination_fst (fun r hr =>
      P.wedgeIntegral_eq_zero_of_ne (by have := h.deg_le r; omega) _ _) u).symm.trans (hc u)⟩

/-- A boundary combination integrates to zero against closed forms. -/
theorem IsPropagatedComplex.sum_boundary_mul_wedgeIntegral {i : ℕ} (θ : P.closedB i) (c : R → ℝ) :
    ∑ u, (∑ t, c t * D t u) * P.wedgeIntegral θ.1.1 (χ u).1 = 0 := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hθc : ∑ u, D t u * P.wedgeIntegral θ.1.1 (χ u).1 = 0 := by
    by_cases hi : i + (deg t + 1) = n + 1
    · have hd : Manifold.extDeriv (𝓡∂ (n + 1)) (χ t).1 =
          (combination χ (deg t + 1) (D t)).1 := funext fun x =>
        ContinuousAlternatingMap.ext fun w =>
          (h.extDeriv_fst t x w).trans (combination_apply χ _ _ x w).symm
      rw [← wedgeIntegral_combination hi θ.1 χ (D t), ← hd]
      exact wedgeIntegral_exact_right hi θ.1 (P.extDeriv_eq_zero θ) ⟨χ t, rfl⟩
    · refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : deg u = deg t + 1
      · rw [P.wedgeIntegral_eq_zero_of_ne (show deg u + i ≠ n + 1 by omega), mul_zero]
      · rw [h.differential_eq_zero t u hu, zero_mul]
  rw [← mul_zero (c t), ← hθc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => mul_assoc _ _ _

/-- A boundary combination is exact. -/
theorem IsPropagatedComplex.combination_boundary_mem (q : ℕ) (c : R → ℝ) :
    (combination χ q fun u => ∑ t, c t * D t u).1 ∈
      relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q := by
  cases q with
  | zero =>
    refine (Submodule.mem_bot ℝ).2 ?_
    refine congrArg Subtype.val (relativeForms_ext_apply (η' := 0) fun x w => ?_)
    refine (combination_apply χ _ _ x w).trans (Finset.sum_eq_zero fun u _ => ?_)
    by_cases hu : deg u = 0
    · rw [Finset.sum_eq_zero fun t _ => by
        rw [h.differential_eq_zero t u (by omega), mul_zero], zero_mul]
    · exact mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne hu _ w)
  | succ m =>
    refine ⟨combination χ m (fun t => if deg t = m then c t else 0), ?_⟩
    refine (extDeriv_combination χ h.extDeriv_fst fun t ht => if_neg ht).trans
      (congrArg Subtype.val (relativeForms_ext_apply fun x w => ?_))
    refine (combination_apply χ _ _ x w).trans
      (Eq.trans ?_ (combination_apply χ _ _ x w).symm)
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : deg u = m + 1
    · refine congrArg (· * _) (Finset.sum_congr rfl fun t _ => ?_)
      by_cases ht : deg t = m
      · rw [if_pos ht]
      · rw [h.differential_eq_zero t u (by omega), mul_zero, mul_zero]
    · exact (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne hu _ w)).trans
        (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne hu _ w)).symm

omit h in
/-- The sheared family in values, read in any name of its degree. -/
theorem wedgeValue_shearedFamily (s : R) {q : ℕ} (hq : deg s = q) (x : P.M)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [⟨deg s, (shearedFamily χ ψ s).1 x⟩] w = wedgeValue [⟨deg s, (χ s).1 x⟩] w -
      ∑ u, pairingShear χ ψ u s * wedgeValue [⟨deg u, (χ u).1 x⟩] w := by
  subst hq
  exact (wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1))) _ w).trans
    (congrArg₂ (· - ·)
      (wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1))) _ w).symm
      (combination_apply χ _ (fun u => pairingShear χ ψ u s) x w))

/-- The sheared family has the same differential. -/
theorem IsPropagatedComplex.extDeriv_shearedFamily (s : R) (x : P.M)
    (w : Fin (deg s + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (shearedFamily χ ψ s).1 x w =
      ∑ t, D s t * wedgeValue [⟨deg t, (shearedFamily χ ψ t).1 x⟩] w := by
  have hlin : Manifold.extDeriv (𝓡∂ (n + 1)) (shearedFamily χ ψ s).1 x w =
      Manifold.extDeriv (𝓡∂ (n + 1)) (χ s).1 x w -
        Manifold.extDeriv (𝓡∂ (n + 1))
          (combination χ (deg s) fun u => pairingShear χ ψ u s).1 x w :=
    congrArg (formEval x w) (map_sub (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl
      P.aPart (deg s)) (χ s) _)
  rw [hlin, extDeriv_combination χ h.extDeriv_fst fun u hu => pairingShear_eq_zero h.deg_le hu,
    show (fun t => ∑ r, pairingShear χ ψ r s * D r t) = 0 from
      funext fun t => h.shear_differential s t, map_zero]
  show Manifold.extDeriv (𝓡∂ (n + 1)) (χ s).1 x w - 0 = _
  rw [sub_zero, h.extDeriv_fst s x w]
  refine Eq.trans (b := ∑ t, D s t * (wedgeValue [⟨deg t, (χ t).1 x⟩] w -
    ∑ u, pairingShear χ ψ u t * wedgeValue [⟨deg u, (χ u).1 x⟩] w)) ?_
    (Finset.sum_congr rfl fun t _ => ?_)
  · simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, ← mul_assoc]
    rw [Finset.sum_comm (f := fun t u => D s t * pairingShear χ ψ u t *
        wedgeValue [⟨deg u, (χ u).1 x⟩] w)]
    simp only [← Finset.sum_mul, h.differential_shear, zero_mul, Finset.sum_const_zero, sub_zero]
  by_cases hst : D s t = 0
  · rw [hst, zero_mul, zero_mul]
  refine congrArg (D s t * ·) ?_
  exact (wedgeValue_shearedFamily t (not_imp_comm.1 (h.differential_eq_zero s t) hst) x w).symm

/-- The integrals against the sheared family are those of dual families. -/
theorem IsPropagatedComplex.wedgeIntegral_shearedFamily (r s : R) :
    P.wedgeIntegral (ψ r).1 (shearedFamily χ ψ s).1 = if r = s then 1 else 0 := by
  by_cases hrs : deg r = deg s
  swap
  · rw [P.wedgeIntegral_eq_zero_of_ne (by have := h.deg_le r; omega),
      if_neg fun e => hrs (congrArg deg e)]
  refine (map_sub (integralForm (deg s) (n + 1 - deg r) (ψ r)) (χ s) _).trans ?_
  show P.wedgeIntegral (ψ r).1 (χ s).1 -
    P.wedgeIntegral (ψ r).1 (combination χ (deg s) fun u => pairingShear χ ψ u s).1 = _
  rw [wedgeIntegral_combination (by have := h.deg_le r; omega)]
  have e : ∀ u, P.wedgeIntegral (ψ r).1 (χ u).1 =
      pairingShear χ ψ r u + if r = u then 1 else 0 := fun u => by simp [pairingShear]
  simp only [e, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [Finset.sum_congr rfl fun u _ => mul_comm _ _, h.shear_shear]
  ring

omit h in
/-- A combination of the sheared family. -/
theorem combination_shearedFamily {q : ℕ} {a : R → ℝ}
    (ha : ∀ r, deg r ≠ q → a r = 0) :
    combination (shearedFamily χ ψ) q a =
      combination χ q a - combination χ q fun u => ∑ r, pairingShear χ ψ u r * a r := by
  refine relativeForms_ext_apply fun x w => ?_
  show _ = (combination χ q a).1 x w - (combination χ q _).1 x w
  simp only [combination_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun u r => pairingShear χ ψ u r * a r * _), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : deg r = q
  swap
  · simp [ha r hr]
  rw [wedgeValue_shearedFamily r hr x w, mul_sub, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun u _ => by ring)

/-- Shearing does not change the periods on closed forms. -/
theorem IsPropagatedComplex.sum_sub_shearedFamily {i j : ℕ} (θ : P.closedB i) (φ : P.closedA j) :
    ∑ r, (P.wedgeIntegral θ.1.1 (shearedFamily χ ψ r).1 * P.wedgeIntegral (ψ r).1 φ.1.1 -
      P.wedgeIntegral θ.1.1 (χ r).1 * P.wedgeIntegral (ψ r).1 φ.1.1) = 0 := by
  obtain ⟨φ₀, β, c, hφ₀, -, -, hc⟩ := h.exists_combination j (P.classA j φ)
  obtain ⟨c', hc'⟩ := h.exists_boundary_of_classA_eq φ φ₀ hφ₀.symm
  have hA : ∀ u, ∑ r, pairingShear χ ψ u r * P.wedgeIntegral (ψ r).1 φ.1.1 =
      ∑ t, c t * D t u := fun u => by
    rw [← hc u, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [← mul_sub, hc', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← mul_zero (c' t), ← h.differential_shear u t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hshear : ∀ r, P.wedgeIntegral θ.1.1 (shearedFamily χ ψ r).1 =
      P.wedgeIntegral θ.1.1 (χ r).1 -
        ∑ u, pairingShear χ ψ u r * P.wedgeIntegral θ.1.1 (χ u).1 := fun r => by
    by_cases hr : i + deg r = n + 1
    · exact (map_sub (integralForm (deg r) i θ.1) (χ r) _).trans
        (congrArg (P.wedgeIntegral θ.1.1 (χ r).1 - ·) (wedgeIntegral_combination hr θ.1 χ _))
    · rw [P.wedgeIntegral_eq_zero_of_ne (show deg r + i ≠ n + 1 by omega),
        P.wedgeIntegral_eq_zero_of_ne (show deg r + i ≠ n + 1 by omega), zero_sub, zero_eq_neg]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : deg u = deg r
      · rw [P.wedgeIntegral_eq_zero_of_ne (show deg u + i ≠ n + 1 by omega), mul_zero]
      · rw [pairingShear_eq_zero h.deg_le hu, zero_mul]
  calc _ = -∑ r, ∑ u, pairingShear χ ψ u r * P.wedgeIntegral (ψ r).1 φ.1.1 *
          P.wedgeIntegral θ.1.1 (χ u).1 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hshear r, sub_mul, Finset.sum_mul, sub_sub_cancel_left]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun u _ => by ring)
    _ = -∑ u, (∑ t, c t * D t u) * P.wedgeIntegral θ.1.1 (χ u).1 := by
        rw [Finset.sum_comm]
        simp only [← hA, Finset.sum_mul]
    _ = 0 := by rw [h.sum_boundary_mul_wedgeIntegral θ c, neg_zero]

/-- Every class is that of a cycle of the sheared family. -/
theorem IsPropagatedComplex.exists_cycle_shearedFamily (q : ℕ) (α : P.closedA q) :
    ∃ a : R → ℝ, (∀ r, deg r ≠ q → a r = 0) ∧ (∀ s, ∑ r, a r * D r s = 0) ∧
      ∃ β : P.closedA q, P.classA q β = P.classA q α ∧
        ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
          β.1.1 x w = ∑ r, a r * wedgeValue [⟨deg r, (shearedFamily χ ψ r).1 x⟩] w := by
  obtain ⟨φ, β, c, -, hβ, hval, hc⟩ := h.exists_combination q (P.classA q α)
  set v : R → ℝ := fun r => P.wedgeIntegral (ψ r).1 φ.1.1
  have hv : ∀ r, deg r ≠ q → v r = 0 := fun r hr =>
    P.wedgeIntegral_eq_zero_of_ne (by have := h.deg_le r; omega) _ _
  refine ⟨v, hv, fun s => h.sum_wedgeIntegral_mul φ s, ⟨combination (shearedFamily χ ψ) q v,
    LinearMap.mem_ker.2 ?_⟩, ?_, fun x w => combination_apply _ q v x w⟩
  · show Manifold.extDeriv (𝓡∂ (n + 1)) (combination (shearedFamily χ ψ) q v).1 = 0
    rw [extDeriv_combination _ h.extDeriv_shearedFamily hv,
      show (fun t => ∑ r, v r * D r t) = 0 from funext fun t => h.sum_wedgeIntegral_mul φ t,
      map_zero]
    rfl
  · rw [← hβ, ← sub_eq_zero, ← map_sub]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    show (combination (shearedFamily χ ψ) q v).1 - β.1.1 ∈
      relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q
    rw [show combination (shearedFamily χ ψ) q v =
        β.1 - combination χ q fun u => ∑ t, c t * D t u by
      rw [combination_shearedFamily hv, hval, funext hc]]
    show β.1.1 - (combination χ q fun u => ∑ t, c t * D t u).1 - β.1.1 ∈
      relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q
    rw [sub_sub_cancel_left]
    exact neg_mem (h.combination_boundary_mem q c)

/-- A cycle of the sheared family with exact form is a boundary. -/
theorem IsPropagatedComplex.exists_primitive_shearedFamily (q : ℕ) (a : R → ℝ) (β : P.closedA q)
    (ha : ∀ r, deg r ≠ q → a r = 0)
    (hval : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β.1.1 x w = ∑ r, a r * wedgeValue [⟨deg r, (shearedFamily χ ψ r).1 x⟩] w)
    (hzero : P.classA q β = 0) : ∃ c : R → ℝ, ∀ s, ∑ r, c r * D r s = a s := by
  have hβ : β.1 = combination (shearedFamily χ ψ) q a :=
    relativeForms_ext_apply fun x w => (hval x w).trans (combination_apply _ q a x w).symm
  obtain ⟨c, hc⟩ := h.exists_boundary_of_classA_eq β 0 (hzero.trans (map_zero _).symm)
  refine ⟨c, fun s => (hc s).symm.trans ?_⟩
  rw [show ((0 : P.closedA q)).1.1 = 0 from rfl, P.wedgeIntegral_eq_zero_right _ rfl, sub_zero, hβ]
  by_cases hs : deg s = q
  · rw [wedgeIntegral_combination (by have := h.deg_le s; omega)]
    simp only [h.wedgeIntegral_shearedFamily, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · rw [P.wedgeIntegral_eq_zero_of_ne (by have := h.deg_le s; omega), ha s hs]

/-- A smooth form with the conditions whose derivative takes the kernel to that of other families
with the same periods. -/
theorem IsPropagatedComplex.exists_kernelChange {R' : Type} [Fintype R'] {deg' : R' → ℕ}
    {χ' : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (deg' r)}
    {ψ' : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - deg' r)}
    (hle : ∀ r, deg' r ≤ n + 1)
    (hd : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (familyKernel χ' ψ') = 0)
    (hper : ∀ (i j : ℕ) (θ : P.closedB i) (φ : P.closedA j),
      ∑ r, P.wedgeIntegral θ.1.1 (χ r).1 * P.wedgeIntegral (ψ r).1 φ.1.1 =
        ∑ r, P.wedgeIntegral θ.1.1 (χ' r).1 * P.wedgeIntegral (ψ' r).1 φ.1.1) :
    ∃ γ : P.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ =
        familyKernel χ ψ - familyKernel χ' ψ' ∧
      (∀ z ∈ P.aPart, ∀ (y : P.M) (u : Fin n → TangentSpace (𝓡 n) z)
        (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
        γ (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0) ∧
      ∀ z ∈ P.bPart, ∀ (x : P.M) (u : Fin n → TangentSpace (𝓡 n) z)
        (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
        γ (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0 := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set K := familyKernel χ ψ
  set K' := familyKernel χ' ψ'
  have hKd : Manifold.extDeriv II K = 0 :=
    extDeriv_familyKernel χ ψ h.differential_eq_zero h.deg_le h.extDeriv_fst h.extDeriv_snd
  have hmem := fun {k : ℕ} {A : P.PairForm k} (hA : IsSmoothForm II A) =>
    IsSmoothForm.mem_smoothFormsOn_unrestricted hA (univ : Set (P.M × P.M))
  have hKs : IsSmoothForm II K := isSmoothForm_productSum _ _ _ _
  have hKs' : IsSmoothForm II K' := isSmoothForm_productSum _ _ _ _
  exact P.exists_extDeriv_eq_of_pairing_eq_zero (χ := K - K')
    ((smoothForms II (P.M × P.M) (n + 1)).sub_mem hKs hKs')
    (funext fun z => by
      rw [extDeriv_sub_apply (P := unrestricted) (hmem hKs) (hmem hKs') (mem_univ z), hKd, hd,
        sub_self, Pi.zero_apply])
    (fun z => ((Submodule.sub_mem _ (productSum_mem _ _ _ _) (productSum_mem _ _ _ _) :
      K - K' ∈ FieldTheoryResults.BV.pairForms P (n + 1)) z (mem_univ z)).2)
    fun i j hij θ hθ hθd hθ0 φ hφ hφd hφ0 => by
      have hdim : n + 1 + (i + j) = finrank ℝ
          (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) := by
        rw [finrank_prod, finrank_euclideanSpace_fin]; omega
      refine (pairing_sub_left (P₁ := unrestricted) (P₂ := unrestricted) _ hdim isOpen_univ
        (hmem hKs) (hmem hKs') ⟨hmem (isSmoothForm_externalWedge hθ hφ), univ, isCompact_univ,
          subset_rfl, fun z hz => absurd (mem_univ z) hz⟩).trans ?_
      rw [pairing_familyKernel χ ψ h.deg_le (by omega) hθ hφ,
        pairing_familyKernel χ' ψ' hle (by omega) hθ hφ, neg_sub_neg, sub_eq_zero]
      obtain ⟨θ', rfl⟩ := P.exists_closed_of_eq_zero (s := P.bPart) hθ hθd fun x hx =>
        (hθ0 x hx).self_of_nhds
      obtain ⟨φ', rfl⟩ := P.exists_closed_of_eq_zero (s := P.aPart) hφ hφd fun x hx =>
        (hφ0 x hx).self_of_nhds
      exact (hper i j θ' φ').symm

/-- **The derivative of the propagator less such a form** is the other kernel. -/
theorem IsPropagatedComplex.extDeriv_sub_kernelChange {γ : P.PairForm n} {K : P.PairForm (n + 1)}
    (hγ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (hd : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ = familyKernel χ ψ - K)
    {x : P.M × P.M} (hx : x.1 ≠ x.2) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (η - γ) x = K x := by
  have hoff : η ∈ smoothFormsOn (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) unrestricted
      {q : P.M × P.M | q.1 ≠ q.2} n :=
    fun q hq => ⟨h.smooth_propagator.contDiffWithinAt q hq, trivial⟩
  have hη : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η x = familyKernel χ ψ x :=
    ContinuousAlternatingMap.ext fun w =>
      (h.extDeriv_propagator x hx w).trans (productSum_apply _ _ _ _ x w).symm
  rw [extDeriv_sub_apply (P := unrestricted) hoff
    (IsSmoothForm.mem_smoothFormsOn_unrestricted hγ _) hx, hd, hη, Pi.sub_apply, sub_sub_cancel]

/-- A smooth form with the conditions whose derivative is the change of the kernel. -/
theorem IsPropagatedComplex.exists_propagatorShift :
    ∃ γ : P.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ =
        familyKernel χ ψ - familyKernel (shearedFamily χ ψ) ψ ∧
      (∀ z ∈ P.aPart, ∀ (y : P.M) (u : Fin n → TangentSpace (𝓡 n) z)
        (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
        γ (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0) ∧
      ∀ z ∈ P.bPart, ∀ (x : P.M) (u : Fin n → TangentSpace (𝓡 n) z)
        (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
        γ (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0 :=
  h.exists_kernelChange h.deg_le (extDeriv_familyKernel _ ψ h.differential_eq_zero h.deg_le
    h.extDeriv_shearedFamily h.extDeriv_snd) fun _ _ θ φ =>
      (sub_eq_zero.1 ((Finset.sum_sub_distrib _ _).symm.trans (h.sum_sub_shearedFamily θ φ))).symm

/-- The change of the propagator. -/
def IsPropagatedComplex.propagatorShift : P.PairForm n :=
  h.exists_propagatorShift.choose

/-- **The space of residual fields** of the sheared families. -/
@[reducible]
def IsPropagatedComplex.shearedSpace : ResidualSpace P where
  Res := R
  deg := deg
  deg_le := h.deg_le
  chi := shearedFamily χ ψ
  chiDual := ψ
  duality r s _ := ⟨fun e => (h.wedgeIntegral_shearedFamily r s).trans (if_pos e),
    fun e => (h.wedgeIntegral_shearedFamily r s).trans (if_neg e)⟩
  differential := D
  differential_eq_zero := h.differential_eq_zero
  extDeriv_chi := h.extDeriv_shearedFamily
  extDeriv_chiDual := h.extDeriv_snd
  exists_cycle := h.exists_cycle_shearedFamily
  exists_primitive := h.exists_primitive_shearedFamily
  propagator := η - h.propagatorShift
  smooth_propagator := h.smooth_propagator.sub
    (isSmoothOnTwoPoints_of_isSmoothForm h.exists_propagatorShift.choose_spec.1)
  propagator_aPart z hz y hne u w :=
    (congrArg₂ (· - ·) (h.propagator_aPart z hz y hne u w)
      (h.exists_propagatorShift.choose_spec.2.2.1 z hz y u w)).trans (sub_zero _)
  propagator_bPart z hz x hne u w :=
    (congrArg₂ (· - ·) (h.propagator_bPart z hz x hne u w)
      (h.exists_propagatorShift.choose_spec.2.2.2 z hz x u w)).trans (sub_zero _)
  extDeriv_propagator x hx w :=
    (DFunLike.congr_fun (h.extDeriv_sub_kernelChange h.exists_propagatorShift.choose_spec.1
      h.exists_propagatorShift.choose_spec.2.1 hx) w).trans (productSum_apply _ _ _ _ x w)
  propagator_sphere y hy := tendsto_integral_spherePair_sub h.smooth_propagator
    h.exists_propagatorShift.choose_spec.1 hy (h.propagator_sphere y hy)

end Kernel

end QuantisationTheory.BVBFV

end
