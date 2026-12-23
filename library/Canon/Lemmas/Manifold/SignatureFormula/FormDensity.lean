/-
The index density of the frame data of forms.
-/
import Canon.Lemmas.Clifford.DimensionFour.FormModel
import Canon.Lemmas.Manifold.SignatureFormula.FormFrame
import Canon.Lemmas.Riemannian.Weitzenbock.CentreFamily

/-!
# The index density of forms

The sum of a wedge and a contraction commutes with Clifford multiplication up to sign.  The twisting
curvature of the frame data of forms is quadratic in these sums, and in dimension four the index
density graded by minus the volume element is a multiple of the wedge square of the curvature.

## Main results

* `Supplements.trace_quadratic_mul`: the trace of the product of two quadratic expressions.
* `Supplements.IsImmersedFrame.twist_eq`: the twisting curvature.
* `Supplements.IsImmersedFrame.frameDensity_eq`: the index density.
-/

open Finset FormCoeff CliffordFour Riemannian.Weitzenbock
open scoped RealInnerProductSpace

noncomputable section

namespace Supplements

section Algebra

variable {n : ℕ}

/-- The sum of a wedge and a contraction. -/
def dualClifford (a : Fin n) : Coeff n →L[ℝ] Coeff n := FormCoeff.wedge a + contraction a

/-- The relations of the sums. -/
theorem dualClifford_mul_add (a b : Fin n) :
    dualClifford a * dualClifford b + dualClifford b * dualClifford a =
      (if a = b then (2 : ℝ) else 0) • (1 : Coeff n →L[ℝ] Coeff n) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := wedge_contraction_add a b v
  have h2 := wedge_contraction_add b a v
  have h3 := wedge_wedge_add a b v
  have h4 := contraction_contraction_add a b v
  have e : (dualClifford a * dualClifford b + dualClifford b * dualClifford a) v =
      (FormCoeff.wedge a (FormCoeff.wedge b v) + FormCoeff.wedge b (FormCoeff.wedge a v)) +
        (contraction a (contraction b v) + contraction b (contraction a v)) +
        (FormCoeff.wedge a (contraction b v) + contraction b (FormCoeff.wedge a v)) +
        (FormCoeff.wedge b (contraction a v) + contraction a (FormCoeff.wedge b v)) := by
    show FormCoeff.wedge a (FormCoeff.wedge b v + contraction b v) +
      contraction a (FormCoeff.wedge b v + contraction b v) +
      (FormCoeff.wedge b (FormCoeff.wedge a v + contraction a v) +
        contraction b (FormCoeff.wedge a v + contraction a v)) = _
    simp only [map_add]
    abel
  rw [e, h1, h2, h3, h4]
  by_cases hab : a = b
  · subst hab
    simp [two_smul]
  · simp [hab, Ne.symm hab]

/-- **A skew derivation** is a quarter of the difference of two quadratic expressions. -/
theorem derivation_eq {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j, A (stdBasis n i) j = -A (stdBasis n j) i) :
    derivation A = (1 / 4 : ℝ) • ∑ k, ∑ l, A (stdBasis n k) l •
      (dualClifford k * dualClifford l - clifford k * clifford l) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h : ∀ k l, (dualClifford k * dualClifford l - clifford k * clifford l) v =
      (2 : ℝ) • FormCoeff.wedge k (contraction l v) -
        (2 : ℝ) • FormCoeff.wedge l (contraction k v) +
        if l = k then (2 : ℝ) • v else 0 := fun k l => by
    have h1 : contraction k (FormCoeff.wedge l v) =
        (if l = k then v else 0) - FormCoeff.wedge l (contraction k v) :=
      eq_sub_of_add_eq' (wedge_contraction_add l k v)
    show FormCoeff.wedge k (FormCoeff.wedge l v + contraction l v) +
      contraction k (FormCoeff.wedge l v + contraction l v) -
      (FormCoeff.wedge k (FormCoeff.wedge l v - contraction l v) -
        contraction k (FormCoeff.wedge l v - contraction l v)) = _
    simp only [map_add, map_sub, h1]
    split_ifs <;> module
  have hd : ∀ k, A (stdBasis n k) k = 0 := fun k => self_eq_neg.1 (hA k k)
  rw [derivation_apply, smul_apply]
  simp only [_root_.sum_apply, smul_apply, h]
  have e : ∑ k, ∑ l, A (stdBasis n k) l • FormCoeff.wedge l (contraction k v) =
      -∑ k, ∑ l, A (stdBasis n k) l • FormCoeff.wedge k (contraction l v) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun l _ => by rw [hA, neg_smul]
  simp only [smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, smul_ite, smul_zero, sum_ite_eq',
    mem_univ, if_true, hd, zero_smul, add_zero, smul_comm _ (2 : ℝ), ← smul_sum, e]
  module

end Algebra

section Trace

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℝ A] {g : ι → A}
  (hg : ∀ a b, g a * g b + g b * g a = (if a = b then (2 : ℝ) else 0) • (1 : A))
  {τ : A →ₗ[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
include hg hτ

omit [Fintype ι] in
/-- The trace of a product of two generators of square one. -/
theorem trace_mul_two (a b : ι) : τ (g a * g b) = (if a = b then 1 else 0) * τ 1 := by
  have h := congrArg τ (hg a b)
  rw [map_add, hτ (g b), map_smul, smul_eq_mul] at h
  split_ifs at h ⊢ <;> linarith

omit [Fintype ι] in
/-- The trace of a product of four generators of square one. -/
theorem trace_mul_four (a b c d : ι) :
    τ (g a * g b * (g c * g d)) = ((if a = b then 1 else 0) * (if c = d then 1 else 0) -
      (if a = c then 1 else 0) * (if b = d then 1 else 0) +
        (if a = d then 1 else 0) * if b = c then 1 else 0) * τ 1 := by
  have h : g a * g b * (g c * g d) + g b * g c * g d * g a =
      (if a = b then (2 : ℝ) else 0) • (g c * g d) - (if a = c then (2 : ℝ) else 0) • (g b * g d) +
        (if a = d then (2 : ℝ) else 0) • (g b * g c) := by
    have e : g a * g b * (g c * g d) + g b * g c * g d * g a =
        (g a * g b + g b * g a) * (g c * g d) - g b * (g a * g c + g c * g a) * g d +
          g b * g c * (g a * g d + g d * g a) := by noncomm_ring
    rw [e, hg, hg, hg]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have h' := congrArg τ h
  rw [map_add, ← mul_assoc, hτ _ (g a), ← mul_assoc, ← mul_assoc] at h'
  simp only [map_add, map_sub, map_smul, smul_eq_mul, trace_mul_two hg hτ] at h'
  rw [← mul_assoc]
  split_ifs at h' ⊢ <;> linarith

/-- **The trace of the product of two skew quadratic expressions.** -/
theorem trace_quadratic_mul {r s : ι → ι → ℝ} (hr : ∀ a b, r a b = -r b a) :
    τ ((∑ a, ∑ b, r a b • (g a * g b)) * ∑ c, ∑ d, s c d • (g c * g d)) =
      (∑ a, ∑ b, r a b * (s b a - s a b)) * τ 1 := by
  rw [sum_mul, map_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul, map_sum, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rcases eq_or_ne a b with rfl | hab
  · simp [self_eq_neg.1 (hr a a)]
  · simp only [mul_sum, map_sum, smul_mul_smul_comm, map_smul, smul_eq_mul, trace_mul_four hg hτ,
      if_neg hab, zero_mul, zero_sub]
    simp only [ite_mul, one_mul, zero_mul, add_mul, neg_mul, mul_add, mul_neg, mul_ite, mul_zero,
      sum_add_distrib, sum_neg_distrib, sum_ite_eq, mem_univ, if_true, sum_ite_irrel,
      sum_const_zero]
    ring

end Trace

/-- The volume element of four generators has square one. -/
theorem volume_mul_self {A : Type*} [Ring A] [Algebra ℝ A] {γ : Fin 4 → A}
    (hγ : IsCliffordFamily γ) : volume γ * volume γ = 1 := by
  have h : ∀ {a b : Fin 4}, b < a → ∀ z, γ a * (γ b * z) = -(γ b * (γ a * z)) :=
    fun hab z => by rw [← mul_assoc, hγ.anticomm hab.ne', neg_mul, mul_assoc]
  simp (discharger := decide) [volume, mul_assoc, h, hγ.sq]

namespace IsImmersedFrame

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The twisting curvature of forms** is quadratic in the sums of wedges and contractions. -/
theorem twist_eq {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → F}
    {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (h : IsImmersedFrame φ P U)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) (a b : Fin n) :
    (formFrame φ P U).twist a b z = (-(1 / 4) : ℝ) • ∑ c, ∑ d,
      (formFrame φ P U).riemann a b c d z • (dualClifford c * dualClifford d) := by
  have hs : ∀ i j, frameCurvature φ P a b z (stdBasis n i) j =
      -frameCurvature φ P a b z (stdBasis n j) i := fun i j => by
    rw [← h.riemann_eq hz, ← h.riemann_eq hz, h.isDiracFrame.riemann_swap_right hz]
  rw [DiracFrame.twist, h.spinCurvature_eq hz, derivation_eq hs]
  simp only [← h.riemann_eq hz, smul_sub, sum_sub_distrib]
  show _ - (1 / 4 : ℝ) • ∑ c, ∑ d, (formFrame φ P U).riemann a b c d z •
    (FormCoeff.clifford c * FormCoeff.clifford d) = _
  module

variable {φ : EuclideanSpace ℝ (Fin 4) → F}
  {P : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {U : Set (EuclideanSpace ℝ (Fin 4))} (h : IsImmersedFrame φ P U)
include h

/-- **The index density of forms** is the wedge square of the curvature divided by `48 π²`. -/
theorem frameDensity_eq {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ U) :
    frameDensity (-volume FormCoeff.clifford) FormCoeff.clifford (formFrame φ P U) z =
      (48 * Real.pi ^ 2)⁻¹ *
        curvatureWedge fun a b c d => (formFrame φ P U).riemann a b c d z := by
  have hv := volume_mul_self (isClifford_clifford (n := 4)).isCliffordFamily
  set τ : (Coeff 4 →L[ℝ] Coeff 4) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ (Coeff 4)).comp (ContinuousLinearMap.coeLM ℝ) with hτ
  have hτc : ∀ x y, τ (x * y) = τ (y * x) := fun x y =>
    LinearMap.trace_mul_comm ℝ (x : Coeff 4 →ₗ[ℝ] Coeff 4) (y : Coeff 4 →ₗ[ℝ] Coeff 4)
  have hτ1 : τ 1 = 16 := by
    refine (LinearMap.trace_one ℝ (Coeff 4)).trans ?_
    simp
  have hstr : ∀ X, opSupertrace (-volume FormCoeff.clifford) (volume FormCoeff.clifford * X) =
      -(2⁻¹ * τ X) := fun X => by
    rw [opSupertrace_apply, neg_mul, ← mul_assoc, hv, one_mul]
    show 2⁻¹ * τ (-X) = _
    rw [map_neg, mul_neg]
  set R := fun a b c d => (formFrame φ P U).riemann a b c d z with hR
  have h34 : ∀ a b c d, R a b c d = -R a b d c := h.isDiracFrame.riemann_swap_right hz
  have hpair : ∀ a b c d, R a b c d = R c d a b := pair_symm R
    (fun a b c d => IsDiracFrame.riemann_swap_left a b c d z) h34
    (h.isDiracFrame.bianchi hz)
  have hK : ∀ a b c d, τ ((formFrame φ P U).twist a b z * (formFrame φ P U).twist c d z) =
      -2 * ∑ k, ∑ l, R k l a b * R k l c d := fun a b c d => by
    have e : ∀ k l, R a b k l * (R c d l k - R c d k l) = -2 * (R k l a b * R k l c d) :=
      fun k l => by rw [h34 c d l k, hpair a b k l, hpair c d k l]; ring
    rw [h.twist_eq hz, h.twist_eq hz, smul_mul_smul_comm, map_smul, smul_eq_mul,
      show τ _ = _ from trace_quadratic_mul dualClifford_mul_add hτc (s := R c d) (h34 a b), hτ1]
    simp only [e, ← mul_sum]
    ring
  have hw : τ (wedge (fun a b => (formFrame φ P U).twist a b z)
      fun a b => (formFrame φ P U).twist a b z) = -2 * curvatureWedge R := by
    simp only [CliffordFour.wedge, map_add, map_sub, hK, curvatureWedge]
    simp only [← mul_sub, ← mul_add, ← sum_sub_distrib, ← sum_add_distrib]
  have h1 := hstr 1
  rw [mul_one, hτ1] at h1
  rw [frameDensity, hstr, hw, h1]
  ring

end IsImmersedFrame

end Supplements
