import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.UnitInterval

/-!
# The covering of the space of cubics with distinct roots

The map `(u, v) ↦ (a, b)` sending two roots `u`, `v` of a cubic `x³ + a x + b` (whose third root
is `-u-v`) to its coefficients is a covering map over the set of cubics with distinct roots.
Going once around the discriminant permutes the roots, which makes this six-fold covering a
convenient detector of non-commuting loops.
-/

open Topology Filter Set unitInterval

namespace CubicCovering

/-- The coefficients `(a, b)` of the cubic `x³ + a x + b` with roots `u`, `v`, `-u-v`. -/
def coeffMap (p : ℂ × ℂ) : ℂ × ℂ :=
  (-(p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2), p.1 * p.2 * (p.1 + p.2))

/-- The pairs `(a, b)` for which `x³ + a x + b` has three distinct roots. -/
def base : Set (ℂ × ℂ) := {q | 4 * q.1 ^ 3 + 27 * q.2 ^ 2 ≠ 0}

/-- The discriminant of the cubic in terms of two of its roots. -/
theorem discr_coeffMap (p : ℂ × ℂ) :
    4 * (coeffMap p).1 ^ 3 + 27 * (coeffMap p).2 ^ 2 =
      -((p.1 - p.2) * (2 * p.1 + p.2) * (p.1 + 2 * p.2)) ^ 2 := by
  simp only [coeffMap]
  ring

/-- The coefficient map is continuous. -/
theorem continuous_coeffMap : Continuous coeffMap := by
  unfold coeffMap
  fun_prop

/-- The coefficient map is continuously differentiable. -/
theorem contDiff_coeffMap : ContDiff ℂ 1 coeffMap := by
  unfold coeffMap
  fun_prop

/-- The first coordinate of a point is a root of the cubic it is sent to. -/
theorem root_fst (p : ℂ × ℂ) : p.1 ^ 3 + (coeffMap p).1 * p.1 + (coeffMap p).2 = 0 := by
  simp only [coeffMap]; ring

/-- The second coordinate of a point is a root of the cubic it is sent to. -/
theorem root_snd (p : ℂ × ℂ) : p.2 ^ 3 + (coeffMap p).1 * p.2 + (coeffMap p).2 = 0 := by
  simp only [coeffMap]; ring

/-- A root of `x³ + a x + b` has norm at most `1 + ‖a‖ + ‖b‖`. -/
theorem norm_root_le {a b x : ℂ} (h : x ^ 3 + a * x + b = 0) : ‖x‖ ≤ 1 + ‖a‖ + ‖b‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hx1 : 1 < ‖x‖ := (le_add_of_le_of_nonneg (le_add_of_nonneg_right ha) hb).trans_lt hlt
  have h3 : x ^ 3 = -(a * x + b) := by linear_combination h
  have h4 : ‖x‖ ^ 3 ≤ ‖a‖ * ‖x‖ + ‖b‖ := by
    calc ‖x‖ ^ 3 = ‖x ^ 3‖ := (norm_pow x 3).symm
      _ = ‖a * x + b‖ := by rw [h3, norm_neg]
      _ ≤ ‖a * x‖ + ‖b‖ := norm_add_le _ _
      _ = ‖a‖ * ‖x‖ + ‖b‖ := by rw [norm_mul]
  nlinarith [mul_pos (sub_pos.2 hx1) (sub_pos.2 hx1), sq_nonneg (‖x‖ - 1),
    mul_nonneg ha (sub_nonneg.2 hx1.le), mul_nonneg hb (sub_nonneg.2 hx1.le)]

/-- The coefficient map is proper: bounded coefficients have bounded roots. -/
theorem isProperMap_coeffMap : IsProperMap coeffMap := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_coeffMap, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage continuous_coeffMap) ?_
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ × ℂ)).2 ⟨1 + 2 * R, fun p hp => ?_⟩
  have hq : ‖coeffMap p‖ ≤ R := hR _ hp
  have h1 : ‖(coeffMap p).1‖ ≤ R := (norm_fst_le _).trans hq
  have h2 : ‖(coeffMap p).2‖ ≤ R := (norm_snd_le _).trans hq
  have hu := norm_root_le (root_fst p)
  have hv := norm_root_le (root_snd p)
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (by linarith) (by linarith)

/-- A cubic `x³ + a x + b` has finitely many roots. -/
theorem finite_roots (a b : ℂ) : {x : ℂ | x ^ 3 + a * x + b = 0}.Finite := by
  have hne : (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b :
      Polynomial ℂ) ≠ 0 := by
    intro h
    have := congrArg (fun q => Polynomial.coeff q 3) h
    simp at this
  refine (Polynomial.finite_setOfPred_isRoot hne).subset fun x hx => ?_
  simpa [Polynomial.IsRoot] using hx

/-- The fibres of the coefficient map are finite. -/
theorem finite_fiber (q : ℂ × ℂ) : (coeffMap ⁻¹' {q}).Finite := by
  refine ((finite_roots q.1 q.2).prod (finite_roots q.1 q.2)).subset fun p hp => ?_
  have hp' : coeffMap p = q := hp
  exact ⟨by simpa [hp'] using root_fst p, by simpa [hp'] using root_snd p⟩

/-- The derivative of `coeffMap` at `p`. -/
noncomputable def deriv (p : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  ((-(2 * p.1 + p.2)) • ContinuousLinearMap.fst ℂ ℂ ℂ
      - (p.1 + 2 * p.2) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    ((2 * p.1 * p.2 + p.2 ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ
      + (p.1 ^ 2 + 2 * p.1 * p.2) • ContinuousLinearMap.snd ℂ ℂ ℂ)

/-- The coefficient map is differentiable with derivative `deriv p`. -/
theorem hasFDerivAt_coeffMap (p : ℂ × ℂ) : HasFDerivAt coeffMap (deriv p) p := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
  have ha := (((h1.pow 2).add (h1.mul h2)).add (h2.pow 2)).neg
  have hb := (h1.mul h2).mul (h1.add h2)
  have h : HasFDerivAt coeffMap _ p := ha.prodMk hb
  refine h.congr_fderiv ?_
  ext <;> simp [deriv] <;> ring

/-- The determinant of the derivative of `coeffMap` at `p`. -/
def jac (p : ℂ × ℂ) : ℂ := (2 * p.1 + p.2) * (p.1 + 2 * p.2) * (p.2 - p.1)

/-- The adjugate of the derivative of `coeffMap` at `p`. -/
noncomputable def adj (p : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  ((p.1 ^ 2 + 2 * p.1 * p.2) • ContinuousLinearMap.fst ℂ ℂ ℂ
      + (p.1 + 2 * p.2) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    ((-(2 * p.1 * p.2 + p.2 ^ 2)) • ContinuousLinearMap.fst ℂ ℂ ℂ
      + (-(2 * p.1 + p.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ)

/-- The adjugate composed with the derivative is multiplication by the determinant. -/
theorem adj_deriv (p x : ℂ × ℂ) : adj p (deriv p x) = jac p • x := by
  ext <;> simp [deriv, adj, jac] <;> ring

/-- The derivative composed with the adjugate is multiplication by the determinant. -/
theorem deriv_adj (p x : ℂ × ℂ) : deriv p (adj p x) = jac p • x := by
  ext <;> simp [deriv, adj, jac] <;> ring

/-- The derivative of `coeffMap` at a point with distinct roots, as a linear equivalence. -/
noncomputable def derivEquiv (p : ℂ × ℂ) (h : jac p ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (deriv p) ((jac p)⁻¹ • adj p)
    (fun x => by
      change (jac p)⁻¹ • adj p (deriv p x) = x
      rw [adj_deriv, smul_smul, inv_mul_cancel₀ h, one_smul])
    (fun x => by
      change deriv p ((jac p)⁻¹ • adj p x) = x
      rw [map_smul, deriv_adj, smul_smul, inv_mul_cancel₀ h, one_smul])

/-- Over a cubic with distinct roots, the determinant of the derivative does not vanish. -/
theorem jac_ne_zero {p : ℂ × ℂ} (hp : coeffMap p ∈ base) : jac p ≠ 0 := by
  intro h0
  apply hp
  rw [discr_coeffMap]
  have : (p.1 - p.2) * (2 * p.1 + p.2) * (p.1 + 2 * p.2) = -jac p := by
    simp only [jac]; ring
  rw [this, h0]; simp

/-- The coefficient map is a local homeomorphism above the cubics with distinct roots. -/
theorem isLocalHomeomorphOn_coeffMap : IsLocalHomeomorphOn coeffMap (coeffMap ⁻¹' base) := by
  intro p hp
  have hne : jac p ≠ 0 := jac_ne_zero hp
  have hd : HasFDerivAt coeffMap
      ((derivEquiv p hne : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) : ℂ × ℂ →L[ℂ] ℂ × ℂ) p :=
    hasFDerivAt_coeffMap p
  refine ⟨contDiff_coeffMap.contDiffAt.toOpenPartialHomeomorph coeffMap hd one_ne_zero, ?_, ?_⟩
  · exact contDiff_coeffMap.contDiffAt.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  · rfl

/-- The coefficient map is a covering map over the cubics with distinct roots. -/
theorem isCoveringMapOn_coeffMap : IsCoveringMapOn coeffMap base :=
  isProperMap_coeffMap.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun q _ => finite_fiber q) isLocalHomeomorphOn_coeffMap

/-- Exchanging the second root with the third one. -/
def swapLast (p : ℂ × ℂ) : ℂ × ℂ := (p.1, -p.1 - p.2)

/-- Rotating the three roots. -/
def rotate (p : ℂ × ℂ) : ℂ × ℂ := (p.2, -p.1 - p.2)

/-- Exchanging the last two roots is continuous. -/
theorem continuous_swapLast : Continuous swapLast := by
  unfold swapLast
  fun_prop

/-- Rotating the roots is continuous. -/
theorem continuous_rotate : Continuous rotate := by
  unfold rotate
  fun_prop

/-- Exchanging two roots does not change the cubic. -/
theorem coeffMap_swapLast (p : ℂ × ℂ) : coeffMap (swapLast p) = coeffMap p := by
  simp only [coeffMap, swapLast]
  ext <;> simp <;> ring

/-- Rotating the roots does not change the cubic. -/
theorem coeffMap_rotate (p : ℂ × ℂ) : coeffMap (rotate p) = coeffMap p := by
  simp only [coeffMap, rotate]
  ext <;> simp <;> ring

/-- Above a cubic with real coefficients and `a ≥ 0`, no two of the three roots are real. -/
theorem not_two_real {p : ℂ × ℂ} (hp : coeffMap p ∈ base) (ha : 0 ≤ (coeffMap p).1.re) :
    ¬ (p.1.im = 0 ∧ p.2.im = 0) := by
  rintro ⟨h1, h2⟩
  have hu : p.1 = (p.1.re : ℂ) := Complex.ext rfl (by simp [h1])
  have hv : p.2 = (p.2.re : ℂ) := Complex.ext rfl (by simp [h2])
  have hre : (coeffMap p).1.re = -(p.1.re ^ 2 + p.1.re * p.2.re + p.2.re ^ 2) := by
    simp only [coeffMap]
    rw [hu, hv]
    simp [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  rw [hre] at ha
  have h0 : p.1.re = 0 ∧ p.2.re = 0 := by
    constructor <;> nlinarith [sq_nonneg (p.1.re + p.2.re), sq_nonneg p.1.re, sq_nonneg p.2.re,
      sq_nonneg (p.1.re - p.2.re)]
  apply hp
  rw [discr_coeffMap, hu, hv, h0.1, h0.2]
  simp

/-- Above a cubic with real coefficients, one of the three roots is real. -/
theorem exists_real {p : ℂ × ℂ} (h1 : (coeffMap p).1.im = 0) (h2 : (coeffMap p).2.im = 0) :
    p.1.im = 0 ∨ p.2.im = 0 ∨ (p.1 + p.2).im = 0 := by
  have hca : (starRingEnd ℂ) (coeffMap p).1 = (coeffMap p).1 := Complex.conj_eq_iff_im.2 h1
  have hcb : (starRingEnd ℂ) (coeffMap p).2 = (coeffMap p).2 := Complex.conj_eq_iff_im.2 h2
  have hroot : (starRingEnd ℂ) p.1 ^ 3 + (coeffMap p).1 * (starRingEnd ℂ) p.1
      + (coeffMap p).2 = 0 := by
    have := congrArg (starRingEnd ℂ) (root_fst p)
    rw [map_add, map_add, map_mul, map_pow, hca, hcb, map_zero] at this
    exact this
  have hfac : ((starRingEnd ℂ) p.1 - p.1) * ((starRingEnd ℂ) p.1 - p.2)
      * ((starRingEnd ℂ) p.1 + p.1 + p.2) = 0 := by
    rw [← hroot]
    simp only [coeffMap]
    ring
  rcases mul_eq_zero.1 hfac with h | h
  · rcases mul_eq_zero.1 h with h | h
    · left
      exact Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h)
    · right; right
      have : p.2 = (starRingEnd ℂ) p.1 := (sub_eq_zero.1 h).symm
      rw [this]
      simp
  · right; left
    have : p.2 = -((starRingEnd ℂ) p.1 + p.1) := by linear_combination h
    rw [this]
    simp

/-- Along a lift of a path of real cubics with `a ≥ 0` and distinct roots, a root that starts
real stays real, and a root that starts in the upper half-plane stays there. -/
theorem real_lift {Γ : C(I, ℂ × ℂ)} (hb : ∀ s, coeffMap (Γ s) ∈ base)
    (h1 : ∀ s, (coeffMap (Γ s)).1.im = 0) (h2 : ∀ s, (coeffMap (Γ s)).2.im = 0)
    (hre : ∀ s, 0 ≤ (coeffMap (Γ s)).1.re) (h0 : (Γ 0).1.im = 0) (h0' : 0 < (Γ 0).2.im) :
    ∀ s, (Γ s).1.im = 0 ∧ 0 < (Γ s).2.im := by
  have hc1 : Continuous fun s => (Γ s).1.im := by fun_prop
  have hc2 : Continuous fun s => (Γ s).2.im := by fun_prop
  have hc3 : Continuous fun s => ((Γ s).1 + (Γ s).2).im := by fun_prop
  -- no two roots are real
  have hA : ∀ s, (Γ s).1.im = 0 → (Γ s).2.im ≠ 0 := fun s hs hs' =>
    not_two_real (hb s) (hre s) ⟨hs, hs'⟩
  have hB : ∀ s, (Γ s).1.im = 0 → ((Γ s).1 + (Γ s).2).im ≠ 0 := fun s hs hs' => by
    apply not_two_real (hb s) (hre s)
    refine ⟨hs, ?_⟩
    rw [Complex.add_im, hs, zero_add] at hs'
    exact hs'
  have hC : ∀ s, (Γ s).2.im = 0 → ((Γ s).1 + (Γ s).2).im ≠ 0 := fun s hs hs' => by
    apply not_two_real (hb s) (hre s)
    refine ⟨?_, hs⟩
    rw [Complex.add_im, hs, add_zero] at hs'
    exact hs'
  have hS : {s : I | (Γ s).1.im = 0} = univ := by
    refine IsClopen.eq_univ ⟨isClosed_eq hc1 continuous_const, ?_⟩ ⟨0, h0⟩
    have : {s : I | (Γ s).1.im = 0} = {s | (Γ s).2.im ≠ 0} ∩ {s | ((Γ s).1 + (Γ s).2).im ≠ 0} := by
      ext s
      constructor
      · intro hs
        exact ⟨hA s hs, hB s hs⟩
      · rintro ⟨hs1, hs2⟩
        rcases exists_real (h1 s) (h2 s) with h | h | h
        · exact h
        · exact absurd h hs1
        · exact absurd h hs2
    rw [this]
    exact (isOpen_ne_fun hc2 continuous_const).inter (isOpen_ne_fun hc3 continuous_const)
  have hreal : ∀ s, (Γ s).1.im = 0 := fun s => by
    have : s ∈ {s : I | (Γ s).1.im = 0} := by rw [hS]; trivial
    exact this
  intro s
  refine ⟨hreal s, ?_⟩
  by_contra hneg
  rw [not_lt] at hneg
  have : (0 : ℝ) ∈ range fun s => (Γ s).2.im :=
    mem_range_of_exists_le_of_exists_ge hc2 ⟨s, hneg⟩ ⟨0, h0'.le⟩
  obtain ⟨s', hs'⟩ := this
  exact hA s' (hreal s') hs'

end CubicCovering
