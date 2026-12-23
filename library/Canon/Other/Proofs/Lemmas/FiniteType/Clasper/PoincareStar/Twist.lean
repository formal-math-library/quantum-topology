import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Squeeze
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One full twist of a leaf

In the half space `a < 0` of the chart of a leaf the hairpin crosses each plane `b = t a` with `t`
small once. The twist turns these planes about that point, by an angle that grows from `0` to a
full turn as `t` runs over `[-1/4, 1/4]`, and fixes every other point. It fixes the hairpin and
turns its framing once.

## Main definitions

* `Canon.PoincareStar.twist`: the turn by a multiple of the angle.
-/

noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace Canon.PoincareStar

open Clasper
open UnknotTube (V)

/-- The angle of the turn of the plane of slope `t`. -/
def twistAngle (t : ℝ) : ℝ := 2 * Real.pi * Real.smoothTransition (2 * t + 1 / 2)

theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle :=
  contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const))

theorem twistAngle_of_le {t : ℝ} (h : t ≤ -1 / 4) : twistAngle t = 0 := by
  rw [twistAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem twistAngle_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : twistAngle t = 2 * Real.pi := by
  rw [twistAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem twistAngle_mem_Icc (t : ℝ) : twistAngle t ∈ Icc 0 (2 * Real.pi) := by
  have h0 := Real.smoothTransition.nonneg (2 * t + 1 / 2)
  have h1 := Real.smoothTransition.le_one (2 * t + 1 / 2)
  have := Real.pi_pos
  constructor <;> unfold twistAngle <;> nlinarith

/-- Where the plane of slope `t` meets the hairpin, for small `t`. -/
def hairAt (t : ℝ) : ℝ := -3 / (1 + √(1 + 6 * t ^ 2))

theorem hairAt_neg (t : ℝ) : hairAt t < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem contDiff_hairAt : ContDiff ℝ ∞ hairAt :=
  contDiff_const.div (contDiff_const.add ((contDiff_const.add (contDiff_const.mul
    (contDiff_id.pow 2))).sqrt fun t => by positivity)) fun t => by positivity

theorem neg_three_half_le_hairAt (t : ℝ) : -3 / 2 ≤ hairAt t := by
  have h : 1 ≤ √(1 + 6 * t ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg t])
  rw [hairAt, div_le_div_iff₀ two_pos (by positivity)]
  nlinarith

theorem hairAt_le {t : ℝ} (h : t ^ 2 ≤ 1 / 4) : hairAt t ≤ -1 := by
  have h' : √(1 + 6 * t ^ 2) ≤ 2 := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  rw [hairAt, div_le_iff₀ (by positivity)]
  linarith

/-- The point is on the hairpin. -/
theorem hairAt_eq (t : ℝ) : hairAt t = t ^ 2 * hairAt t ^ 2 - 3 / 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + 6 * t ^ 2 by positivity)
  have hd : (1 + √(1 + 6 * t ^ 2)) ≠ 0 := by positivity
  rw [hairAt]
  field_simp
  nlinarith [hs]

/-- The first coordinate in the plane, the logarithm of the distance to the hairpin's point. -/
def planeU (p : V) : ℝ := Real.log (p 0 / hairAt (p 1 / p 0))

/-- The turn of the planes by `c` times the angle, in the half space `a < 0`. -/
def twistFormula (c : ℝ) (p : V) : V :=
  let t := p 1 / p 0
  let θ := c * twistAngle t
  let a := hairAt t * Real.exp (planeU p * Real.cos θ - p 2 / 3 * Real.sin θ)
  !₂[a, t * a, 3 * (planeU p * Real.sin θ + p 2 / 3 * Real.cos θ)]

/-- The twist, by `c` times the angle. -/
def twist (c : ℝ) (p : V) : V := if p 0 < 0 then twistFormula c p else p

theorem twistFormula_coords (c : ℝ) (p : V) :
    twistFormula c p 0 < 0 ∧ twistFormula c p 1 / twistFormula c p 0 = p 1 / p 0 ∧
      planeU (twistFormula c p) = planeU p * Real.cos (c * twistAngle (p 1 / p 0)) -
        p 2 / 3 * Real.sin (c * twistAngle (p 1 / p 0)) ∧
      twistFormula c p 2 / 3 = planeU p * Real.sin (c * twistAngle (p 1 / p 0)) +
        p 2 / 3 * Real.cos (c * twistAngle (p 1 / p 0)) := by
  have ha : twistFormula c p 0 < 0 := by
    simpa [twistFormula] using mul_neg_of_neg_of_pos (hairAt_neg _) (Real.exp_pos _)
  have ht : twistFormula c p 1 / twistFormula c p 0 = p 1 / p 0 := by
    simp only [twistFormula]
    simp [(Real.exp_pos _).ne', (hairAt_neg _).ne]
  refine ⟨ha, ht, ?_, by simp [twistFormula]⟩
  rw [planeU, ht]
  simp [twistFormula, (hairAt_neg _).ne]

theorem twistFormula_twistFormula (c d : ℝ) (p : V) :
    twistFormula c (twistFormula d p) = twistFormula (c + d) p := by
  obtain ⟨-, ht, hu, hv⟩ := twistFormula_coords d p
  set θ := d * twistAngle (p 1 / p 0)
  conv_lhs => simp only [twistFormula.eq_def c, ht, hu, hv]
  conv_rhs => simp only [twistFormula.eq_def (c + d), add_mul, Real.cos_add, Real.sin_add]
  ext i
  fin_cases i <;> simp [θ] <;> ring_nf <;> simp

theorem twistFormula_eq_self {c : ℝ} {p : V} (hp : p 0 < 0)
    (h : Real.cos (c * twistAngle (p 1 / p 0)) = 1) : twistFormula c p = p := by
  have hs : Real.sin (c * twistAngle (p 1 / p 0)) = 0 := Real.sin_eq_zero_iff_cos_eq.2 (.inl h)
  ext i
  fin_cases i <;> simp [twistFormula, h, hs, planeU,
    Real.exp_log (div_pos_of_neg_of_neg hp (hairAt_neg _)), mul_div_cancel₀ _ (hairAt_neg _).ne,
    hp.ne]
  field_simp [hp.ne]

/-- The twists compose. -/
theorem twist_twist (c d : ℝ) (p : V) : twist c (twist d p) = twist (c + d) p := by
  by_cases hp : p 0 < 0
  · rw [twist, twist, twist, if_pos hp, if_pos hp, if_pos (twistFormula_coords d p).1,
      twistFormula_twistFormula c d p]
  · simp [twist, hp]

theorem twist_zero (p : V) : twist 0 p = p := by
  by_cases hp : p 0 < 0
  · rw [twist, if_pos hp, twistFormula_eq_self hp (by simp)]
  · simp [twist, hp]

/-- A whole number of twists moves only points with `|b| < |a| / 4` in the half space. -/
theorem twist_eq_self (n : ℤ) {p : V} (h : 0 ≤ p 0 ∨ -p 0 ≤ 4 * |p 1|) : twist n p = p := by
  by_cases hp : p 0 < 0
  · have h' := h.resolve_left (not_le.2 hp)
    rw [twist, if_pos hp]
    refine twistFormula_eq_self hp ?_
    have ht : 1 / 4 ≤ |p 1 / p 0| := by
      rw [abs_div, abs_of_neg hp, le_div_iff₀ (by linarith)]
      linarith
    rcases le_abs'.1 ht with ht | ht
    · rw [twistAngle_of_le (by linarith), mul_zero, Real.cos_zero]
    · rw [twistAngle_of_ge ht, Real.cos_int_mul_two_pi]
  · simp [twist, hp]

theorem contDiffAt_twistFormula (c : ℝ) {p : V} (hp : p 0 < 0) :
    ContDiffAt ℝ ∞ (twistFormula c) p := by
  have h0 : ContDiffAt ℝ ∞ (fun q : V => q 0) p := (UnknotTube.contDiff_coord 0).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun q : V => q 1) p := (UnknotTube.contDiff_coord 1).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : V => q 2) p := (UnknotTube.contDiff_coord 2).contDiffAt
  have ht := h1.div h0 hp.ne
  have hh : ContDiffAt ℝ ∞ (fun q : V => hairAt (q 1 / q 0)) p :=
    contDiff_hairAt.contDiffAt.comp p ht
  have hu : ContDiffAt ℝ ∞ planeU p :=
    (h0.div hh (hairAt_neg _).ne).log (div_ne_zero hp.ne (hairAt_neg _).ne)
  have hθ : ContDiffAt ℝ ∞ (fun q : V => c * twistAngle (q 1 / q 0)) p :=
    contDiffAt_const.mul (contDiff_twistAngle.contDiffAt.comp p ht)
  have ha := hh.mul ((hu.mul hθ.cos).sub ((h2.div_const 3).mul hθ.sin)).exp
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [twistFormula, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exacts [ha, ht.mul ha, contDiffAt_const.mul ((hu.mul hθ.sin).add ((h2.div_const 3).mul hθ.cos))]

/-- A whole number of twists is smooth off the axis of the leaf. -/
theorem contDiffAt_twist (n : ℤ) {p : V} (hp : p ∈ Constituent.leaf.domain) :
    ContDiffAt ℝ ∞ (twist n) p := by
  have c0 : Continuous fun q : V => q 0 := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous fun q : V => q 1 := PiLp.continuous_apply 2 _ 1
  rcases lt_trichotomy (p 0) 0 with h | h | h
  · refine (contDiffAt_twistFormula n h).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt c0 continuous_const).mem_nhds h] with q hq
    rw [twist, if_pos hq]
  · have h1 : p 1 ≠ 0 := hp.resolve_left (not_not.2 h)
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt c0.neg (continuous_const.mul c1.abs)).mem_nhds
      (show -p 0 < 4 * |p 1| by rw [h, neg_zero]; positivity)] with q hq
    exact twist_eq_self n (.inr (le_of_lt hq))
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const c0).mem_nhds h] with q hq
    exact twist_eq_self n (.inl (le_of_lt hq))

theorem twist_mem_domain (n : ℤ) {p : V} (hp : p ∈ Constituent.leaf.domain) :
    twist n p ∈ Constituent.leaf.domain := by
  by_cases h : p 0 < 0
  · exact .inl (by rw [twist, if_pos h]; exact (twistFormula_coords _ p).1.ne)
  · rwa [twist, if_neg h]

/-- A whole number of twists is a positive embedding of the domain of a leaf. -/
theorem isPositiveEmbeddingOn_twist (n : ℤ) :
    IsPositiveEmbeddingOn (standardOrientation 3) Constituent.leaf.domain (twist n) := by
  have hU := Constituent.leaf.isOpen_chartDomain
  have hinv : ∀ p, twist ((-n : ℤ) : ℝ) (twist n p) = p := fun p => by
    rw [twist_twist]; simpa using twist_zero p
  refine isPositiveEmbeddingOn_of_det_pos hU
    (fun p hp => (contDiffAt_twist n hp).contDiffWithinAt)
    (fun p _ q _ h => by rw [← hinv p, h, hinv q]) fun p hp => ?_
  have hd : ∀ q ∈ Constituent.leaf.domain, DifferentiableAt ℝ (twist n) q := fun q hq =>
    (contDiffAt_twist n hq).differentiableAt (by simp)
  refine ⟨fderiv ℝ (twist n) p, (hd p hp).hasFDerivAt, ?_⟩
  have hne : ∀ q ∈ Constituent.leaf.domain,
      LinearMap.det (fderiv ℝ (twist n) q).toLinearMap ≠ 0 := fun q hq h0 => by
    have hc := fderiv_comp q ((contDiffAt_twist (-n) (twist_mem_domain n hq)).differentiableAt
      (by simp)) (hd q hq)
    rw [show twist ((-n : ℤ) : ℝ) ∘ twist n = id from funext hinv, fderiv_id] at hc
    have := congrArg (fun L : V →L[ℝ] V => LinearMap.det L.toLinearMap) hc
    simp [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h0] at this
  have hone : ∀ q : V, (∀ᶠ x in 𝓝 q, twist n x = x) →
      LinearMap.det (fderiv ℝ (twist n) q).toLinearMap = 1 := fun q hq => by
    rw [Filter.EventuallyEq.fderiv_eq (f := id) hq, fderiv_id]
    simp
  have c0 : Continuous fun q : V => q 0 := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous fun q : V => q 1 := PiLp.continuous_apply 2 _ 1
  rcases le_or_gt 0 (p 0) with h | h
  · rw [hone p ?_]; · exact one_pos
    rcases lt_or_eq_of_le h with h | h
    · filter_upwards [(isOpen_lt continuous_const c0).mem_nhds h] with q hq
      exact twist_eq_self n (.inl (le_of_lt hq))
    · have h1 : p 1 ≠ 0 := hp.resolve_left (not_not.2 h.symm)
      filter_upwards [(isOpen_lt c0.neg (continuous_const.mul c1.abs)).mem_nhds
        (show -p 0 < 4 * |p 1| by rw [← h, neg_zero]; positivity)] with q hq
      exact twist_eq_self n (.inr (le_of_lt hq))
  · let S : Set V := {q | q 0 < 0}
    have hS : IsPreconnected S :=
      (convex_halfSpace_lt (f := fun q : V => q 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
          0).isPreconnected
    have hsub : S ⊆ Constituent.leaf.domain := fun q hq => .inl (ne_of_lt hq)
    have hcont : ContinuousOn (fun q => LinearMap.det (fderiv ℝ (twist n) q).toLinearMap) S :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        ((ContDiffOn.continuousOn_fderiv_of_isOpen (n := ∞) (f := twist n)
          (fun q hq => (contDiffAt_twist n hq).contDiffWithinAt) hU (by simp)).mono hsub)
    by_contra hneg
    let q₀ : V := !₂[-1, 1, 0]
    have hq₀ : q₀ ∈ S := show q₀ 0 < 0 by simp [q₀]
    have h1 := hone q₀ (by
      filter_upwards [(isOpen_lt c0.neg (continuous_const.mul c1.abs)).mem_nhds
        (show -q₀ 0 < 4 * |q₀ 1| by simp [q₀])] with q hq
      exact twist_eq_self n (.inr (le_of_lt hq)))
    obtain ⟨q, hq, hq0⟩ := hS.intermediate_value (show p ∈ S from h) hq₀ hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨le_of_not_gt hneg, by rw [h1]; exact zero_le_one⟩)
    exact hne q (hsub hq) hq0

end Canon.PoincareStar
