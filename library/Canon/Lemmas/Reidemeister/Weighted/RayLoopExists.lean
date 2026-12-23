/-
A strand along a ray with two circles about the origin as markers exists.
-/
import Canon.Lemmas.Diagram.AnnularRay
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Reidemeister.Weighted.RayLoop
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The auxiliary curves along a ray

Let a plane diagram lie in the annulus `1 < r < 2` and meet the ray of direction `α` transversally.
The strand runs out along this ray between the radii `1/5` and `19/5` and back along a nearby ray
`α - 2δ`, which still meets the diagram transversally and away from the crossings; the markers are
the circles of radii `1/2` and `3`.

## Main results

* `Reidemeister.exists_isRayLoop`.
-/

open Set Filter Topology Real Diagram
open scoped ContDiff
open Diagram.AnnularPD (rayPoint)

noncomputable section

namespace Reidemeister

/-! ### Curves in polar coordinates -/

/-- The curve with polar coordinates `r`, `θ` at the height `z`. -/
def polarCurve (r θ : ℝ → ℝ) (z t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r t * cos (θ t), r t * sin (θ t), z]

/-- The shadow of a curve in polar coordinates. -/
theorem vertProj_polarCurve (r θ : ℝ → ℝ) (z t : ℝ) :
    vertProj (polarCurve r θ z t) = rayPoint (θ t) (r t) := by
  simp [polarCurve, vertProj, rayPoint]

/-- The velocity of a curve in polar coordinates. -/
theorem hasDerivAt_polarCurve {r θ : ℝ → ℝ} {r' θ' z t : ℝ} (hr : HasDerivAt r r' t)
    (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (polarCurve r θ z) !₂[r' * cos (θ t) - r t * θ' * sin (θ t),
      r' * sin (θ t) + r t * θ' * cos (θ t), 0] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (hr.mul hθ.cos).congr_deriv (by simp; ring)
  · exact (hr.mul hθ.sin).congr_deriv (by simp; ring)
  · exact hasDerivAt_const t z

/-- The velocity of the shadow of a curve in polar coordinates. -/
theorem hasDerivAt_rayPoint {r θ : ℝ → ℝ} {r' θ' t : ℝ} (hr : HasDerivAt r r' t)
    (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s => rayPoint (θ s) (r s)) !₂[r' * cos (θ t) - r t * θ' * sin (θ t),
      r' * sin (θ t) + r t * θ' * cos (θ t)] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (hr.mul hθ.cos).congr_deriv (by simp; ring)
  · exact (hr.mul hθ.sin).congr_deriv (by simp; ring)

/-- Two points on rays at positive distances agree only if the distances and the directions do. -/
theorem rayPoint_inj {θ θ' r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : rayPoint θ r = rayPoint θ' r') : r = r' ∧ ∃ k : ℤ, θ - θ' = k * (2 * π) := by
  have hn := congrArg norm h
  rw [Diagram.norm_rayPoint θ hr.le, Diagram.norm_rayPoint θ' hr'.le] at hn
  subst hn
  have h0 : r * cos θ = r * cos θ' := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : r * sin θ = r * sin θ' := congrFun (congrArg WithLp.ofLp h) 1
  exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hr.ne' h0)
    (mul_left_cancel₀ hr.ne' h1)⟩

/-! ### The profile of the strand -/

/-- An odd smooth function, `1` from `1/2` on and `-1` up to `-1/2`, with derivative `1` at `0`. -/
def sideProfile (a : ℝ) : ℝ :=
  a + (1 - a) * smoothTransition (2 * a) - (1 + a) * smoothTransition (-(2 * a))

/-- The profile is odd. -/
theorem sideProfile_neg (a : ℝ) : sideProfile (-a) = -sideProfile a := by
  simp only [sideProfile, mul_neg, neg_neg]
  ring

/-- From `1/2` on the profile is `1`. -/
theorem sideProfile_of_half_le {a : ℝ} (ha : 1 / 2 ≤ a) : sideProfile a = 1 := by
  rw [sideProfile, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- On `(0, 1]` the profile is positive. -/
theorem sideProfile_pos {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) : 0 < sideProfile a := by
  rw [sideProfile, smoothTransition.zero_of_nonpos (x := -(2 * a)) (by linarith)]
  nlinarith [smoothTransition.nonneg (2 * a)]

/-- On `[-1, 1]` the profile stays in `[-1, 1]`. -/
theorem sideProfile_mem {a : ℝ} (h₀ : -1 ≤ a) (h₁ : a ≤ 1) :
    -1 ≤ sideProfile a ∧ sideProfile a ≤ 1 := by
  have key : ∀ b, 0 ≤ b → b ≤ 1 → 0 ≤ sideProfile b ∧ sideProfile b ≤ 1 := by
    intro b hb hb'
    rw [sideProfile, smoothTransition.zero_of_nonpos (x := -(2 * b)) (by linarith)]
    constructor <;>
      nlinarith [smoothTransition.nonneg (2 * b), smoothTransition.le_one (2 * b)]
  rcases le_total 0 a with h | h
  · obtain ⟨h2, h3⟩ := key a h h₁
    exact ⟨by linarith, h3⟩
  · obtain ⟨h2, h3⟩ := key (-a) (by linarith) (by linarith)
    rw [sideProfile_neg] at h2 h3
    exact ⟨by linarith, by linarith⟩

/-- The profile is smooth. -/
theorem contDiff_sideProfile : ContDiff ℝ ∞ sideProfile := by
  unfold sideProfile
  exact ((contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))).sub
    ((contDiff_const.add contDiff_id).mul
      (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id).neg)))

/-- The transition starts with velocity zero. -/
theorem hasDerivAt_smoothTransition_zero : HasDerivAt smoothTransition 0 0 := by
  have hd : DifferentiableAt ℝ smoothTransition 0 :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero 0
  have h : HasDerivWithinAt smoothTransition 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
      (fun x hx => smoothTransition.zero_of_nonpos hx) smoothTransition.zero
  have e := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h
  exact hd.hasDerivAt.congr_deriv e

/-- At `0` the profile has velocity `1`. -/
theorem hasDerivAt_sideProfile_zero : HasDerivAt sideProfile 1 0 := by
  have h0 := hasDerivAt_smoothTransition_zero
  have h1 : HasDerivAt (fun a : ℝ => 2 * a) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have h2 : HasDerivAt (fun a => smoothTransition (2 * a)) 0 0 := by
    have := HasDerivAt.comp (h := fun a : ℝ => 2 * a) (0 : ℝ) (by simpa using h0) h1
    simpa [Function.comp_def] using this
  have h3 : HasDerivAt (fun a => smoothTransition (-(2 * a))) 0 0 := by
    have := HasDerivAt.comp (h := fun a : ℝ => -(2 * a)) (0 : ℝ) (by simpa using h0) h1.neg
    simpa [Function.comp_def] using this
  have := ((hasDerivAt_id (0 : ℝ)).add (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul h2)).sub
    (((hasDerivAt_id (0 : ℝ)).const_add 1).mul h3)
  refine this.congr_deriv ?_
  simp

/-! ### The strand and the markers -/

/-- The radius of the strand. -/
def loopRadius (t : ℝ) : ℝ := 2 - 9 / 5 * cos t

/-- The direction of the strand. -/
def loopAngle (α δ t : ℝ) : ℝ := α - δ + δ * sideProfile (sin t)

/-- The three auxiliary curves. -/
def rayLoopCurves (α δ : ℝ) : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![polarCurve loopRadius (loopAngle α δ) (-5), polarCurve (fun _ => 1 / 2) id (-3),
    polarCurve (fun _ => 3) id (-3)]

/-- The radii of the strand lie in `[1/5, 19/5]`. -/
theorem loopRadius_mem (t : ℝ) : 1 / 5 ≤ loopRadius t ∧ loopRadius t ≤ 19 / 5 := by
  unfold loopRadius
  constructor <;> linarith [neg_one_le_cos t, cos_le_one t]

/-- The radius of the strand is positive. -/
theorem loopRadius_pos (t : ℝ) : 0 < loopRadius t := by
  linarith [(loopRadius_mem t).1]

/-- The velocity of the radius of the strand. -/
theorem hasDerivAt_loopRadius (t : ℝ) : HasDerivAt loopRadius (9 / 5 * sin t) t :=
  (((hasDerivAt_cos t).const_mul (9 / 5)).const_sub 2).congr_deriv (by ring)

/-- The direction of the strand varies smoothly. -/
theorem contDiff_loopAngle (α δ : ℝ) : ContDiff ℝ ∞ (loopAngle α δ) :=
  contDiff_const.add (contDiff_const.mul (contDiff_sideProfile.comp contDiff_sin))

/-- The direction of the strand is differentiable. -/
theorem hasDerivAt_loopAngle (α δ t : ℝ) :
    HasDerivAt (loopAngle α δ) (deriv (loopAngle α δ) t) t :=
  (((contDiff_loopAngle α δ).of_le (by norm_num) :
    ContDiff ℝ 1 (loopAngle α δ)).differentiable one_ne_zero t).hasDerivAt

/-- Where the strand turns it moves round the origin. -/
theorem deriv_loopAngle_of_sin_eq_zero {α δ t : ℝ} (h : sin t = 0) :
    deriv (loopAngle α δ) t = δ * cos t := by
  have h1 := ((h.symm ▸ hasDerivAt_sideProfile_zero : HasDerivAt sideProfile 1 (sin t)).comp t
    (hasDerivAt_sin t))
  exact ((h1.const_mul δ).const_add (α - δ)).deriv.trans (by ring)

/-- Away from the turns the strand runs along one of two rays. -/
theorem loopAngle_eventually {α δ t : ℝ} (h : 1 / 4 < sin t ^ 2) :
    (∀ᶠ s in 𝓝 t, loopAngle α δ s = α) ∨ (∀ᶠ s in 𝓝 t, loopAngle α δ s = α - 2 * δ) := by
  rcases le_or_gt 0 (sin t) with h0 | h0
  · have h1 : 1 / 2 < sin t := by nlinarith
    left
    filter_upwards [continuous_sin.continuousAt.eventually (Ioi_mem_nhds h1)] with s hs
    rw [loopAngle, sideProfile_of_half_le (le_of_lt hs)]
    ring
  · have h1 : sin t < -(1 / 2) := by nlinarith
    right
    filter_upwards [continuous_sin.continuousAt.eventually (Iio_mem_nhds h1)] with s hs
    rw [loopAngle, show sin s = -(-sin s) by ring, sideProfile_neg,
      sideProfile_of_half_le (by linarith [show sin s < -(1 / 2) from hs])]
    ring

/-- The upper half of the strand between the markers lies on the ray. -/
theorem loopAngle_eq {α δ t : ℝ} (h : 1 / 4 < sin t ^ 2) (h₀ : 0 ≤ sin t) :
    loopAngle α δ t = α := by
  rw [loopAngle, sideProfile_of_half_le (by nlinarith)]
  ring

/-- The direction of the strand is periodic. -/
theorem loopAngle_add_int_mul (α δ t : ℝ) (j : ℤ) :
    loopAngle α δ (t + j * (2 * π)) = loopAngle α δ t := by
  rw [loopAngle, sin_add_int_mul_two_pi, loopAngle]

/-- The shadows of the three curves. -/
theorem vertProj_rayLoopCurves (α δ t : ℝ) :
    vertProj (rayLoopCurves α δ 0 t) = rayPoint (loopAngle α δ t) (loopRadius t) ∧
      vertProj (rayLoopCurves α δ 1 t) = rayPoint t (1 / 2) ∧
      vertProj (rayLoopCurves α δ 2 t) = rayPoint t 3 := by
  simp [rayLoopCurves, vertProj_polarCurve]

/-- The distances of the shadows from the origin. -/
theorem norm_vertProj_rayLoopCurves (α δ t : ℝ) :
    ‖vertProj (rayLoopCurves α δ 0 t)‖ = loopRadius t ∧
      ‖vertProj (rayLoopCurves α δ 1 t)‖ = 1 / 2 ∧
      ‖vertProj (rayLoopCurves α δ 2 t)‖ = 3 := by
  obtain ⟨h0, h1, h2⟩ := vertProj_rayLoopCurves α δ t
  rw [h0, h1, h2]
  exact ⟨Diagram.norm_rayPoint _ (loopRadius_pos t).le, Diagram.norm_rayPoint _ (by norm_num),
    Diagram.norm_rayPoint _ (by norm_num)⟩

/-- The three curves are smooth. -/
theorem contDiff_rayLoopCurves (α δ : ℝ) (a : Fin 3) : ContDiff ℝ ∞ (rayLoopCurves α δ a) := by
  have key : ∀ {r θ : ℝ → ℝ} {z : ℝ}, ContDiff ℝ ∞ r → ContDiff ℝ ∞ θ →
      ContDiff ℝ ∞ (polarCurve r θ z) := by
    intro r θ z hr hθ
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hr.mul hθ.cos
    · exact hr.mul hθ.sin
    · exact contDiff_const
  fin_cases a
  · exact key (contDiff_const.sub (contDiff_const.mul contDiff_cos)) (contDiff_loopAngle α δ)
  · exact key contDiff_const contDiff_id
  · exact key contDiff_const contDiff_id

/-- The three curves are closed. -/
theorem periodic_rayLoopCurves (α δ : ℝ) (a : Fin 3) :
    Function.Periodic (rayLoopCurves α δ a) (2 * π) := by
  intro t
  have h := loopAngle_add_int_mul α δ t 1
  rw [Int.cast_one, one_mul] at h
  fin_cases a <;> simp [rayLoopCurves, polarCurve, loopRadius, h]

/-- The shadows are regular curves. -/
theorem deriv_vertProj_rayLoopCurves_ne_zero {δ : ℝ} (hδ : δ ≠ 0) (α : ℝ) (a : Fin 3) (t : ℝ) :
    deriv (fun s => vertProj (rayLoopCurves α δ a s)) t ≠ 0 := by
  have key : ∀ {r θ : ℝ → ℝ} {r' θ' z : ℝ}, HasDerivAt r r' t → HasDerivAt θ θ' t →
      r' ≠ 0 ∨ r t * θ' ≠ 0 → deriv (fun s => vertProj (polarCurve r θ z s)) t ≠ 0 := by
    intro r θ r' θ' z hr hθ hne h
    simp only [vertProj_polarCurve] at h
    rw [(hasDerivAt_rayPoint hr hθ).deriv] at h
    have h0 : r' * cos (θ t) - r t * θ' * sin (θ t) = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : r' * sin (θ t) + r t * θ' * cos (θ t) = 0 := congrFun (congrArg WithLp.ofLp h) 1
    have hsq := sin_sq_add_cos_sq (θ t)
    have e1 : r' = 0 := by linear_combination cos (θ t) * h0 + sin (θ t) * h1 - r' * hsq
    have e2 : r t * θ' = 0 := by
      linear_combination cos (θ t) * h1 - sin (θ t) * h0 - r t * θ' * hsq
    exact hne.elim (fun h => h e1) fun h => h e2
  fin_cases a
  · refine key (hasDerivAt_loopRadius t) (hasDerivAt_loopAngle α δ t) ?_
    by_cases h : sin t = 0
    · refine Or.inr (mul_ne_zero (loopRadius_pos t).ne' ?_)
      rw [deriv_loopAngle_of_sin_eq_zero h]
      refine mul_ne_zero hδ fun hc => ?_
      have := sin_sq_add_cos_sq t
      rw [h, hc] at this
      norm_num at this
    · exact Or.inl (mul_ne_zero (by norm_num) h)
  · exact key (hasDerivAt_const t (1 / 2 : ℝ)) (hasDerivAt_id t) (Or.inr (by norm_num))
  · exact key (hasDerivAt_const t (3 : ℝ)) (hasDerivAt_id t) (Or.inr (by norm_num))

/-- Each of the three shadows is a simple closed curve. -/
theorem simple_rayLoopCurves {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (α : ℝ) (a : Fin 3) (s t : ℝ)
    (h : vertProj (rayLoopCurves α δ a s) = vertProj (rayLoopCurves α δ a t)) :
    SamePoint (fun _ : Fin 3 => 2 * π) (a, s) (a, t) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, t - s = k * (2 * π) := by
    obtain ⟨hs0, hs1, hs2⟩ := vertProj_rayLoopCurves α δ s
    obtain ⟨ht0, ht1, ht2⟩ := vertProj_rayLoopCurves α δ t
    fin_cases a
    · change vertProj (rayLoopCurves α δ 0 s) = vertProj (rayLoopCurves α δ 0 t) at h
      rw [hs0, ht0] at h
      obtain ⟨hr, j, hj⟩ := rayPoint_inj (loopRadius_pos t) (loopRadius_pos s) h.symm
      have hc : cos t = cos s := by
        unfold loopRadius at hr
        linarith
      refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc ?_
      have hφ : sideProfile (sin t) = sideProfile (sin s) := by
        have h1 := sideProfile_mem (neg_one_le_sin t) (sin_le_one t)
        have h2 := sideProfile_mem (neg_one_le_sin s) (sin_le_one s)
        have hj' : loopAngle α δ t - loopAngle α δ s =
            δ * (sideProfile (sin t) - sideProfile (sin s)) := by
          unfold loopAngle
          ring
        rw [hj'] at hj
        have hlt : |(j : ℝ)| < 1 := by
          have hpi := pi_gt_three
          rw [abs_lt]
          constructor <;> nlinarith
        obtain rfl : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
        simp only [Int.cast_zero, zero_mul, mul_eq_zero, hδ.ne', false_or] at hj
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show sin t ^ 2 = sin s ^ 2 by
        rw [sin_sq, sin_sq, hc]) with e | e
      · exact e
      · rw [e, sideProfile_neg] at hφ
        rcases lt_trichotomy (sin s) 0 with hs | hs | hs
        · have := sideProfile_pos (neg_pos.2 hs) (by linarith [neg_one_le_sin s])
          rw [sideProfile_neg] at this
          linarith
        · rw [e, hs, neg_zero]
        · linarith [sideProfile_pos hs (sin_le_one s)]
    · change vertProj (rayLoopCurves α δ 1 s) = vertProj (rayLoopCurves α δ 1 t) at h
      rw [hs1, ht1] at h
      exact (rayPoint_inj (by norm_num) (by norm_num) h.symm).2
    · change vertProj (rayLoopCurves α δ 2 s) = vertProj (rayLoopCurves α δ 2 t) at h
      rw [hs2, ht2] at h
      exact (rayPoint_inj (by norm_num) (by norm_num) h.symm).2
  exact ⟨rfl, k, show t = s + k * (2 * π) by linarith⟩

/-- A marker meets the strand only where the strand has its radius, and the turn there is a
negative multiple of `sin t`. -/
theorem turn_marker {α δ ρ s t : ℝ} {a : Fin 3} (hρ : 0 < ρ)
    (ha : rayLoopCurves α δ a = polarCurve (fun _ => ρ) id (-3))
    (h : vertProj (rayLoopCurves α δ a s) = vertProj (rayLoopCurves α δ 0 t)) :
    loopRadius t = ρ ∧ turn (rayLoopCurves α δ) (a, s) (0, t) = -(ρ * (9 / 5 * sin t)) := by
  rw [ha, vertProj_polarCurve, (vertProj_rayLoopCurves α δ t).1] at h
  obtain ⟨hr, j, hj⟩ := rayPoint_inj hρ (loopRadius_pos t) h
  refine ⟨hr.symm, ?_⟩
  change s - loopAngle α δ t = j * (2 * π) at hj
  have d0 := (hasDerivAt_polarCurve (z := -5) (hasDerivAt_loopRadius t)
    (hasDerivAt_loopAngle α δ t)).deriv
  have d1 := (hasDerivAt_polarCurve (z := -3) (hasDerivAt_const s ρ) (hasDerivAt_id s)).deriv
  have h0 : rayLoopCurves α δ 0 = polarCurve loopRadius (loopAngle α δ) (-5) := by
    simp [rayLoopCurves]
  have es : s = loopAngle α δ t + j * (2 * π) := by linarith
  unfold turn
  simp only [h0, ha, d0, d1, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [es, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  linear_combination (-(ρ * (9 / 5 * sin t))) * sin_sq_add_cos_sq (loopAngle α δ t)

/-- The radius of a marker is the radius of the strand at exactly two points of it, one on either
half. -/
theorem exists_cos_eq_and_sin {c : ℝ} (h₀ : -1 < c) (h₁ : c < 1) (b : Bool) :
    ∃ t, cos t = c ∧ (b = true ↔ sin t < 0) := by
  have hs : 0 < sin (arccos c) := by
    rw [sin_arccos]
    exact sqrt_pos.2 (by nlinarith)
  cases b
  · exact ⟨arccos c, cos_arccos h₀.le h₁.le, iff_of_false (by simp) (by linarith)⟩
  · refine ⟨-arccos c, by rw [cos_neg, cos_arccos h₀.le h₁.le], iff_of_true rfl ?_⟩
    rw [sin_neg]
    linarith

/-! ### The nearby ray -/

variable {k : ℕ} {P : PlaneDiagram k}

/-- A ray meets the diagram transversally and away from the crossings. -/
def MeetsWell (P : PlaneDiagram k) (β : ℝ) : Prop :=
  ∀ i t, (∃ r > 0, P i t = rayPoint β r) →
    planeDet (deriv (P i) t) (P i t) ≠ 0 ∧ P i t ∉ P.crossings

/-- The velocities of a diagram are periodic. -/
theorem deriv_periodic (P : PlaneDiagram k) (i : Fin k) :
    Function.Periodic (deriv (P i)) (2 * π) := by
  intro t
  have h : (fun s => P i (s + 2 * π)) = P i := funext (P.periodic' i)
  rw [← deriv_comp_add_const, h]

/-- A direction that meets a diagram well has neighbours that do. -/
theorem IsRayHits.eventually_meetsWell (hP : ∀ i t, 1 < ‖P i t‖) {N : ℕ} {α : ℝ}
    {x : Fin N → Fin k × ℝ} (hx : IsRayHits P α x) :
    MeetsWell P α ∧ ∀ᶠ β in 𝓝 α, MeetsWell P β := by
  have hray : ∀ i t, (∃ r > 0, P i t = rayPoint α r) →
      planeDet (deriv (P i) t) (P i t) ≠ 0 ∧ P i t ∉ P.crossings := by
    intro i t ht
    refine ⟨?_, ?_⟩
    · obtain ⟨m, hi, j, hj⟩ := hx.exhaust i t ht
      have e : t = (x m).2 + j * (2 * π) := by linarith
      rw [hi, e, (deriv_periodic P _).int_mul j (x m).2,
        (show Function.Periodic (P (x m).1) (2 * π) from P.periodic' _).int_mul j (x m).2]
      exact hx.transversal m
    · rintro ⟨a, b, u, v, hu, hv, hne⟩
      obtain ⟨r, hr, hrt⟩ := ht
      obtain ⟨m, hm⟩ := hx.exhaust a u ⟨r, hr, hu.trans hrt⟩
      obtain ⟨m', hm'⟩ := hx.exhaust b v ⟨r, hr, hv.trans hrt⟩
      obtain rfl : m = m' := hx.strictMono.injective (by
        obtain ⟨e1, j, hj⟩ := hm
        obtain ⟨e2, l, hl⟩ := hm'
        show ‖P (x m).1 (x m).2‖ = ‖P (x m').1 (x m').2‖
        have hper : ∀ i, Function.Periodic (P i) (2 * π) := P.periodic'
        have eu : P a u = P (x m).1 (x m).2 := by
          rw [e1, show u = (x m).2 + j * (2 * π) by linarith, (hper _).int_mul j]
        have ev : P b v = P (x m').1 (x m').2 := by
          rw [e2, show v = (x m').2 + l * (2 * π) by linarith, (hper _).int_mul l]
        rw [← eu, ← ev, hu, hv])
      obtain ⟨e1, j, hj⟩ := hm
      obtain ⟨e2, l, hl⟩ := hm'
      exact hne ⟨e1.trans e2.symm, j - l, by push_cast; linarith⟩
  refine ⟨hray, ?_⟩
  -- a closed condition that holds on every ray through the point
  let dot : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun β p => cos β * p 0 + sin β * p 1
  have hon : ∀ β (p : EuclideanSpace ℝ (Fin 2)), (∃ r > 0, p = rayPoint β r) →
      planeDet (rayPoint β 1) p = 0 ∧ 0 ≤ dot β p := by
    rintro β _ ⟨r, hr, rfl⟩
    refine ⟨by simp [planeDet, rayPoint]; ring, ?_⟩
    simp only [dot, rayPoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sin_sq_add_cos_sq β]
  have honα : ∀ p : EuclideanSpace ℝ (Fin 2), p ≠ 0 → planeDet (rayPoint α 1) p = 0 →
      0 ≤ dot α p → ∃ r > 0, p = rayPoint α r := by
    intro p hp h0 hd
    simp only [planeDet, rayPoint, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    have hsq := sin_sq_add_cos_sq α
    have e : p = rayPoint α (dot α p) := by
      ext i
      fin_cases i <;> simp [rayPoint, dot]
      · linear_combination (-(p 0)) * hsq - sin α * h0
      · linear_combination (-(p 1)) * hsq + cos α * h0
    rcases hd.eq_or_lt with hd | hd
    · exact absurd (e.trans (by ext i; fin_cases i <;> simp [rayPoint, ← hd])) hp
    · exact ⟨_, hd, e⟩
  have hne0 : ∀ i t, P i t ≠ 0 := fun i t h => by
    have := hP i t
    rw [h, norm_zero] at this
    linarith
  have hdet : ∀ᶠ β in 𝓝 α, ∀ i, ∀ t ∈ Icc 0 (2 * π),
      planeDet (rayPoint β 1) (P i t) ≠ 0 ∨ dot β (P i t) < 0 ∨
        planeDet (deriv (P i) t) (P i t) ≠ 0 := by
    refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t _ => ?_
    have hc : Continuous fun z : ℝ × ℝ => P i z.2 := (P.contDiff i).continuous.comp continuous_snd
    have hd : Continuous fun z : ℝ × ℝ => deriv (P i) z.2 :=
      (((P.contDiff i).of_le (by norm_num) : ContDiff ℝ 1 (P i)).continuous_deriv le_rfl).comp
        continuous_snd
    have c1 : Continuous fun z : ℝ × ℝ => planeDet (rayPoint z.1 1) (P i z.2) := by
      unfold planeDet rayPoint
      simp only [one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop
    have c2 : Continuous fun z : ℝ × ℝ => dot z.1 (P i z.2) := by
      simp only [dot]
      fun_prop
    have c3 : Continuous fun z : ℝ × ℝ => planeDet (deriv (P i) z.2) (P i z.2) := by
      unfold planeDet
      fun_prop
    by_cases h0 : planeDet (rayPoint α 1) (P i t) = 0 ∧ 0 ≤ dot α (P i t)
    · filter_upwards [c3.continuousAt.eventually_ne
        ((hray i t (honα _ (hne0 i t) h0.1 h0.2)).1)] with z hz
      exact Or.inr (Or.inr hz)
    · rcases not_and_or.1 h0 with h | h
      · filter_upwards [c1.continuousAt.eventually_ne (x := (α, t)) h] with z hz
        exact Or.inl hz
      · filter_upwards [c2.continuousAt.eventually_lt (x₀ := (α, t)) continuousAt_const
          (not_le.1 h)] with z hz
        exact Or.inr (Or.inl hz)
  have hcr : ∀ᶠ β in 𝓝 α, ∀ c ∈ P.crossings,
      planeDet (rayPoint β 1) c ≠ 0 ∨ dot β c < 0 := by
    refine P.finite_crossings.eventually_all.2 fun c hc => ?_
    obtain ⟨i, -, t, -, ht, -, -⟩ := id hc
    have c1 : Continuous fun β : ℝ => planeDet (rayPoint β 1) c := by
      unfold planeDet rayPoint
      simp only [one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop
    have c2 : Continuous fun β : ℝ => dot β c := by
      simp only [dot]
      fun_prop
    by_cases h : planeDet (rayPoint α 1) c = 0
    · by_cases h' : dot α c < 0
      · filter_upwards [c2.continuousAt.eventually_lt continuousAt_const h'] with β hβ
        exact Or.inr hβ
      · subst ht
        exact absurd hc (hray i t (honα _ (hne0 i t) h (not_lt.1 h'))).2
    · filter_upwards [c1.continuousAt.eventually_ne h] with β hβ
      exact Or.inl hβ
  filter_upwards [hdet, hcr] with β h1 h2
  intro i t ht
  obtain ⟨hd0, hd1⟩ := hon β _ ht
  refine ⟨?_, fun hc => (h2 _ hc).elim (fun h => h hd0) fun h => absurd hd1 (not_le.2 h)⟩
  have hper : Function.Periodic (fun t => (deriv (P i) t, P i t)) (2 * π) := fun u =>
    Prod.ext (deriv_periodic P i u) (P.periodic' i u)
  obtain ⟨u, hu, e⟩ := hper.exists_mem_Ico₀ (by positivity) t
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  change deriv (P i) t = deriv (P i) u at e1
  change P i t = P i u at e2
  rw [e1, e2]
  rw [e2] at hd0 hd1
  exact ((h1 i u (Ico_subset_Icc_self hu)).resolve_left (fun h => h hd0)).resolve_left
    (not_lt.2 hd1)

/-! ### The auxiliary curves are a loop along the ray -/

/-- The three curves are a loop along the ray for a diagram that the two rays meet well. -/
theorem isRayLoop_rayLoopCurves (P : PlaneDiagram k) (hP : ∀ i t, 1 < ‖P i t‖ ∧ ‖P i t‖ < 2)
    {α δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hα : MeetsWell P α)
    (hβ : MeetsWell P (α - 2 * δ)) :
    IsRayLoop P α (rayLoopCurves α δ) (arccos (5 / 6)) (arccos (-(5 / 9))) := by
  let S := rayLoopCurves α δ
  let sh : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := fun a t => vertProj (S a t)
  have hdiff : ∀ a t, DifferentiableAt ℝ (S a) t := fun a t =>
    ((contDiff_rayLoopCurves α δ a).of_le (by norm_num) : ContDiff ℝ 1 (S a)).differentiable
      one_ne_zero t
  have hsh : ∀ a t, deriv (sh a) t = vertProj (deriv (S a) t) := fun a t =>
    Diagram.deriv_vertProj_comp (hdiff a t)
  have hne : ∀ a t, deriv (sh a) t ≠ 0 := deriv_vertProj_rayLoopCurves_ne_zero hδ.ne' α
  have hsimple : ∀ a s t, sh a s = sh a t → SamePoint (fun _ : Fin 3 => 2 * π) (a, s) (a, t) :=
    simple_rayLoopCurves hδ hδ1 α
  have h0 : ∀ t, sh 0 t = rayPoint (loopAngle α δ t) (loopRadius t) ∧ ‖sh 0 t‖ = loopRadius t :=
    fun t => ⟨(vertProj_rayLoopCurves α δ t).1, (norm_vertProj_rayLoopCurves α δ t).1⟩
  have hmark : ∀ a : Fin 3, a ≠ 0 → ∃ ρ : ℝ, (a = 1 ∧ ρ = 1 / 2 ∨ a = 2 ∧ ρ = 3) ∧
      S a = polarCurve (fun _ => ρ) id (-3) ∧ ∀ t, sh a t = rayPoint t ρ ∧ ‖sh a t‖ = ρ := by
    intro a ha
    obtain rfl | rfl : a = 1 ∨ a = 2 := by fin_cases a <;> simp_all
    · exact ⟨1 / 2, Or.inl ⟨rfl, rfl⟩, by simp [S, rayLoopCurves], fun t =>
        ⟨(vertProj_rayLoopCurves α δ t).2.1, (norm_vertProj_rayLoopCurves α δ t).2.1⟩⟩
    · exact ⟨3, Or.inr ⟨rfl, rfl⟩, by simp [S, rayLoopCurves], fun t =>
        ⟨(vertProj_rayLoopCurves α δ t).2.2, (norm_vertProj_rayLoopCurves α δ t).2.2⟩⟩
  have hmk : ∀ (a : Fin 3) (s t : ℝ), a ≠ 0 → sh a s = sh 0 t →
      ∃ ρ : ℝ, 0 < ρ ∧ cos t = 5 / 9 * (2 - ρ) ∧ sin t ≠ 0 ∧
        (a = 1 ∧ ρ = 1 / 2 ∨ a = 2 ∧ ρ = 3) ∧
        turn S (a, s) (0, t) = -(ρ * (9 / 5 * sin t)) := by
    intro a s t ha h
    obtain ⟨ρ, hρ, hS, -⟩ := hmark a ha
    have hρ0 : 0 < ρ := by rcases hρ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    obtain ⟨hr, ht⟩ := turn_marker hρ0 hS h
    have hc : cos t = 5 / 9 * (2 - ρ) := by
      unfold loopRadius at hr
      linarith
    refine ⟨ρ, hρ0, hc, fun h0 => ?_, hρ, ht⟩
    have := sin_sq_add_cos_sq t
    rw [h0, hc] at this
    rcases hρ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num at this
  -- a meeting of the strand and the diagram
  have hUP : ∀ i s t, P i s = sh 0 t → planeDet (deriv (P i) s) (deriv (sh 0) t) ≠ 0 ∧
      P i s ∉ P.crossings := by
    intro i s t h
    obtain ⟨hb1, hb2⟩ := hP i s
    rw [h, (h0 t).2] at hb1 hb2
    have hsin : 1 / 4 < sin t ^ 2 := by
      rw [sin_sq]
      unfold loopRadius at hb1 hb2
      nlinarith
    have key : ∀ β, (∀ᶠ u in 𝓝 t, loopAngle α δ u = β) → MeetsWell P β →
        planeDet (deriv (P i) s) (deriv (sh 0) t) ≠ 0 ∧ P i s ∉ P.crossings := by
      intro β he hgood
      have hθ : loopAngle α δ t = β := he.self_of_nhds
      have hd : HasDerivAt (loopAngle α δ) 0 t :=
        (hasDerivAt_const t β).congr_of_eventuallyEq he
      have hPs : P i s = rayPoint β (loopRadius t) := by rw [h, (h0 t).1, hθ]
      obtain ⟨g1, g2⟩ := hgood i s ⟨_, loopRadius_pos t, hPs⟩
      refine ⟨fun hz => g1 ?_, g2⟩
      have hu : sh 0 = fun u => rayPoint (loopAngle α δ u) (loopRadius u) :=
        funext fun u => (h0 u).1
      rw [hu, (hasDerivAt_rayPoint (hasDerivAt_loopRadius t) hd).deriv, hθ] at hz
      simp only [planeDet, mul_zero, zero_mul, add_zero, sub_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hz
      have hsin0 : sin t ≠ 0 := fun h => by rw [h] at hsin; norm_num at hsin
      have hz' : deriv (P i) s 0 * sin β - deriv (P i) s 1 * cos β = 0 := by
        refine (mul_eq_zero.1 (?_ : 9 / 5 * sin t * _ = 0)).resolve_left
          (mul_ne_zero (by norm_num) hsin0)
        linear_combination hz
      rw [hPs]
      simp only [planeDet, rayPoint, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination loopRadius t * hz'
    exact (loopAngle_eventually hsin).elim (fun h => key α h hα) fun h => key _ h hβ
  have hPS : ∀ i a s t, P i s = sh a t → a = 0 := by
    intro i a s t h
    by_contra ha
    obtain ⟨ρ, hρ, -, hn⟩ := hmark a ha
    obtain ⟨hb1, hb2⟩ := hP i s
    rw [h, (hn t).2] at hb1 hb2
    rcases hρ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith
  have h12 : ∀ a b s t, a ≠ 0 → b ≠ 0 → sh a s = sh b t → a = b := by
    intro a b s t ha hb h
    obtain ⟨ρ, hρ, -, hn⟩ := hmark a ha
    obtain ⟨ρ', hρ', -, hn'⟩ := hmark b hb
    have e : ρ = ρ' := (hn s).2.symm.trans ((congrArg norm h).trans (hn' t).2)
    rcases hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hρ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | rfl | norm_num at e
  have hsame : ∀ a s t, sh a s = sh a t →
      SameParam (2 * π) (Sum.inr a : Fin k ⊕ Fin 3) (Sum.inr a) s t := by
    intro a s t h
    obtain ⟨-, j, hj⟩ := hsimple a s t h
    change t = s + j * (2 * π) at hj
    exact ⟨rfl, -j, by push_cast; linarith⟩
  have hturn : ∀ a b s t, turn S (a, s) (b, t) = planeDet (deriv (sh a) s) (deriv (sh b) t) := by
    intro a b s t
    rw [hsh, hsh]
    simp [turn, planeDet, vertProj]
  have hanti : ∀ u v : EuclideanSpace ℝ (Fin 2), planeDet u v = -planeDet v u := fun u v => by
    unfold planeDet
    ring
  have hV := cos_arccos (show -1 ≤ (5 / 6 : ℝ) by norm_num) (by norm_num)
  have hW := cos_arccos (show -1 ≤ (-(5 / 9) : ℝ) by norm_num) (by norm_num)
  have hVW : arccos (5 / 6) < arccos (-(5 / 9)) :=
    strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hon : ∀ t ∈ Icc (arccos (5 / 6)) (arccos (-(5 / 9))),
      loopAngle α δ t = α ∧ 0 < sin t := by
    intro t ht
    have hI : t ∈ Icc 0 π :=
      ⟨(arccos_nonneg _).trans ht.1, ht.2.trans (arccos_le_pi _)⟩
    have c1 : -(5 / 9) ≤ cos t := by
      rw [← hW]
      exact strictAntiOn_cos.antitoneOn hI ⟨arccos_nonneg _, arccos_le_pi _⟩ ht.2
    have c2 : cos t ≤ 5 / 6 := by
      rw [← hV]
      exact strictAntiOn_cos.antitoneOn ⟨arccos_nonneg _, arccos_le_pi _⟩ hI ht.1
    have hsq : 1 / 4 < sin t ^ 2 := by
      rw [sin_sq]
      nlinarith
    have hnn := sin_nonneg_of_mem_Icc hI
    exact ⟨loopAngle_eq hsq hnn, hnn.lt_of_ne fun e => by rw [← e] at hsq; norm_num at hsq⟩
  refine ⟨contDiff_rayLoopCurves α δ, periodic_rayLoopCurves α δ, fun a t h => hne a t ?_, hsimple, fun a t => ?_, ?_,
    fun a ha b => ?_, fun a ha s t s' t' h h' hiff => ?_, ?_, ?_, ?_, fun t ht a ha s h => ?_,
    fun t ht => ?_, ?_, ?_⟩
  · rw [hsh, h]
    ext i
    fin_cases i <;> simp [vertProj]
  · obtain ⟨n0, n1, n2⟩ := norm_vertProj_rayLoopCurves α δ t
    fin_cases a
    · change (-5 : ℝ) < -(9 / 2)
      norm_num
    · refine ⟨lt_of_eq_of_lt n1 (by norm_num), ?_⟩
      change (-4 : ℝ) < -3 ∧ (-3 : ℝ) < -2
      norm_num
    · refine ⟨lt_of_lt_of_eq (by norm_num) n2.symm, ?_⟩
      change (-4 : ℝ) < -3 ∧ (-3 : ℝ) < -2
      norm_num
  · refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (i | a)
      · exact (P.contDiff i).of_le (by norm_num)
      · refine contDiff_euclidean.2 fun i => ?_
        have := contDiff_euclidean.1
          ((contDiff_rayLoopCurves α δ a).of_le (by norm_num) : ContDiff ℝ 1 (S a))
        fin_cases i
        · simpa [vertProj] using this 0
        · simpa [vertProj] using this 1
    · rintro (i | a) t
      · exact P.periodic' i t
      · exact congrArg vertProj (periodic_rayLoopCurves α δ a t)
    · rintro (i | a) t
      · exact P.deriv_ne_zero' i t
      · exact hne a t
    · rintro (i | a) (j | b) s t ⟨he, hns⟩
      · exact Diagram.planeDet_ne_zero_of_linearIndependent (P.transversal' i j s t he
          fun ⟨e, hk⟩ => hns ⟨congrArg Sum.inl e, hk⟩)
      · obtain rfl := hPS i b s t he
        exact (hUP i s t he).1
      · obtain rfl := hPS j a t s he.symm
        show planeDet (deriv (sh 0) s) (deriv (P j) t) ≠ 0
        rw [hanti, neg_ne_zero]
        exact (hUP j t s he.symm).1
      · have hab : a ≠ b := fun e => by
          subst e
          exact hns (hsame a s t he)
        show planeDet (deriv (sh a) s) (deriv (sh b) t) ≠ 0
        by_cases ha : a = 0
        · subst ha
          obtain ⟨ρ, hρ0, -, hsin, -, hT⟩ := hmk b t s hab.symm he.symm
          rw [hanti, ← hturn, hT, neg_neg]
          exact mul_ne_zero hρ0.ne' (mul_ne_zero (by norm_num) hsin)
        · by_cases hb : b = 0
          · subst hb
            obtain ⟨ρ, hρ0, -, hsin, -, hT⟩ := hmk a s t ha he
            rw [← hturn, hT, neg_ne_zero]
            exact mul_ne_zero hρ0.ne' (mul_ne_zero (by norm_num) hsin)
          · exact absurd (h12 a b s t ha hb he) hab
    · have hpp : ∀ i j s t u, P i s = P j t → P i s = sh 0 u →
          SameParam (2 * π) (Sum.inl i : Fin k ⊕ Fin 3) (Sum.inl j) s t := by
        intro i j s t u h h'
        by_contra hns
        exact (hUP i s u h').2
          ⟨i, j, s, t, rfl, h.symm, fun ⟨e, hk⟩ => hns ⟨congrArg Sum.inl e, hk⟩⟩
      rintro (i | a) (j | b) (l | c) s t u e1 e2
      · rcases P.no_triple' i j l s t u e1 e2 with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
        · exact Or.inl ⟨congrArg Sum.inl e, h⟩
        · exact Or.inr (Or.inl ⟨congrArg Sum.inl e, h⟩)
        · exact Or.inr (Or.inr ⟨congrArg Sum.inl e, h⟩)
      · obtain rfl := hPS j c t u e2
        exact Or.inl (hpp i j s t u e1 (e1.trans e2))
      · obtain rfl := hPS i b s t e1
        exact Or.inr (Or.inr (hpp i l s u t (e1.trans e2) e1))
      · obtain rfl := hPS i b s t e1
        obtain rfl := hPS i c s u (e1.trans e2)
        exact Or.inr (Or.inl (hsame 0 t u e2))
      · obtain rfl := hPS j a t s e1.symm
        exact Or.inr (Or.inl (hpp j l t u s e2 e1.symm))
      · obtain rfl := hPS j a t s e1.symm
        obtain rfl := hPS j c t u e2
        exact Or.inr (Or.inr (hsame 0 s u (e1.trans e2)))
      · obtain rfl := hPS l a u s (e1.trans e2).symm
        obtain rfl := hPS l b u t e2.symm
        exact Or.inl (hsame 0 s t e1)
      · by_cases hab : a = b
        · subst hab
          exact Or.inl (hsame a s t e1)
        by_cases hbc : b = c
        · subst hbc
          exact Or.inr (Or.inl (hsame b t u e2))
        by_cases hac : a = c
        · subst hac
          exact Or.inr (Or.inr (hsame a s u (e1.trans e2)))
        rcases eq_or_ne a 0 with rfl | ha
        · exact absurd (h12 b c t u (Ne.symm hab) (Ne.symm hac) e2) hbc
        rcases eq_or_ne b 0 with rfl | hb
        · exact absurd (h12 a c s u ha (Ne.symm hbc) (e1.trans e2)) hac
        exact absurd (h12 a b s t ha hb e1) hab
  · obtain ⟨ρ, hρ, hS, hn⟩ := hmark a ha
    obtain ⟨t, hc, hb⟩ := exists_cos_eq_and_sin (c := 5 / 9 * (2 - ρ))
      (by rcases hρ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
      (by rcases hρ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num) b
    have hr : loopRadius t = ρ := by
      unfold loopRadius
      linarith
    have he : sh a (loopAngle α δ t) = sh 0 t := by rw [(hn _).1, (h0 t).1, hr]
    refine ⟨loopAngle α δ t, t, he, hb.trans ?_⟩
    obtain ⟨ρ', hρ'0, -, -, -, hT⟩ := hmk a _ t ha he
    rw [hT]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  · obtain ⟨ρ, hρ0, hc, hsin, hρ, hT⟩ := hmk a s t ha h
    obtain ⟨ρ', hρ'0, hc', hsin', hρ', hT'⟩ := hmk a s' t' ha h'
    obtain rfl : ρ = ρ' := by
      rcases hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hρ' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        first | rfl | exact absurd h1 (by decide)
    rw [hT, hT'] at hiff
    have hs : sin t' = sin t := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show sin t' ^ 2 = sin t ^ 2 by
        rw [sin_sq, sin_sq, hc, hc']) with e | e
      · exact e
      · exfalso
        rw [e] at hiff
        rcases lt_or_gt_of_ne hsin with hlt | hlt
        · have := hiff.1 (by nlinarith)
          nlinarith
        · have := hiff.2 (by nlinarith)
          nlinarith
    obtain ⟨j, hj⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (hc'.trans hc.symm) hs
    have ht : t' = t + j * (2 * π) := by linarith
    refine ⟨hsimple a s s' ?_, rfl, j, ht⟩
    refine h.trans (Eq.trans ?_ h'.symm)
    show sh 0 t = sh 0 t'
    have hr : loopRadius t' = loopRadius t := by
      unfold loopRadius
      rw [hc, hc']
    rw [(h0 t).1, (h0 t').1, hr, ht, loopAngle_add_int_mul]
  · exact ⟨hVW, by linarith [arccos_le_pi (-(5 / 9)), arccos_nonneg (5 / 6), pi_pos]⟩
  · obtain ⟨hθ, hsin⟩ := hon _ ⟨le_rfl, hVW.le⟩
    have hr : loopRadius (arccos (5 / 6)) = 1 / 2 := by
      rw [loopRadius, hV]
      norm_num
    have he : sh 1 α = sh 0 (arccos (5 / 6)) := by
      rw [(h0 _).1, hθ, hr]
      exact (vertProj_rayLoopCurves α δ α).2.1
    obtain ⟨ρ, hρ0, -, -, -, hT⟩ := hmk 1 α _ (by decide) he
    exact ⟨α, he, hT.trans_lt (by nlinarith)⟩
  · obtain ⟨hθ, hsin⟩ := hon _ ⟨hVW.le, le_rfl⟩
    have hr : loopRadius (arccos (-(5 / 9))) = 3 := by
      rw [loopRadius, hW]
      norm_num
    have he : sh 2 α = sh 0 (arccos (-(5 / 9))) := by
      rw [(h0 _).1, hθ, hr]
      exact (vertProj_rayLoopCurves α δ α).2.2
    obtain ⟨ρ, hρ0, -, -, -, hT⟩ := hmk 2 α _ (by decide) he
    exact ⟨α, he, hT.trans_lt (by nlinarith)⟩
  · obtain ⟨ρ, -, hc, -, hρ, -⟩ := hmk a s t ha h
    have hI : t ∈ Icc 0 π :=
      ⟨(arccos_nonneg _).trans ht.1.le, ht.2.le.trans (arccos_le_pi _)⟩
    rcases hρ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have := strictAntiOn_cos ⟨arccos_nonneg _, arccos_le_pi _⟩ hI ht.1
      rw [hV, hc] at this
      norm_num at this
    · have := strictAntiOn_cos hI ⟨arccos_nonneg _, arccos_le_pi _⟩ ht.2
      rw [hW, hc] at this
      norm_num at this
  · exact ⟨loopRadius t, loopRadius_pos t, (h0 t).1.trans (by rw [(hon t ht).1])⟩
  · intro t ht u hu htu
    show ‖sh 0 t‖ < ‖sh 0 u‖
    rw [(h0 t).2, (h0 u).2, loopRadius, loopRadius]
    have := strictAntiOn_cos ⟨(arccos_nonneg _).trans ht.1, ht.2.trans (arccos_le_pi _)⟩
      ⟨(arccos_nonneg _).trans hu.1, hu.2.trans (arccos_le_pi _)⟩ htu
    linarith
  · show ‖sh 0 (arccos (5 / 6))‖ < 1 ∧ 2 < ‖sh 0 (arccos (-(5 / 9)))‖
    rw [(h0 _).2, (h0 _).2, loopRadius, loopRadius, hV, hW]
    norm_num

/-- **One loop along a ray serves two diagrams.** -/
theorem exists_isRayLoop (P P₁ : PlaneDiagram k) (hP : ∀ i t, 1 < ‖P i t‖ ∧ ‖P i t‖ < 2)
    (hP₁ : ∀ i t, 1 < ‖P₁ i t‖ ∧ ‖P₁ i t‖ < 2) {N N₁ : ℕ} {α : ℝ} {x : Fin N → Fin k × ℝ}
    {x₁ : Fin N₁ → Fin k × ℝ} (hx : IsRayHits P α x) (hx₁ : IsRayHits P₁ α x₁) :
    ∃ S tV tW, IsRayLoop P α S tV tW ∧ IsRayLoop P₁ α S tV tW := by
  obtain ⟨hα, hev⟩ := hx.eventually_meetsWell (fun i t => (hP i t).1)
  obtain ⟨hα₁, hev₁⟩ := hx₁.eventually_meetsWell (fun i t => (hP₁ i t).1)
  have hc : Tendsto (fun δ : ℝ => α - 2 * δ) (𝓝[>] 0) (𝓝 α) := by
    have : Continuous fun δ : ℝ => α - 2 * δ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hI : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨δ, ⟨hδ, hδ1⟩, hβ, hβ₁⟩ := (hI.and (hc.eventually (hev.and hev₁))).exists
  exact ⟨_, _, _, isRayLoop_rayLoopCurves P hP hδ hδ1 hα hβ,
    isRayLoop_rayLoopCurves P₁ hP₁ hδ hδ1 hα₁ hβ₁⟩

end Reidemeister
