/-
Plane diagrams with a disc that they meet in four radial segments.
-/
import Canon.Diagram.Projection
import Canon.Knot.ConwayMutation
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneCrossings
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Model diagrams for mutation in a disc

`StandardForms.OddMutation.EightModel.stripCoord` puts coordinates on the strip `|x| < 1` in which
the figure eight is the two diagonals.  Beside its crossing, inside the unit disc of these
coordinates, a small circle may be added above or below, run in either direction; outside the disc
a ring may cross it in two points.

Nothing here mentions the notion of mutation.
-/

noncomputable section

open scoped ContDiff
open Metric Diagram Diagram.Example

namespace StandardForms.OddMutation.EightModel

/-- The plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The vertical projection of a half turn of a point of the plane at height zero. -/
def turn (a : Fin 3) (x : E2) : E2 := vertProj (Knot.halfTurn a !₂[x 0, x 1, 0])

/-- The four points, projected to the plane. -/
def corners : Set E2 := vertProj '' Knot.mutationPoints

/-- A turn is its own inverse. -/
theorem turn_turn (a : Fin 3) (x : E2) : turn a (turn a x) = x := by
  ext k; fin_cases a <;> fin_cases k <;> simp [turn, vertProj, Knot.halfTurn]

/-- A turn keeps the norm. -/
theorem norm_turn (a : Fin 3) (x : E2) : ‖turn a x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  fin_cases a <;> simp [turn, vertProj, Knot.halfTurn]

/-- The four points have both coordinates of absolute value `1/√2`. -/
theorem mem_corners_iff {x : E2} :
    x ∈ corners ↔ |x 0| = (Real.sqrt 2)⁻¹ ∧ |x 1| = (Real.sqrt 2)⁻¹ := by
  constructor
  · rintro ⟨p, ⟨h0, h1, -⟩, rfl⟩
    exact ⟨by simpa [vertProj] using h0, by simpa [vertProj] using h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨!₂[x 0, x 1, 0], ⟨by simpa using h0, by simpa using h1, by simp⟩, ?_⟩
    ext k; fin_cases k <;> simp [vertProj]

/-- The map of the plane as a linear map. -/
def turnCLM (a : Fin 3) : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := turn a
      map_add' := fun x y => by
        ext k
        fin_cases a <;> fin_cases k <;> simp [turn, vertProj, Knot.halfTurn, add_comm]
      map_smul' := fun r x => by
        ext k
        fin_cases a <;> fin_cases k <;> simp [turn, vertProj, Knot.halfTurn] }

/-! ### A figure eight with a circle beside its crossing -/

/-- Coordinates on the strip `|x| < 1` in which the figure eight is the two diagonals. -/
def stripCoord (x : E2) : E2 := !₂[x 0 / Real.sqrt (1 + x 0 ^ 2), x 1 / (1 + x 0 ^ 2)]

/-- One plus a square is positive. -/
theorem one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := by positivity

/-- The coordinates are smooth. -/
theorem contDiff_stripCoord : ContDiff ℝ ∞ stripCoord := by
  rw [contDiff_euclidean]
  intro k
  have h0 : ContDiff ℝ ∞ fun x : E2 => x 0 := contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun x : E2 => x 1 := contDiff_euclidean.1 contDiff_id 1
  fin_cases k
  · exact h0.div ((contDiff_const.add (h0.pow 2)).sqrt fun x => (one_add_sq_pos _).ne')
      fun x => (Real.sqrt_pos.2 (one_add_sq_pos _)).ne'
  · exact h1.div (contDiff_const.add (h0.pow 2)) fun x => (one_add_sq_pos _).ne'

/-- The inverse coordinates. -/
def stripInv (p : E2) : E2 := !₂[p 0 / Real.sqrt (1 - p 0 ^ 2), p 1 / (1 - p 0 ^ 2)]

/-- One minus the square of the first coordinate on the strip. -/
theorem one_sub_sq_stripCoord (x : E2) :
    1 - stripCoord x 0 ^ 2 = (1 + x 0 ^ 2)⁻¹ := by
  have hp := one_add_sq_pos (x 0)
  simp [stripCoord, div_pow, Real.sq_sqrt hp.le]
  field_simp
  ring

/-- The inverse coordinates undo the coordinates. -/
theorem stripInv_stripCoord (x : E2) : stripInv (stripCoord x) = x := by
  have hp := one_add_sq_pos (x 0)
  have hq := one_sub_sq_stripCoord x
  ext k
  fin_cases k
  · show stripCoord x 0 / Real.sqrt (1 - stripCoord x 0 ^ 2) = x 0
    rw [hq, Real.sqrt_inv]
    simp [stripCoord]
    field_simp
  · show stripCoord x 1 / (1 - stripCoord x 0 ^ 2) = x 1
    rw [hq]
    simp [stripCoord]
    field_simp

/-- The coordinates are injective. -/
theorem stripCoord_injective : Function.Injective stripCoord :=
  Function.LeftInverse.injective stripInv_stripCoord

/-- On the strip the coordinates undo their inverse. -/
theorem stripCoord_stripInv {p : E2} (hp : p 0 ^ 2 < 1) : stripCoord (stripInv p) = p := by
  have hq : 0 < 1 - p 0 ^ 2 := by linarith
  have hs := Real.sqrt_pos.2 hq
  have e : 1 + stripInv p 0 ^ 2 = (1 - p 0 ^ 2)⁻¹ := by
    simp [stripInv, div_pow, Real.sq_sqrt hq.le]
    field_simp
    ring
  ext k
  fin_cases k
  · show stripInv p 0 / Real.sqrt (1 + stripInv p 0 ^ 2) = p 0
    rw [e, Real.sqrt_inv]
    simp [stripInv]
    field_simp
  · show stripInv p 1 / (1 + stripInv p 0 ^ 2) = p 1
    rw [e]
    simp [stripInv]
    field_simp

/-- The inverse coordinates are differentiable on the strip. -/
theorem differentiableAt_stripInv {p : E2} (hp : p 0 ^ 2 < 1) : DifferentiableAt ℝ stripInv p := by
  rw [differentiableAt_euclidean]
  intro k
  have h0 : DifferentiableAt ℝ (fun x : E2 => x 0) p :=
    differentiableAt_euclidean.1 differentiableAt_id 0
  have h1 : DifferentiableAt ℝ (fun x : E2 => x 1) p :=
    differentiableAt_euclidean.1 differentiableAt_id 1
  have hq : 0 < 1 - p 0 ^ 2 := by linarith
  fin_cases k
  · have hd : DifferentiableAt ℝ (fun x : E2 => 1 - x 0 ^ 2) p :=
      (differentiableAt_const _).sub (h0.pow 2)
    exact h0.mul ((hd.sqrt hq.ne').inv (Real.sqrt_pos.2 hq).ne')
  · have hd : DifferentiableAt ℝ (fun x : E2 => 1 - x 0 ^ 2) p :=
      (differentiableAt_const _).sub (h0.pow 2)
    exact h1.mul (hd.inv hq.ne')

/-- The coordinates land in the strip. -/
theorem stripCoord_sq_lt (x : E2) : stripCoord x 0 ^ 2 < 1 := by
  have := one_sub_sq_stripCoord x
  have hp := one_add_sq_pos (x 0)
  have : (0 : ℝ) < (1 + x 0 ^ 2)⁻¹ := inv_pos.2 hp
  linarith

/-- The differential of the coordinates is injective. -/
theorem fderiv_stripCoord_injective (x : E2) : Function.Injective (fderiv ℝ stripCoord x) := by
  have h1 := fderiv_comp x (differentiableAt_stripInv (stripCoord_sq_lt x))
    (contDiff_stripCoord.differentiable (by simp) x)
  rw [show stripInv ∘ stripCoord = id from funext stripInv_stripCoord, fderiv_id] at h1
  intro v w hvw
  have := DFunLike.congr_fun h1
  rw [← ContinuousLinearMap.id_apply (R₁ := ℝ) v, ← ContinuousLinearMap.id_apply (R₁ := ℝ) w,
    this v, this w, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]

/-- The coordinates commute with the turns. -/
theorem stripCoord_turn (a : Fin 3) (x : E2) :
    stripCoord (turn a x) = turn a (stripCoord x) := by
  ext k
  fin_cases a <;> fin_cases k <;>
    simp [stripCoord, turn, vertProj, Knot.halfTurn, neg_div]

/-- The differential of the coordinates commutes with the turns. -/
theorem fderiv_stripCoord_turn (a : Fin 3) (x w : E2) :
    fderiv ℝ stripCoord (turn a x) (turn a w) =
      turn a (fderiv ℝ stripCoord x w) := by
  have hd := fun y => (contDiff_stripCoord.differentiable (by simp) y).hasFDerivAt
  have h1 := (hd (turnCLM a x)).comp x (turnCLM a).hasFDerivAt
  have h2 := (turnCLM a).hasFDerivAt.comp x (hd x)
  rw [show stripCoord ∘ turnCLM a = turnCLM a ∘ stripCoord from
    funext (stripCoord_turn a)] at h1
  exact DFunLike.congr_fun (h1.unique h2) w

/-- In the coordinates a point is on the figure eight exactly when it is on a diagonal. -/
theorem stripCoord_mem_kink_iff (x : E2) :
    stripCoord x ∈ Set.range kinkCurve ↔ |x 0| = |x 1| := by
  have hp := one_add_sq_pos (x 0)
  constructor
  · rintro ⟨t, ht⟩
    have e0 : Real.sin t = stripCoord x 0 := congrFun (congrArg WithLp.ofLp ht) 0
    have e1 : Real.sin t * Real.cos t = stripCoord x 1 := congrFun (congrArg WithLp.ofLp ht) 1
    have hc : Real.cos t ^ 2 = (1 + x 0 ^ 2)⁻¹ := by
      rw [← one_sub_sq_stripCoord, ← e0]
      linarith [Real.sin_sq_add_cos_sq t]
    rw [← sq_eq_sq_iff_abs_eq_abs]
    have h2 : stripCoord x 1 ^ 2 = stripCoord x 0 ^ 2 * (1 + x 0 ^ 2)⁻¹ := by
      rw [← e1, ← hc, ← e0]; ring
    simp [stripCoord, div_pow, Real.sq_sqrt hp.le] at h2
    field_simp at h2
    linarith
  · intro h
    have hb := stripCoord_sq_lt x
    have hs0 : -1 ≤ stripCoord x 0 := by nlinarith
    have hs1 : stripCoord x 0 ≤ 1 := by nlinarith
    set θ := Real.arcsin (stripCoord x 0) with hθ
    have hsin : Real.sin θ = stripCoord x 0 := Real.sin_arcsin hs0 hs1
    have hcos : Real.cos θ = (Real.sqrt (1 + x 0 ^ 2))⁻¹ := by
      rw [hθ, Real.cos_arcsin, one_sub_sq_stripCoord, Real.sqrt_inv]
    have hv : Real.sin θ * Real.cos θ = x 0 / (1 + x 0 ^ 2) := by
      rw [hsin, hcos]
      simp [stripCoord]
      rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt hp.le]
    rcases abs_eq_abs.1 h with e | e
    · refine ⟨θ, ?_⟩
      ext k
      fin_cases k
      · exact hsin
      · show Real.sin θ * Real.cos θ = x 1 / (1 + x 0 ^ 2)
        rw [hv, e]
    · refine ⟨Real.pi - θ, ?_⟩
      ext k
      fin_cases k
      · show Real.sin (Real.pi - θ) = _
        rw [Real.sin_pi_sub]; exact hsin
      · show Real.sin (Real.pi - θ) * Real.cos (Real.pi - θ) = x 1 / (1 + x 0 ^ 2)
        rw [Real.sin_pi_sub, Real.cos_pi_sub, mul_neg, hv, e, neg_div, neg_neg]

/-- The height of the centre of the small circle. -/
def height (u : Bool) : ℝ := if u then 1 / 2 else -(1 / 2)

/-- The direction of the small circle. -/
def turning (σ : Bool) : ℝ := if σ then 1 else -1

/-- The small circle: above or below the crossing, run in either direction. -/
def smallCircle (u σ : Bool) (t : ℝ) : E2 :=
  !₂[1 / 4 * Real.cos t, height u + turning σ * (1 / 4) * Real.sin t]

/-- The velocity of the small circle. -/
theorem hasDerivAt_smallCircle (u σ : Bool) (t : ℝ) : HasDerivAt (smallCircle u σ)
    !₂[-(1 / 4 * Real.sin t), turning σ * (1 / 4) * Real.cos t] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · simpa [smallCircle] using (Real.hasDerivAt_cos t).const_mul (1 / 4 : ℝ)
  · simpa [smallCircle] using
      ((Real.hasDerivAt_sin t).const_mul (turning σ * (1 / 4))).const_add (height u)

/-- The derivative of the small circle. -/
theorem deriv_smallCircle (u σ : Bool) (t : ℝ) : deriv (smallCircle u σ) t =
    !₂[-(1 / 4 * Real.sin t), turning σ * (1 / 4) * Real.cos t] :=
  (hasDerivAt_smallCircle u σ t).deriv

/-- The small circle is a simple closed curve. -/
theorem smallCircle_inj {u σ : Bool} {s t : ℝ} (h : smallCircle u σ s = smallCircle u σ t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : 1 / 4 * Real.cos s = 1 / 4 * Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : height u + turning σ * (1 / 4) * Real.sin s =
      height u + turning σ * (1 / 4) * Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
  refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) ?_
  rcases σ with _ | _ <;> simp [turning] at h1 <;> linarith

/-- The small circle misses the figure eight. -/
theorem kinkCurve_ne_smallCircle (u σ : Bool) (s t : ℝ) : kinkCurve s ≠ smallCircle u σ t := by
  intro h
  have h0 : Real.sin s = 1 / 4 * Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s * Real.cos s = height u + turning σ * (1 / 4) * Real.sin t :=
    congrFun (congrArg WithLp.ofLp h) 1
  have ha : |Real.sin s * Real.cos s| ≤ |1 / 4 * Real.cos t| := by
    rw [← h0, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one s)
  rw [h1] at ha
  obtain ⟨la, lb⟩ := abs_le.1 ha
  have hsq := Real.sin_sq_add_cos_sq t
  have hc : |1 / 4 * Real.cos t| = 1 / 4 * |Real.cos t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  rw [hc] at la lb
  have hcs : |Real.cos t| ^ 2 = Real.cos t ^ 2 := sq_abs _
  rcases u with _ | _ <;> rcases σ with _ | _ <;> simp [height, turning] at la lb <;>
    nlinarith [sq_nonneg (|Real.cos t| - Real.sin t), sq_nonneg (|Real.cos t| + Real.sin t)]

/-- The crossing of the figure eight is transversal. -/
theorem planeDet_kink_ne_zero {s t : ℝ} (h : kinkCurve s = kinkCurve t)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    planeDet (deriv kinkCurve s) (deriv kinkCurve t) ≠ 0 :=
  kinkPlane.planeDet_deriv_ne_zero (i := 0) (j := 0) h fun hs => hne hs.2

/-- The components of the figure eight with a circle. -/
def eightCircleCurve (u σ : Bool) (i : Fin 2) : ℝ → E2 :=
  if i = 0 then kinkCurve else smallCircle u σ

/-- Two branches of the figure eight with a circle meet only at the crossing. -/
theorem eightCircle_eq {u σ : Bool} {i j : Fin 2} {s t : ℝ}
    (h : eightCircleCurve u σ i s = eightCircleCurve u σ j t) (hne : ¬ SameParam i j s t) :
    i = 0 ∧ j = 0 ∧ kinkCurve s = kinkCurve t ∧ ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, rfl, h, fun hk => hne ⟨rfl, hk⟩⟩
  · exact absurd h (kinkCurve_ne_smallCircle u σ s t)
  · exact absurd h.symm (kinkCurve_ne_smallCircle u σ t s)
  · exact absurd ⟨rfl, smallCircle_inj h⟩ hne

/-- The figure eight, with its branch through the parameter `0` over, and a small circle. -/
def eightCircle (u σ : Bool) : PlaneDiagram 2 where
  toFun := eightCircleCurve u σ
  contDiff' i := by
    fin_cases i
    · exact contDiff_kinkCurve
    · refine contDiff_euclidean.2 fun k => ?_
      fin_cases k
      · exact contDiff_const.mul Real.contDiff_cos
      · exact contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
  periodic' i := by
    fin_cases i
    · exact periodic_kinkCurve
    · intro t; simp [eightCircleCurve, smallCircle]
  deriv_ne_zero' i t := by
    fin_cases i
    · exact deriv_kinkCurve_ne_zero t
    · show deriv (smallCircle u σ) t ≠ 0
      rw [deriv_smallCircle]
      intro h0
      have h1 : -(1 / 4 * Real.sin t) = 0 := congrFun (congrArg WithLp.ofLp h0) 0
      have h2 : turning σ * (1 / 4) * Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 1
      have := Real.sin_sq_add_cos_sq t
      rcases σ with _ | _ <;> simp [turning] at h1 h2 <;> simp [h1, h2] at this
  transversal' i j s t h hne := by
    obtain ⟨rfl, rfl, h', hne'⟩ := eightCircle_eq h hne
    exact linearIndependent_of_planeDet_ne_zero (planeDet_kink_ne_zero h' hne')
  no_triple' i j k s t v h h' := by
    by_contra hcon
    obtain ⟨h1, h2, h3⟩ := not_or.1 hcon |>.imp_right not_or.1
    obtain ⟨rfl, rfl, e, -⟩ := eightCircle_eq h h1
    obtain ⟨-, rfl, e', -⟩ := eightCircle_eq h' h2
    rcases kinkPlane.no_triple (i := 0) (j := 0) (k := 0) (s := s) (t := t) (u := v) e e' with
      ⟨-, w⟩ | ⟨-, w⟩ | ⟨-, w⟩
    exacts [h1 ⟨rfl, w⟩, h2 ⟨rfl, w⟩, h3 ⟨rfl, w⟩]
  IsOver i t := i = 0 ∧ Real.cos t = 1
  isOver_periodic' i t := by rw [Real.cos_add_two_pi]
  isOver_crossing' i s h := by
    obtain ⟨rfl, hs⟩ := h
    obtain ⟨j, t, e, hne⟩ := kinkPlane.isOver_crossing (i := 0) (s := s) hs
    exact ⟨0, t, e, fun hk => hne ⟨Subsingleton.elim _ _, hk.2⟩⟩
  isOver_xor' i j s t h hne := by
    obtain ⟨rfl, rfl, e, hne'⟩ := eightCircle_eq h hne
    simpa [kinkPlane_isOver_iff] using
      kinkPlane.isOver_xor (i := 0) (j := 0) (s := s) (t := t) e fun hk => hne' hk.2

/-- The first component is the figure eight. -/
theorem eightCircle_zero (u σ : Bool) (t : ℝ) : eightCircle u σ 0 t = kinkCurve t := rfl

/-- The only crossing is that of the figure eight. -/
theorem eightCircle_crossings (u σ : Bool) : (eightCircle u σ).crossings = {0} := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    obtain ⟨rfl, -, e, hne'⟩ := eightCircle_eq (h1.trans h2.symm) hne
    rw [Set.mem_singleton_iff, ← h1]
    exact (kinkCurve_eq_zero_iff s).2 (kinkCurve_double_point e hne').1
  · rintro rfl
    exact ⟨0, 0, 0, Real.pi, (kinkCurve_eq_zero_iff 0).2 Real.sin_zero,
      (kinkCurve_eq_zero_iff Real.pi).2 Real.sin_pi,
      fun h => not_sameParam_zero_pi 0 0 ⟨rfl, h.2⟩⟩

/-- The small circle lies in the strip. -/
theorem smallCircle_sq_lt (u σ : Bool) (t : ℝ) : smallCircle u σ t 0 ^ 2 < 1 := by
  show (1 / 4 * Real.cos t) ^ 2 < 1
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The small circle lies in the open disc. -/
theorem norm_stripInv_smallCircle (u σ : Bool) (t : ℝ) :
    ‖stripInv (smallCircle u σ t)‖ < 1 := by
  have hsq := Real.sin_sq_add_cos_sq t
  set p := smallCircle u σ t with hp
  have h0 : p 0 = 1 / 4 * Real.cos t := rfl
  have h1 : p 1 = height u + turning σ * (1 / 4) * Real.sin t := rfl
  have hq : (15 / 16 : ℝ) ≤ 1 - p 0 ^ 2 := by rw [h0]; nlinarith
  have hb : p 1 ^ 2 ≤ 9 / 16 := by
    rw [h1]
    rcases u with _ | _ <;> rcases σ with _ | _ <;> simp [height, turning] <;>
      nlinarith [sq_nonneg (Real.sin t - 1), sq_nonneg (Real.sin t + 1)]
  have ha : p 0 ^ 2 ≤ 1 / 16 := by rw [h0]; nlinarith
  have e0 : stripInv p 0 ^ 2 ≤ 1 / 15 := by
    simp only [stripInv, PiLp.toLp_apply, Matrix.cons_val_zero]
    rw [div_pow, Real.sq_sqrt (by linarith), div_le_iff₀ (by linarith)]
    linarith
  have e1 : stripInv p 1 ^ 2 ≤ 2 / 3 := by
    simp only [stripInv, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' one_pos]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

/-- The small circle lies in the image of the open disc. -/
theorem smallCircle_mem_image_ball (u σ : Bool) (t : ℝ) :
    smallCircle u σ t ∈ stripCoord '' ball 0 1 :=
  ⟨_, mem_ball_zero_iff.2 (norm_stripInv_smallCircle u σ t),
    stripCoord_stripInv (smallCircle_sq_lt u σ t)⟩

/-- The points of the figure eight with a circle. -/
theorem mem_eightCircle_iff (u σ : Bool) (q : E2) :
    q ∈ ⋃ i, Set.range (eightCircle u σ i) ↔
      q ∈ Set.range kinkCurve ∨ q ∈ Set.range (smallCircle u σ) := by
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, h⟩; fin_cases i
    exacts [Or.inl h, Or.inr h]
  · rintro (h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩]

/-- A non-zero point is on a diagonal exactly when it is on the ray through one of the four
points. -/
theorem abs_eq_iff_radial {x : E2} (hxpos : 0 < ‖x‖) :
    |x 0| = |x 1| ↔ ∃ p ∈ corners, x = ‖x‖ • p := by
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp
  have hr2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by simp [inv_pow]
  constructor
  · intro h
    refine ⟨(‖x‖⁻¹) • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]⟩
    rw [← sq_eq_sq_iff_abs_eq_abs] at h
    rw [mem_corners_iff]
    have key : ∀ k : Fin 2, x k ^ 2 * 2 = ‖x‖ ^ 2 →
        |((‖x‖⁻¹) • x) k| = (Real.sqrt 2)⁻¹ := by
      intro k hk
      rw [← abs_of_nonneg (a := (Real.sqrt 2)⁻¹) (by positivity), ← sq_eq_sq_iff_abs_eq_abs, hr2]
      simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow, ← hk]
      have hk0 : x k ≠ 0 := by
        intro e
        rw [e] at hk
        nlinarith
      field_simp
    exact ⟨key 0 (by linarith), key 1 (by linarith)⟩
  · rintro ⟨p, hp, hxp⟩
    obtain ⟨h0, h1⟩ := mem_corners_iff.1 hp
    rw [hxp]
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, h0, h1]

/-- Near the unit circle of the coordinates the figure eight with a circle is radial. -/
theorem eightCircle_radial (u σ : Bool) :
    ∃ δ > 0, ∀ x : E2, |‖x‖ - 1| < δ →
      (stripCoord x ∈ ⋃ i, Set.range (eightCircle u σ i) ↔ ∃ p ∈ corners, x = ‖x‖ • p) := by
  -- a shell that misses the small circle
  have hcont : Continuous fun t => ‖stripInv (smallCircle u σ t)‖ := by
    refine Continuous.norm (continuous_iff_continuousAt.2 fun t => ?_)
    exact (differentiableAt_stripInv (smallCircle_sq_lt u σ t)).continuousAt.comp
      (hasDerivAt_smallCircle u σ t).continuousAt
  have hper : Function.Periodic (fun t => ‖stripInv (smallCircle u σ t)‖) (2 * Real.pi) :=
    fun t => by simp [smallCircle]
  obtain ⟨t₀, -, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 0 + 2 * Real.pi)).exists_isMaxOn
    (Set.nonempty_Icc.2 (by linarith [Real.pi_pos])) hcont.continuousOn
  refine ⟨1 - ‖stripInv (smallCircle u σ t₀)‖, by linarith [norm_stripInv_smallCircle u σ t₀],
    fun x hx => ?_⟩
  have hx0 := abs_lt.1 hx
  have hxpos : 0 < ‖x‖ := by linarith [norm_nonneg (stripInv (smallCircle u σ t₀))]
  rw [mem_eightCircle_iff, stripCoord_mem_kink_iff]
  have hno : stripCoord x ∉ Set.range (smallCircle u σ) := by
    rintro ⟨t, ht⟩
    obtain ⟨t', ht', e⟩ := hper.exists_mem_Ico₀ (by positivity) t
    have : ‖x‖ ≤ ‖stripInv (smallCircle u σ t₀)‖ := by
      rw [← stripInv_stripCoord x, ← ht]
      have := hmax (Set.mem_Icc.2 ⟨ht'.1, by linarith [ht'.2]⟩)
      exact e.trans_le this
    linarith
  rw [or_iff_left hno]
  exact abs_eq_iff_radial hxpos

/-- A branch of the figure eight turned about the `a`-th axis is a branch of it. -/
def kinkShift : Fin 3 → ℝ → ℝ := ![fun t => Real.pi - t, fun t => t + Real.pi, fun t => -t]

/-- The direction of the turned branches of the figure eight. -/
def kinkSign : Fin 3 → ℤˣ := ![-1, 1, -1]

/-- A turn takes the figure eight to itself with a shifted parameter. -/
theorem kinkCurve_shift (a : Fin 3) (t : ℝ) :
    kinkCurve (kinkShift a t) = turn a (kinkCurve t) ∧
      deriv kinkCurve (kinkShift a t) =
        ((kinkSign a : ℤ) : ℝ) • turn a (deriv kinkCurve t) := by
  rw [deriv_kinkCurve, deriv_kinkCurve]
  constructor <;> ext k <;> fin_cases a <;> fin_cases k <;>
    simp [kinkShift, kinkSign, kinkCurve, kinkVelocity, turn, vertProj, Knot.halfTurn]

/-- Over and under at the crossing after a turn. -/
theorem isOver_shift (a : Fin 3) (t : ℝ) :
    Real.cos (kinkShift a t) = 1 ↔ Real.sin t = 0 ∧ (Real.cos t = 1 ↔ a = 2) := by
  have hsq := Real.sin_sq_add_cos_sq t
  fin_cases a <;> simp [kinkShift]
  · constructor
    · intro h
      exact ⟨by nlinarith, by linarith⟩
    · rintro ⟨h, h'⟩
      rcases cos_eq_one_or_neg_one_of_sin_eq_zero h with e | e
      exacts [absurd e h', by linarith]
  · constructor
    · intro h
      exact ⟨by nlinarith, by linarith⟩
    · rintro ⟨h, h'⟩
      rcases cos_eq_one_or_neg_one_of_sin_eq_zero h with e | e
      exacts [absurd e h', by linarith]
  · intro h
    nlinarith

/-- The place of the small circle after a turn. -/
def newPlace : Fin 3 → Bool → Bool := ![fun u => !u, fun u => u, fun u => !u]

/-- The direction of the small circle after a turn. -/
def newDirection : Fin 3 → Bool → Bool := ![fun σ => σ, fun σ => !σ, fun σ => !σ]

/-- The shift of the parameter of the small circle. -/
def circleShift : Fin 3 → ℝ → ℝ := ![fun t => -t, fun t => t + Real.pi, fun t => Real.pi - t]

/-- A turn takes a small circle to a small circle. -/
theorem smallCircle_shift (a : Fin 3) (u σ : Bool) (t : ℝ) :
    smallCircle (newPlace a u) (newDirection a σ) (circleShift a t) =
        turn a (smallCircle u σ t) ∧
      deriv (smallCircle (newPlace a u) (newDirection a σ)) (circleShift a t) =
        ((kinkSign a : ℤ) : ℝ) • turn a (deriv (smallCircle u σ) t) := by
  rw [deriv_smallCircle, deriv_smallCircle]
  constructor <;> ext k <;> fin_cases a <;> fin_cases k <;> cases u <;> cases σ <;>
    simp [smallCircle, newPlace, newDirection, circleShift, kinkSign, height, turning,
      turn, vertProj, Knot.halfTurn] <;>
    ring

/-! ### A ring that crosses the figure eight outside the disc -/

/-- The circle of radius `1/5` about `(1, 0)`. -/
def ringCurve (t : ℝ) : E2 := !₂[1 + 1 / 5 * Real.cos t, 1 / 5 * Real.sin t]

/-- The velocity of the ring. -/
theorem hasDerivAt_ringCurve (t : ℝ) :
    HasDerivAt ringCurve !₂[-(1 / 5 * Real.sin t), 1 / 5 * Real.cos t] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · simpa [ringCurve] using ((Real.hasDerivAt_cos t).const_mul (1 / 5 : ℝ)).const_add (1 : ℝ)
  · simpa [ringCurve] using (Real.hasDerivAt_sin t).const_mul (1 / 5 : ℝ)

/-- The derivative of the ring. -/
theorem deriv_ringCurve (t : ℝ) :
    deriv ringCurve t = !₂[-(1 / 5 * Real.sin t), 1 / 5 * Real.cos t] :=
  (hasDerivAt_ringCurve t).deriv

/-- The ring is a simple closed curve. -/
theorem ringCurve_inj {s t : ℝ} (h : ringCurve s = ringCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : 1 + 1 / 5 * Real.cos s = 1 + 1 / 5 * Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : 1 / 5 * Real.sin s = 1 / 5 * Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) (by linarith)

/-- The ring stays right of `x = 4/5`. -/
theorem four_fifths_le_ringCurve (t : ℝ) : 4 / 5 ≤ ringCurve t 0 := by
  show (4 / 5 : ℝ) ≤ 1 + 1 / 5 * Real.cos t
  linarith [Real.neg_one_le_cos t]

/-- The ring misses the origin. -/
theorem ringCurve_ne_zero (t : ℝ) : ringCurve t ≠ 0 := by
  intro h
  have := four_fifths_le_ringCurve t
  rw [h] at this
  norm_num at this

/-- Where the ring meets the figure eight it is transversal to it. -/
theorem planeDet_kink_ring {s t : ℝ} (h : kinkCurve s = ringCurve t) :
    planeDet (deriv kinkCurve s) (deriv ringCurve t) ≠ 0 := by
  have h0 : Real.sin s = 1 + 1 / 5 * Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s * Real.cos s = 1 / 5 * Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
  have hs := Real.sin_sq_add_cos_sq s
  have hlo : 4 / 5 ≤ Real.sin s := by linarith [Real.neg_one_le_cos t]
  have hc : Real.cos s ≠ 0 := by
    intro hc
    rw [hc] at hs h1
    have : Real.sin s = 1 := by nlinarith
    have := Real.sin_sq_add_cos_sq t
    nlinarith
  have e : planeDet (deriv kinkCurve s) (deriv ringCurve t) =
      Real.cos s * (2 * Real.sin s - 1 - 2 * Real.sin s ^ 3) := by
    rw [deriv_kinkCurve, deriv_ringCurve]
    simp [planeDet, kinkVelocity]
    linear_combination (-(Real.cos s)) * h0 -
      (Real.cos s * Real.cos s - Real.sin s * Real.sin s) * h1 +
      Real.sin s * Real.cos s * hs
  rw [e]
  refine mul_ne_zero hc (ne_of_lt ?_)
  nlinarith [Real.sin_le_one s, mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 (Real.sin_le_one s))]

/-- The components of the figure eight with the ring. -/
def eightRingCurve (i : Fin 2) : ℝ → E2 := if i = 0 then kinkCurve else ringCurve

/-- The figure eight with the ring, which passes over it if `b` is true and under it otherwise. -/
def eightRing (b : Bool) : PlaneDiagram 2 where
  toFun := eightRingCurve
  contDiff' i := by
    fin_cases i
    · exact contDiff_kinkCurve
    · refine contDiff_euclidean.2 fun k => ?_
      fin_cases k
      · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
      · exact contDiff_const.mul Real.contDiff_sin
  periodic' i := by
    fin_cases i
    · exact periodic_kinkCurve
    · intro t; simp [eightRingCurve, ringCurve]
  deriv_ne_zero' i t := by
    fin_cases i
    · exact deriv_kinkCurve_ne_zero t
    · show deriv ringCurve t ≠ 0
      rw [deriv_ringCurve]
      intro h0
      have h1 : -(1 / 5 * Real.sin t) = 0 := congrFun (congrArg WithLp.ofLp h0) 0
      have h2 : 1 / 5 * Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 1
      have := Real.sin_sq_add_cos_sq t
      nlinarith
  transversal' i j s t h hne := by
    refine linearIndependent_of_planeDet_ne_zero ?_
    fin_cases i <;> fin_cases j
    · exact planeDet_kink_ne_zero h fun hk => hne ⟨rfl, hk⟩
    · exact planeDet_kink_ring h
    · show planeDet (deriv ringCurve s) (deriv kinkCurve t) ≠ 0
      rw [planeDet_swap, neg_ne_zero]
      exact planeDet_kink_ring (s := t) (t := s) (Eq.symm h)
    · exact absurd ⟨rfl, ringCurve_inj h⟩ hne
  no_triple' i j k s t u h h' := by
    by_contra hcon
    obtain ⟨h1, h2, h3⟩ := not_or.1 hcon |>.imp_right not_or.1
    have origin : ∀ {x y : ℝ}, kinkCurve x = kinkCurve y →
        (¬ ∃ m : ℤ, x - y = m * (2 * Real.pi)) → kinkCurve x = 0 := fun e ne =>
      (kinkCurve_eq_zero_iff _).2 (kinkCurve_double_point e ne).1
    fin_cases i <;> fin_cases j <;> fin_cases k
    · rcases kinkPlane.no_triple (i := 0) (j := 0) (k := 0) (s := s) (t := t) (u := u) h h' with
        ⟨-, w⟩ | ⟨-, w⟩ | ⟨-, w⟩
      exacts [h1 ⟨rfl, w⟩, h2 ⟨rfl, w⟩, h3 ⟨rfl, w⟩]
    · exact ringCurve_ne_zero u
        ((h.trans h').symm.trans (origin h fun w => h1 ⟨rfl, w⟩))
    · exact ringCurve_ne_zero t (h.symm.trans (origin (h.trans h') fun w => h3 ⟨rfl, w⟩))
    · exact h2 ⟨rfl, ringCurve_inj h'⟩
    · exact ringCurve_ne_zero s (h.trans (origin h' fun w => h2 ⟨rfl, w⟩))
    · exact h3 ⟨rfl, ringCurve_inj (h.trans h')⟩
    · exact h1 ⟨rfl, ringCurve_inj h⟩
    · exact h1 ⟨rfl, ringCurve_inj h⟩
  IsOver i t := (i = 0 ∧ (Real.cos t = 1 ∨ (b = false ∧ ∃ s, ringCurve s = kinkCurve t))) ∨
    (i = 1 ∧ b = true ∧ ∃ s, kinkCurve s = ringCurve t)
  isOver_periodic' i t := by
    rw [Real.cos_add_two_pi, periodic_kinkCurve t,
      show ringCurve (t + 2 * Real.pi) = ringCurve t by simp [ringCurve]]
  isOver_crossing' i s h := by
    rcases h with ⟨rfl, hs | ⟨-, t, ht⟩⟩ | ⟨rfl, -, t, ht⟩
    · obtain ⟨j, t, e, hne⟩ := kinkPlane.isOver_crossing (i := 0) (s := s) hs
      exact ⟨0, t, e, fun hk => hne ⟨Subsingleton.elim _ _, hk.2⟩⟩
    · exact ⟨1, t, ht.symm, fun hk => absurd hk.1 (by decide)⟩
    · exact ⟨0, t, ht.symm, fun hk => absurd hk.1 (by decide)⟩
  isOver_xor' i j s t h hne := by
    fin_cases i <;> fin_cases j
    · have hz := (kinkCurve_eq_zero_iff s).2
        (kinkCurve_double_point h fun w => hne ⟨rfl, w⟩).1
      have hs : ¬ ∃ u, ringCurve u = kinkCurve s := fun ⟨u, hu⟩ =>
        ringCurve_ne_zero u (hu.trans hz)
      have ht : ¬ ∃ u, ringCurve u = kinkCurve t := fun ⟨u, hu⟩ =>
        ringCurve_ne_zero u (hu.trans (h.symm.trans hz))
      simpa [hs, ht, kinkPlane_isOver_iff] using
        kinkPlane.isOver_xor (i := 0) (j := 0) (s := s) (t := t) h fun hk => hne ⟨rfl, hk.2⟩
    · have hcos : Real.cos s ≠ 1 := fun hc => by
        have h0 : kinkCurve s = 0 := (kinkCurve_eq_zero_iff s).2
          (by nlinarith [Real.sin_sq_add_cos_sq s])
        exact ringCurve_ne_zero t (h.symm.trans h0)
      have hs : ∃ u, ringCurve u = kinkCurve s := ⟨t, h.symm⟩
      have ht : ∃ u, kinkCurve u = ringCurve t := ⟨s, h⟩
      simp [hcos, hs, ht]
    · have hcos : Real.cos t ≠ 1 := fun hc => by
        have h0 : kinkCurve t = 0 := (kinkCurve_eq_zero_iff t).2
          (by nlinarith [Real.sin_sq_add_cos_sq t])
        exact ringCurve_ne_zero s (h.trans h0)
      have ht : ∃ u, ringCurve u = kinkCurve t := ⟨s, h⟩
      have hs : ∃ u, kinkCurve u = ringCurve s := ⟨t, h.symm⟩
      simp [hcos, hs, ht]
    · exact absurd ⟨rfl, ringCurve_inj h⟩ hne

/-- The points of the figure eight with the ring. -/
theorem mem_eightRing_iff (b : Bool) (q : E2) :
    q ∈ ⋃ i, Set.range (eightRing b i) ↔
      q ∈ Set.range kinkCurve ∨ q ∈ Set.range ringCurve := by
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, h⟩; fin_cases i
    exacts [Or.inl h, Or.inr h]
  · rintro (h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩]

/-- In the coordinates the ring stays outside the disc of radius `5/4`. -/
theorem stripCoord_not_mem_ring {x : E2} (hx : ‖x‖ ≤ 5 / 4) :
    stripCoord x ∉ Set.range ringCurve := by
  rintro ⟨t, ht⟩
  have h1 := four_fifths_le_ringCurve t
  rw [ht] at h1
  have hq := one_sub_sq_stripCoord x
  have hp := one_add_sq_pos (x 0)
  have h2 : (1 + x 0 ^ 2)⁻¹ ≤ 9 / 25 := by nlinarith
  rw [inv_le_iff_one_le_mul₀ hp] at h2
  have h3 := (PiLp.norm_apply_le x 0).trans hx
  rw [Real.norm_eq_abs, abs_le] at h3
  nlinarith

/-- Near the unit circle of the coordinates the figure eight with the ring is radial. -/
theorem eightRing_radial (b : Bool) :
    ∃ δ > 0, ∀ x : E2, |‖x‖ - 1| < δ →
      (stripCoord x ∈ ⋃ i, Set.range (eightRing b i) ↔ ∃ p ∈ corners, x = ‖x‖ • p) := by
  refine ⟨1 / 4, by norm_num, fun x hx => ?_⟩
  have hx' := abs_lt.1 hx
  rw [mem_eightRing_iff, stripCoord_mem_kink_iff,
    or_iff_left (stripCoord_not_mem_ring (by linarith)), abs_eq_iff_radial (by linarith)]

/-- Of the crossings only that of the figure eight lies in the disc. -/
theorem mem_crossings_eightRing (b : Bool) {x : E2} (hx : ‖x‖ ≤ 5 / 4) :
    stripCoord x ∈ (eightRing b).crossings ↔ stripCoord x = 0 := by
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    fin_cases i
    · fin_cases j
      · rw [← h1]
        exact (kinkCurve_eq_zero_iff s).2
          (kinkCurve_double_point (h1.trans h2.symm) fun w => hne ⟨rfl, w⟩).1
      · exact absurd ⟨t, h2⟩ (stripCoord_not_mem_ring hx)
    · exact absurd ⟨s, h1⟩ (stripCoord_not_mem_ring hx)
  · intro h
    rw [h]
    exact ⟨0, 0, 0, Real.pi, (kinkCurve_eq_zero_iff 0).2 Real.sin_zero,
      (kinkCurve_eq_zero_iff Real.pi).2 Real.sin_pi,
      fun w => not_sameParam_zero_pi 0 0 ⟨rfl, w.2⟩⟩

/-- The ring does cross the figure eight. -/
theorem exists_kink_eq_ring : ∃ s t, kinkCurve s = ringCurve t := by
  obtain ⟨X, ⟨hX0, hX1⟩, hX⟩ := intermediate_value_Icc'
    (f := fun X : ℝ => X ^ 2 * (1 - X ^ 2) + (X - 1) ^ 2 - 1 / 25) (a := 4 / 5) (b := 1)
    (by norm_num) (by fun_prop) (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by norm_num, by norm_num⟩)
  simp only at hX
  refine ⟨Real.arcsin X, Real.arccos (5 * (X - 1)), ?_⟩
  have hs : Real.sin (Real.arcsin X) = X := Real.sin_arcsin (by linarith) hX1
  ext k
  fin_cases k
  · show Real.sin (Real.arcsin X) = 1 + 1 / 5 * Real.cos (Real.arccos (5 * (X - 1)))
    rw [hs, Real.cos_arccos (by linarith) (by linarith)]
    ring
  · show Real.sin (Real.arcsin X) * Real.cos (Real.arcsin X) =
      1 / 5 * Real.sin (Real.arccos (5 * (X - 1)))
    rw [hs, Real.cos_arcsin, Real.sin_arccos]
    have hA : 0 ≤ 1 - X ^ 2 := by nlinarith
    have hB : 0 ≤ 1 - (5 * (X - 1)) ^ 2 := by nlinarith
    rw [← sq_eq_sq₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)), mul_pow, mul_pow, Real.sq_sqrt hA,
      Real.sq_sqrt hB]
    linear_combination hX

/-- For every bound the ring has a point beyond it that lies off the diagonals. -/
theorem exists_ring_far (δ : ℝ) (hδ : 0 < δ) : ∃ x : E2,
    stripCoord x ∈ Set.range ringCurve ∧ 1 + δ < ‖x‖ ∧ |x 0| ≠ |x 1| := by
  set e := min (1 / 100 : ℝ) (1 / (20 * (δ + 2))) with he
  have he0 : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 / 100 := min_le_left _ _
  have he2 : e * (20 * (δ + 2)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set t := Real.arccos (-5 * e) with ht
  set p := ringCurve t with hp
  have p0 : p 0 = 1 - e := by
    show 1 + 1 / 5 * Real.cos t = 1 - e
    rw [ht, Real.cos_arccos (by linarith) (by linarith)]
    ring
  have p1 : 3 / 20 ≤ p 1 := by
    show (3 / 20 : ℝ) ≤ 1 / 5 * Real.sin t
    have hpos : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hc : Real.cos t = -5 * e := Real.cos_arccos (by linarith) (by linarith)
    have := Real.sin_sq_add_cos_sq t
    rw [hc] at this
    nlinarith
  have hq : p 0 ^ 2 < 1 := by rw [p0]; nlinarith
  have hq' : 0 < 1 - p 0 ^ 2 := by linarith
  have hq2 : 1 - p 0 ^ 2 ≤ 2 * e := by rw [p0]; nlinarith
  refine ⟨stripInv p, ⟨t, by rw [stripCoord_stripInv hq]⟩, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (stripInv p) 1)
    simp only [stripInv, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (by linarith) hq'.le), lt_div_iff₀ hq']
    nlinarith
  · intro h
    rw [← sq_eq_sq_iff_abs_eq_abs] at h
    simp only [stripInv, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, div_pow, Real.sq_sqrt hq'.le] at h
    rw [div_eq_div_iff hq'.ne' (by positivity)] at h
    have hsq : p 1 ^ 2 = p 0 ^ 2 * (1 - p 0 ^ 2) := mul_right_cancel₀ hq'.ne' (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hq2 (sq_nonneg (p 0))]

end StandardForms.OddMutation.EightModel

end
