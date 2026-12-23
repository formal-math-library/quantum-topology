/-
A Morse function that closes up the handlebody of the unknot with framing one.
-/
import Canon.Lemmas.Kirby.DottedProjectivePlane
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Models.Published5.ClosingFunction.BallChart
import Canon.Models.Published5.ClosingFunction.Height
import Canon.Models.Published5.OpenHandlebody.Examples
import Canon.Published5.ClosingFunction

/-!
# The projective plane closes up the unknot with framing one

The sublevel set `{|v₂|² < 3 |v₀|² + |v₁|²}` of the function `Kirby.ProjectivePlane.height` is the
interior of the handlebody of the unknot with framing one: its part `|v₀| ≤ |v₁|` is the 2-handle
and the rest is the ball.

* `Published5.ClosedPlane.isClosingFunction`: the function closes up the handlebody.
-/

open Metric Set Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Published5.ClosedPlane

open Kirby Kirby.ProjectivePlane BallChart StandardDiagram
open Kirby.DottedProjectivePlane hiding ballMap handleMap

/-- The unknot with framing one. -/
abbrev diagram : StandardDiagram := framedUnknot (sgn true)

/-- The only 2-handle. -/
def theHandle : Fin diagram.numHandles := (0 : Fin 1)

theorem eq_theHandle (j : Fin diagram.numHandles) : j = theHandle :=
  Subsingleton.elim (α := Fin 1) _ _

/-- The map of the ball. -/
def ballMap (p : EuclideanSpace ℝ (Fin 4)) : ProjectivePlane :=
  chartInv 0 (toR4 (toDiscs (toR4.symm p)))

/-- The factor by which the second coordinate of the 2-handle is stretched. -/
def width (a : ℂ) : ℝ := √(1 + 3 * ‖a‖ ^ 2)

/-- The map `(a, b) ↦ [ā : 1 : √(1 + 3 |a|²) b]` of the 2-handle. -/
def handleMap (q : ℂ × ℂ) : ProjectivePlane :=
  chartInv 1 (toR4 (conj q.1, width q.1 • q.2))

theorem width_pos (a : ℂ) : 0 < width a := Real.sqrt_pos.2 (by positivity)

theorem contDiff_width : ContDiff ℝ ∞ width :=
  (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sqrt fun a => by positivity

theorem continuous_width : Continuous width := contDiff_width.continuous

theorem width_sq (a : ℂ) : width a ^ 2 = 1 + 3 * ‖a‖ ^ 2 := Real.sq_sqrt (by positivity)

/-! ### The sublevel set -/

/-- The sublevel set in homogeneous coordinates. -/
theorem height_mk_lt_iff (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    height (mk v) < 3 / 2 ↔ ‖v.1 2‖ ^ 2 < 3 * ‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 := by
  have h : 0 < ‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 + ‖v.1 2‖ ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 v.2
    have hk' := pow_pos (norm_pos_iff.2 hk) 2
    fin_cases k
    · have : 0 < ‖v.1 0‖ ^ 2 := hk'
      positivity
    · have : 0 < ‖v.1 1‖ ^ 2 := hk'
      positivity
    · have : 0 < ‖v.1 2‖ ^ 2 := hk'
      positivity
  rw [height_mk, div_lt_iff₀ h]
  constructor <;> intro h' <;> linarith

/-- A point with given affine coordinates. -/
theorem chartInv_toR4 (i : Fin 3) (r : ℂ × ℂ) :
    chartInv i (toR4 r) = mk ⟨vec i r, vec_ne_zero i r⟩ := by
  rw [chartInv]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- The sublevel set in the coordinates of the ball. -/
theorem height_chartInv_zero_lt_iff (r : ℂ × ℂ) :
    height (chartInv 0 (toR4 r)) < 3 / 2 ↔ ratio r < 1 := by
  rw [chartInv_toR4, height_mk_lt_iff, ratio, div_lt_one (by positivity)]
  simp [vec_zero]

/-- The sublevel set in the coordinates of the 2-handle. -/
theorem height_handleMap_lt_iff (q : ℂ × ℂ) : height (handleMap q) < 3 / 2 ↔ ‖q.2‖ < 1 := by
  rw [handleMap, chartInv_toR4, height_mk_lt_iff]
  have h : ‖width q.1 • q.2‖ ^ 2 = (1 + 3 * ‖q.1‖ ^ 2) * ‖q.2‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (width_pos _).le, width_sq]
  have h0 : 0 < 1 + 3 * ‖q.1‖ ^ 2 := by positivity
  rw [← sq_lt_one_iff₀ (norm_nonneg q.2)]
  simp only [vec_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_one, h,
    RCLike.norm_conj]
  constructor <;> intro h' <;> nlinarith

/-! ### The maps of the ball and of the 2-handle -/

/-- The attaching map in complex coordinates. -/
theorem coe_attachingMap (j : Fin diagram.numHandles) (a : Circle) (b : closedBall (0 : ℂ) 1) :
    (diagram.attachingMap j (a, b) : EuclideanSpace ℝ (Fin 4)) =
      toR4 ((√(1 + ‖(b : ℂ)‖ ^ 2))⁻¹ • (a : ℂ), (√(1 + ‖(b : ℂ)‖ ^ 2))⁻¹ • (a * b : ℂ)) :=
  coe_att true j a b

/-- The squared moduli of the points of the attaching region. -/
theorem norm_sq_attachingMap (j : Fin diagram.numHandles) (a : Circle) (b : closedBall (0 : ℂ) 1) :
    ‖(toR4.symm (diagram.attachingMap j (a, b))).1‖ ^ 2 = (1 + ‖(b : ℂ)‖ ^ 2)⁻¹ ∧
      ‖(toR4.symm (diagram.attachingMap j (a, b))).2‖ ^ 2 =
        (1 + ‖(b : ℂ)‖ ^ 2)⁻¹ * ‖(b : ℂ)‖ ^ 2 := by
  have h : 0 ≤ 1 + ‖(b : ℂ)‖ ^ 2 := by positivity
  rw [coe_attachingMap, ContinuousLinearEquiv.symm_apply_apply]
  constructor
  · rw [norm_inv_sqrt_smul h, a.norm_coe, one_pow, one_div]
  · rw [norm_inv_sqrt_smul h, norm_mul, a.norm_coe, one_mul, inv_mul_eq_div]

/-- The points of the ball in the interior of the handlebody. -/
theorem isInner_of_mem {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : Trace.ball diagram.attachingMap p ∈ diagram.openHandlebody) :
    IsInner (‖(toR4.symm p).1‖ ^ 2) (‖(toR4.symm p).2‖ ^ 2) := by
  have h1 := norm_toR4_sq (toR4.symm p)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  have h2 := mem_closedBall_zero_iff.1 p.2
  refine ⟨by positivity, by positivity,
    by nlinarith [norm_nonneg (p : EuclideanSpace ℝ (Fin 4))], ?_⟩
  rcases ((diagram.ball_mem_openHandlebody_iff p).1 hp).2 with h | ⟨j, a, b, hb, h⟩
  · left
    nlinarith [norm_nonneg (p : EuclideanSpace ℝ (Fin 4))]
  · right
    obtain ⟨e1, e2⟩ := norm_sq_attachingMap j a b
    rw [← h, e1, e2]
    have h0 : 0 < (1 + ‖(b : ℂ)‖ ^ 2)⁻¹ := by positivity
    have h3 : ‖(b : ℂ)‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).2 hb
    nlinarith

/-- The maps of the ball and of the 2-handle agree on the attaching region. -/
theorem ballMap_attachingMap (j : Fin diagram.numHandles) (a : Circle) {b : closedBall (0 : ℂ) 1}
    (hb : ‖(b : ℂ)‖ < 1) : ballMap (diagram.attachingMap j (a, b)) = handleMap (a, b) := by
  have hw : width a = 2 := by
    rw [width, a.norm_coe, show (1 : ℝ) + 3 * 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  have ha : (a : ℂ) * conj (a : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, a.norm_coe]
    simp
  rw [ballMap, coe_attachingMap, ContinuousLinearEquiv.symm_apply_apply,
    toDiscs_torus a.norm_coe hb, handleMap, hw]
  refine chartInv_eq_of_smul (a : ℂ) ?_
  rw [vec_zero, vec_one]
  simp only [Matrix.smul_cons, smul_eq_mul, mul_one, Matrix.smul_empty, ha, Complex.real_smul,
    mul_left_comm (a : ℂ)]

/-! ### The inverse map -/

/-- The normalised difference of the squared moduli of the first two coordinates. -/
def side (x : ProjectivePlane) : ℝ := (pairing x (1, 1)).re - (pairing x (0, 0)).re

theorem continuous_side : Continuous side := by
  have h : Continuous pairing := by
    refine continuous_coinduced_dom.2 (continuous_pi fun k => ?_)
    have hc : ∀ j, Continuous fun v : { v : Fin 3 → ℂ // v ≠ 0 } => v.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    exact ((hc k.1).mul (Complex.continuous_conj.comp (hc k.2))).div
      (continuous_finsetSum _ fun l _ => (hc l).mul (Complex.continuous_conj.comp (hc l)))
      fun v => sum_mul_conj_ne_zero v
  exact (Complex.continuous_re.comp ((continuous_apply _).comp h)).sub
    (Complex.continuous_re.comp ((continuous_apply _).comp h))

/-- The sign of the difference in homogeneous coordinates. -/
theorem side_mk (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    (side (mk v) ≤ 0 ↔ ‖v.1 1‖ ≤ ‖v.1 0‖) ∧ (0 ≤ side (mk v) ↔ ‖v.1 0‖ ≤ ‖v.1 1‖) := by
  have h0 : ∀ k, (pairing (mk v) (k, k)).re = ‖v.1 k‖ ^ 2 / ∑ l, ‖v.1 l‖ ^ 2 := fun k => by
    show (v.1 k * conj (v.1 k) / ∑ l, v.1 l * conj (v.1 l)).re = _
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_div, Complex.ofReal_re]
  have h : 0 < ∑ l, ‖v.1 l‖ ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 v.2
    exact Finset.sum_pos' (fun _ _ => by positivity)
      ⟨k, Finset.mem_univ k, pow_pos (norm_pos_iff.2 hk) 2⟩
  rw [side, h0, h0, sub_nonpos, sub_nonneg, div_le_div_iff_of_pos_right h,
    div_le_div_iff_of_pos_right h, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The part of the sublevel set in which the first coordinate dominates. -/
theorem exists_chartInv_zero {x : ProjectivePlane} (hx : height x < 3 / 2) (hs : side x ≤ 0) :
    ∃ r : ℂ × ℂ, chartInv 0 (toR4 r) = x ∧ IsOuter (‖r.1‖ ^ 2) (ratio r) := by
  obtain ⟨v, rfl⟩ := surjective_mk x
  have hs' := (side_mk v).1.1 hs
  have h0 : mk v ∈ affine 0 := by
    rw [mk_mem_affine]
    intro h
    rw [h, norm_zero] at hs'
    rw [height_mk_lt_iff, h, le_antisymm hs' (norm_nonneg _), norm_zero] at hx
    nlinarith [sq_nonneg ‖v.1 2‖]
  have he : chartInv 0 (toR4 (toR4.symm (chartFun 0 (mk v)))) = mk v := by
    rw [ContinuousLinearEquiv.apply_symm_apply, chartInv_chartFun h0]
  refine ⟨toR4.symm (chartFun 0 (mk v)), he, by positivity, ?_, ?_, ?_⟩
  · rw [← he, chartInv_toR4, (side_mk _).1] at hs
    have : ‖(toR4.symm (chartFun 0 (mk v))).1‖ ≤ 1 := by simpa [vec_zero] using hs
    exact pow_le_one₀ (norm_nonneg _) this
  · exact div_nonneg (by positivity) (by positivity)
  · rwa [← height_chartInv_zero_lt_iff, he]

/-- The part of the sublevel set in which the second coordinate dominates. -/
theorem exists_handleMap {x : ProjectivePlane} (hx : height x < 3 / 2) (hs : 0 ≤ side x) :
    x ∈ affine 1 ∧ ∃ q : ℂ × ℂ, handleMap q = x ∧ ‖q.1‖ ≤ 1 ∧ ‖q.2‖ < 1 := by
  obtain ⟨v, rfl⟩ := surjective_mk x
  have hs' := (side_mk v).2.1 hs
  have h0 : mk v ∈ affine 1 := by
    rw [mk_mem_affine]
    intro h
    rw [h, norm_zero] at hs'
    rw [height_mk_lt_iff, h, le_antisymm hs' (norm_nonneg _), norm_zero] at hx
    nlinarith [sq_nonneg ‖v.1 2‖]
  obtain ⟨r, hr⟩ : ∃ r, chartInv 1 (toR4 r) = mk v :=
    ⟨toR4.symm (chartFun 1 (mk v)), by
      rw [ContinuousLinearEquiv.apply_symm_apply, chartInv_chartFun h0]⟩
  have he : handleMap (conj r.1, (width r.1)⁻¹ • r.2) = mk v := by
    rw [← hr, handleMap]
    have : width (conj r.1) = width r.1 := by rw [width, width, RCLike.norm_conj]
    simp only [Complex.conj_conj, this, smul_smul, mul_inv_cancel₀ (width_pos r.1).ne', one_smul]
  refine ⟨h0, _, he, ?_, ?_⟩
  · rw [← hr, chartInv_toR4, (side_mk _).2] at hs
    simpa [vec_one] using hs
  · rwa [← height_handleMap_lt_iff, he]

/-- The point of the ball over a point of the projective plane. -/
def toBall (x : ProjectivePlane) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  toUnitBall (toR4 (ofDiscs (toR4.symm (chartFun 0 x))))

/-- The point of the 2-handle over a point of the projective plane. -/
def toHandle (x : ProjectivePlane) : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
  (toUnitBall (conj (toR4.symm (chartFun 1 x)).1),
    toUnitBall ((width (toR4.symm (chartFun 1 x)).1)⁻¹ • (toR4.symm (chartFun 1 x)).2))

theorem toBall_ballMap {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : IsInner (‖(toR4.symm p).1‖ ^ 2) (‖(toR4.symm p).2‖ ^ 2)) : toBall (ballMap p) = p := by
  rw [toBall, ballMap, chartFun_chartInv, ContinuousLinearEquiv.symm_apply_apply,
    (eventually_ofDiscs_toDiscs hp).self_of_nhds, ContinuousLinearEquiv.apply_symm_apply,
    toUnitBall_coe]

theorem toHandle_handleMap (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    toHandle (handleMap (q.1, q.2)) = q := by
  have : width (conj (q.1 : ℂ)) = width q.1 := by rw [width, width, RCLike.norm_conj]
  rw [toHandle, handleMap, chartFun_chartInv, ContinuousLinearEquiv.symm_apply_apply]
  simp only [Complex.conj_conj, this, smul_smul, inv_mul_cancel₀ (width_pos _).ne', one_smul,
    toUnitBall_coe]

/-- The common inverse of the maps of the ball and of the 2-handle. -/
def toTrace (x : ProjectivePlane) : Trace diagram.attachingMap :=
  if side x ≤ 0 then Trace.ball diagram.attachingMap (toBall x)
  else Trace.handle diagram.attachingMap theHandle (toHandle x)

/-- The point of the ball over a point of the attaching region. -/
theorem toBall_handleMap (a : Circle) {b : closedBall (0 : ℂ) 1} (hb : ‖(b : ℂ)‖ < 1) :
    toBall (handleMap (a, b)) =
      ⟨_, sphere_subset_closedBall (diagram.attachingMap theHandle (a, b)).2⟩ := by
  rw [← ballMap_attachingMap theHandle a hb]
  refine toBall_ballMap
    (p := ⟨_, sphere_subset_closedBall (diagram.attachingMap theHandle (a, b)).2⟩)
    (isInner_of_mem ?_)
  rw [Trace.ball_tube]
  exact (diagram.handle_mem_openHandlebody_iff theHandle _).2 hb

/-- The points of the 2-handle where the moduli of the first two coordinates agree. -/
theorem norm_eq_one_of_side_eq_zero {a b : ℂ} (hs : side (handleMap (a, b)) = 0) : ‖a‖ = 1 := by
  have h1 := (side_mk _).1.1 ((congrArg side (chartInv_toR4 1 _)).symm.trans_le hs.le)
  have h2 := (side_mk _).2.1 (hs.ge.trans_eq (congrArg side (chartInv_toR4 1 _)))
  simp only [vec_one, Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, RCLike.norm_conj]
    at h1 h2
  exact le_antisymm h2 h1

/-- Where the moduli of the first two coordinates agree, the two formulas for the inverse agree. -/
theorem ball_toBall_eq_handle_toHandle {x : ProjectivePlane} (hx : height x < 3 / 2)
    (hs : side x = 0) : Trace.ball diagram.attachingMap (toBall x) =
      Trace.handle diagram.attachingMap theHandle (toHandle x) := by
  obtain ⟨-, ⟨a, b⟩, rfl, -, hb⟩ := exists_handleMap hx hs.ge
  have ha := norm_eq_one_of_side_eq_zero hs
  obtain ⟨a, rfl⟩ : ∃ a' : Circle, (a' : ℂ) = a := ⟨⟨a, mem_sphere_zero_iff_norm.2 ha⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b' : closedBall (0 : ℂ) 1, (b' : ℂ) = b :=
    ⟨⟨b, mem_closedBall_zero_iff.2 hb.le⟩, rfl⟩
  rw [toBall_handleMap a hb]
  have h := toHandle_handleMap (⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b)
  have h' := Trace.ball_tube diagram.attachingMap theHandle a b
  exact h'.trans (congrArg _ h.symm)

/-- The inverse where the second coordinate dominates. -/
theorem toTrace_of_nonneg {x : ProjectivePlane} (hx : height x < 3 / 2) (hs : 0 ≤ side x) :
    toTrace x = Trace.handle diagram.attachingMap theHandle (toHandle x) := by
  rw [toTrace]
  split_ifs with h
  · exact ball_toBall_eq_handle_toHandle hx (le_antisymm h hs)
  · rfl

/-- The inverse is continuous on the sublevel set. -/
theorem continuousOn_toTrace : ContinuousOn toTrace {x | height x < 3 / 2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_if_le (continuous_side.comp continuous_subtype_val) continuous_const
    (fun x hx => ContinuousAt.continuousWithinAt ?_)
    (fun x hx => ContinuousAt.continuousWithinAt ?_)
    fun x hx => ball_toBall_eq_handle_toHandle x.2 hx
  · obtain ⟨r, hr, hr'⟩ := exists_chartInv_zero x.2 hx
    refine ((Trace.continuous_ball _).comp continuous_toUnitBall).continuousAt.comp ?_
    have h1 : ContinuousAt (chartFun 0) x.1 :=
      (contMDiffAt_chartFun (hr ▸ chartInv_mem_affine 0 _)).continuousAt
    have h2 : ContinuousAt ofDiscs (toR4.symm (chartFun 0 x.1)) := by
      rw [← hr, chartFun_chartInv, ContinuousLinearEquiv.symm_apply_apply]
      exact (contDiffAt_ofDiscs hr').continuousAt
    exact toR4.continuous.continuousAt.comp (ContinuousAt.comp (g := ofDiscs) h2
      (toR4.symm.continuous.continuousAt.comp (h1.comp continuousAt_subtype_val)))
  · have h1 : ContinuousAt (fun x => toR4.symm (chartFun 1 x)) x.1 :=
      toR4.symm.continuous.continuousAt.comp
        (contMDiffAt_chartFun (exists_handleMap x.2 hx).1).continuousAt
    have h2 := h1.comp (f := Subtype.val) continuousAt_subtype_val
    have h3 : ContinuousAt (fun x : {x | height x < 3 / 2} =>
        (width (toR4.symm (chartFun 1 x)).1)⁻¹ • (toR4.symm (chartFun 1 x)).2) x :=
      ((continuous_width.continuousAt.comp h2.fst).inv₀ (width_pos _).ne').smul h2.snd
    exact (Trace.continuous_handle _ _).continuousAt.comp (ContinuousAt.prodMk
      (continuous_toUnitBall.continuousAt.comp (Complex.continuous_conj.continuousAt.comp h2.fst))
      (continuous_toUnitBall.continuousAt.comp h3))

/-! ### The handlebody -/

/-- The map of the ball is smooth at the inner points. -/
theorem contMDiffAt_ballMap {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsInner (‖(toR4.symm p).1‖ ^ 2) (‖(toR4.symm p).2‖ ^ 2)) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ ballMap p :=
  (contMDiff_chartInv 0 _).comp p (toR4.contDiff.contDiffAt.comp p
    ((contDiffAt_toDiscs hp).comp p toR4.symm.contDiff.contDiffAt)).contMDiffAt

/-- The map of the 2-handle is smooth. -/
theorem contMDiff_handleMap : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ handleMap := by
  have h : ContDiff ℝ ∞ fun q : ℂ × ℂ => (conj q.1, width q.1 • q.2) :=
    (Complex.conjCLE.contDiff.comp contDiff_fst).prodMk
      ((contDiff_width.comp contDiff_fst).smul contDiff_snd)
  exact (contMDiff_chartInv 1).comp (toR4.contDiff.comp h).contMDiff

/-- The first coordinate dominates on the ball. -/
theorem side_ballMap_nonpos {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsInner (‖(toR4.symm p).1‖ ^ 2) (‖(toR4.symm p).2‖ ^ 2)) : side (ballMap p) ≤ 0 := by
  rw [ballMap, chartInv_toR4, (side_mk _).1]
  simpa [vec_zero] using (sq_le_one_iff₀ (norm_nonneg _)).1 (isOuter_toDiscs hp).2.1

/-- The second coordinate dominates on the 2-handle. -/
theorem side_handleMap_nonneg {q : ℂ × ℂ} (hq : ‖q.1‖ ≤ 1) : 0 ≤ side (handleMap q) := by
  rw [handleMap, chartInv_toR4, (side_mk _).2]
  simpa [vec_one] using hq

/-- The maps exhibit the interior of the handlebody, which is the sublevel set. -/
theorem isOpenHandlebodyEmbedding :
    diagram.IsOpenHandlebodyEmbedding ballMap (fun _ => handleMap) ∧
      diagram.handlebodyImage ballMap (fun _ => handleMap) = {x | height x < 3 / 2} := by
  refine diagram.isOpenHandlebodyEmbedding_of_inverse (ψ := toTrace)
    (isOpen_lt contMDiff_height.continuous continuous_const)
    (fun p hp => (contMDiffAt_ballMap (isInner_of_mem hp)).continuousAt.continuousWithinAt)
    (fun j q _ => contMDiff_handleMap.continuous.continuousWithinAt)
    (fun j a b hb => ballMap_attachingMap j a hb) continuousOn_toTrace (fun p hp => ?_)
    (fun j q hq => ?_) fun x hx => ?_
  · have h := isInner_of_mem hp
    refine ⟨(height_chartInv_zero_lt_iff _).2 (isOuter_toDiscs h).2.2.2, ?_⟩
    rw [toTrace, if_pos (side_ballMap_nonpos h), toBall_ballMap h]
  · have h := (height_handleMap_lt_iff (q.1, q.2)).2 hq
    refine ⟨h, ?_⟩
    rw [toTrace_of_nonneg h (side_handleMap_nonneg (mem_closedBall_zero_iff.1 q.1.2)),
      toHandle_handleMap, eq_theHandle j]
  · rcases le_or_gt 0 (side x) with hs | hs
    · obtain ⟨-, q, rfl, h1, h2⟩ := exists_handleMap hx hs
      exact Or.inr ⟨theHandle, (⟨q.1, mem_closedBall_zero_iff.2 h1⟩,
        ⟨q.2, mem_closedBall_zero_iff.2 h2.le⟩),
        (diagram.handle_mem_openHandlebody_iff _ _).2 h2, rfl⟩
    · obtain ⟨r, rfl, hr⟩ := exists_chartInv_zero hx hs.le
      have h1 : ‖r.1‖ < 1 := by
        have := mt (side_mk ⟨vec 0 r, vec_ne_zero 0 r⟩).2.2
          (not_le.2 ((congrArg side (chartInv_toR4 0 r)).symm.trans_lt hs))
        simpa [vec_zero] using this
      have h2 : ‖toR4 (ofDiscs r)‖ < 1 := by
        rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_toR4_sq]
        exact norm_sq_ofDiscs_lt_one hr h1
      refine Or.inl ⟨⟨_, mem_closedBall_zero_iff.2 h2.le⟩,
        (diagram.ball_mem_openHandlebody_iff _).2 ⟨?_, Or.inl h2⟩, ?_⟩
      · rintro _ ⟨i, -⟩
        exact i.2.elim
      · show ballMap (toR4 (ofDiscs r)) = _
        rw [ballMap, ContinuousLinearEquiv.symm_apply_apply, toDiscs_ofDiscs hr]

/-- The map of the ball is a local diffeomorphism at the inner points. -/
theorem bijective_mfderiv_ballMap {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsInner (‖(toR4.symm p).1‖ ^ 2) (‖(toR4.symm p).2‖ ^ 2)) :
    Function.Bijective (mfderiv (𝓡 4) (𝓡 4) ballMap p) := by
  have hg : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      (fun x => toR4 (ofDiscs (toR4.symm (chartFun 0 x)))) (ballMap p) := by
    have h1 : ContDiffAt ℝ ∞ (fun y => toR4 (ofDiscs (toR4.symm y))) (chartFun 0 (ballMap p)) := by
      refine toR4.contDiff.contDiffAt.comp _ (ContDiffAt.comp (g := ofDiscs) _ ?_
        toR4.symm.contDiff.contDiffAt)
      rw [ballMap, chartFun_chartInv, ContinuousLinearEquiv.symm_apply_apply]
      exact contDiffAt_ofDiscs (isOuter_toDiscs hp)
    exact h1.contMDiffAt.comp _ (contMDiffAt_chartFun (chartInv_mem_affine 0 _))
  refine Manifold.bijective_mfderiv_of_leftInverse
    ((contMDiffAt_ballMap hp).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)) ?_ rfl
  filter_upwards [toR4.symm.continuous.continuousAt.eventually (eventually_ofDiscs_toDiscs hp)]
    with q hq
  rw [ballMap, chartFun_chartInv, ContinuousLinearEquiv.symm_apply_apply, hq,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The map of the 2-handle is a local diffeomorphism. -/
theorem bijective_mfderiv_handleMap (q : ℂ × ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) handleMap q) := by
  have hg : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ (fun x => (conj (toR4.symm (chartFun 1 x)).1,
      (width (toR4.symm (chartFun 1 x)).1)⁻¹ • (toR4.symm (chartFun 1 x)).2)) (handleMap q) := by
    have h1 : ContDiff ℝ ∞ fun r : ℂ × ℂ => (conj r.1, (width r.1)⁻¹ • r.2) :=
      (Complex.conjCLE.contDiff.comp contDiff_fst).prodMk
        (((contDiff_width.inv fun a => (width_pos a).ne').comp contDiff_fst).smul contDiff_snd)
    exact (h1.comp toR4.symm.contDiff).contMDiff.contMDiffAt.comp _
      (contMDiffAt_chartFun (chartInv_mem_affine 1 _))
  refine Manifold.bijective_mfderiv_of_leftInverse
    ((contMDiff_handleMap q).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall fun q => ?_) (by simp)
  have : width (conj q.1) = width q.1 := by rw [width, width, RCLike.norm_conj]
  simp only [handleMap, chartFun_chartInv, ContinuousLinearEquiv.symm_apply_apply,
    Complex.conj_conj, this, smul_smul, inv_mul_cancel₀ (width_pos _).ne', one_smul]

/-- The map of the ball preserves orientation at the origin. -/
theorem preservesAt_ballMap_zero :
    (Manifold.Orientation.euclidean 4).PreservesAt orientation ballMap 0 := by
  obtain ⟨A, hA, h⟩ := exists_hasFDerivAt_toDiscs
  have h0 : HasFDerivAt toDiscs (A.restrictScalars ℝ) (toR4.symm 0) := by rwa [map_zero]
  have h1 : HasFDerivAt (fun p => toR4 (toDiscs (toR4.symm p))) ((toR4 : ℂ × ℂ →L[ℝ] _).comp
      ((A.restrictScalars ℝ).comp (toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ))) 0 :=
    toR4.hasFDerivAt.comp 0 (h0.comp 0 toR4.symm.hasFDerivAt)
  refine (preservesAt_chartInv 0 _).comp (f := fun p => toR4 (toDiscs (toR4.symm p)))
    (Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (mfderiv_eq_fderiv.trans h1.fderiv) ?_)
    ((contMDiff_chartInv 0 _).mdifferentiableAt (by simp))
    h1.differentiableAt.mdifferentiableAt
  change 0 < LinearMap.det ((toR4.toLinearEquiv : (ℂ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
    ((A : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ).restrictScalars ℝ) ∘ₗ
      (toR4.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ))
  rw [LinearMap.det_conj]
  refine lt_of_le_of_ne (det_restrictScalars_nonneg _) (Ne.symm ?_)
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot]
  exact hA

/-- The map of the ball preserves orientation. -/
theorem preservesAt_ballMap {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) :
    (Manifold.Orientation.euclidean 4).PreservesAt orientation ballMap p := by
  have h : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsInner (‖(toR4.symm q).1‖ ^ 2) (‖(toR4.symm q).2‖ ^ 2) := fun q hq => by
    have h1 := norm_toR4_sq (toR4.symm q)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    have h2 := (sq_lt_one_iff₀ (norm_nonneg q)).2 (mem_ball_zero_iff.1 hq)
    exact ⟨by positivity, by positivity, by linarith, Or.inl (by linarith)⟩
  exact Manifold.Orientation.PreservesAt.of_isPreconnected (convex_ball 0 1).isPreconnected
    (fun q hq => (contMDiffAt_ballMap (h q hq)).of_le (by simp))
    (fun q hq => bijective_mfderiv_ballMap (h q hq)) (mem_ball_self one_pos)
    preservesAt_ballMap_zero (mem_ball_zero_iff.2 hp)

/-- The maps exhibit the interior of the handlebody in the projective plane. -/
theorem isHandlebodyEmbedding :
    diagram.IsHandlebodyEmbedding orientation ballMap fun _ => handleMap where
  isOpenHandlebodyEmbedding := isOpenHandlebodyEmbedding.1
  ball p hp := ⟨(contMDiffAt_ballMap (isInner_of_mem hp)).contMDiffWithinAt, _,
    ((contMDiffAt_ballMap (isInner_of_mem hp)).mdifferentiableAt
      (by simp)).hasMFDerivAt.hasMFDerivWithinAt, bijective_mfderiv_ballMap (isInner_of_mem hp)⟩
  handle j q _ := ⟨(contMDiff_handleMap _).contMDiffWithinAt, _,
    ((contMDiff_handleMap _).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt,
    bijective_mfderiv_handleMap _⟩
  preservesAt p hp _ := preservesAt_ballMap hp

/-! ### The Morse function -/

/-- The function on the 2-handle. -/
theorem height_handleMap (q : ℂ × ℂ) : height (handleMap q) =
    (1 + 2 * ‖q.2‖ ^ 2 + 6 * ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2) /
      (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + 3 * ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2) := by
  have h : ‖width q.1 • q.2‖ ^ 2 = (1 + 3 * ‖q.1‖ ^ 2) * ‖q.2‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (width_pos _).le, width_sq]
  rw [handleMap, chartInv_toR4, height_mk]
  simp only [vec_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_one, h,
    RCLike.norm_conj]
  congr 1 <;> ring

/-- The function falls along the radii of the first factor of the 2-handle. -/
theorem strictAntiOn_height {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ < 1) :
    StrictAntiOn (fun t : ℝ => height (handleMap (t * u, v))) (Icc 0 1) := by
  intro s hs t ht hst
  have hB := (sq_lt_one_iff₀ (norm_nonneg v)).2 hv
  have h2 : s ^ 2 < t ^ 2 := pow_lt_pow_left₀ hst hs.1 two_ne_zero
  simp only [height_handleMap, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 hB)]

/-- The function rises along the radii of the second factor of the 2-handle. -/
theorem strictMonoOn_height {u v : ℂ} (hv : ‖v‖ = 1) :
    StrictMonoOn (fun t : ℝ => height (handleMap (u, t * v))) (Ico 0 1) := by
  intro s hs t ht hst
  have h2 : s ^ 2 < t ^ 2 := pow_lt_pow_left₀ hst hs.1 two_ne_zero
  simp only [height_handleMap, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h3 : 0 < (t ^ 2 - s ^ 2) * ((1 + 3 * ‖u‖ ^ 2) * (1 + 2 * ‖u‖ ^ 2)) := by
    have := sub_pos.2 h2
    positivity
  nlinarith

/-- The critical points of a given index. -/
theorem setOf_index (i : Fin 3) : {x | Manifold.IsCriticalPoint (𝓡 4) height x ∧
    Manifold.morseIndexB (𝓡 4) height x = 2 * i} = {chartInv i 0} := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨j, rfl⟩ := isCriticalPoint_height_iff.1 hx
    rw [morseIndexB_height] at h
    rw [show j = i from Fin.ext (by omega)]
    rfl
  · rintro rfl
    exact ⟨isCriticalPoint_height_iff.2 ⟨i, rfl⟩, morseIndexB_height i⟩

/-- The function closes up the handlebody of the unknot with framing one. -/
theorem isClosingFunction :
    diagram.IsClosingFunction orientation ballMap (fun _ => handleMap) height (3 / 2) where
  isHandlebodyEmbedding := isHandlebodyEmbedding
  contMDiff := contMDiff_height
  nondegenerate x hx := by
    obtain ⟨i, rfl⟩ := isCriticalPoint_height_iff.1 hx
    exact isNondegenerateCriticalPointB_height i
  setOf_lt := isOpenHandlebodyEmbedding.2.symm
  lt_of_index_lt x y hx hy := by
    obtain ⟨i, rfl⟩ := isCriticalPoint_height_iff.1 hx
    obtain ⟨j, rfl⟩ := isCriticalPoint_height_iff.1 hy
    rw [morseIndexB_height, morseIndexB_height, height_chartInv_zero, height_chartInv_zero]
    fin_cases i <;> fin_cases j <;> simp [level]
  lt_of_three_le x hx := by
    obtain ⟨i, rfl⟩ := isCriticalPoint_height_iff.1 hx
    rw [morseIndexB_height, height_chartInv_zero]
    fin_cases i <;> norm_num [level]
  encard_zero := (congrArg encard (setOf_index 0)).trans (encard_singleton _)
  encard_one := by
    rw [show diagram.dotted = ∅ from rfl, encard_empty, encard_eq_zero]
    refine eq_empty_of_forall_notMem fun x ⟨hx, h⟩ => ?_
    obtain ⟨i, rfl⟩ := isCriticalPoint_height_iff.1 hx
    rw [morseIndexB_height] at h
    omega
  mem_ball x hx h := by
    obtain ⟨i, rfl⟩ := isCriticalPoint_height_iff.1 hx
    rw [morseIndexB_height] at h
    rw [show i = 0 from Fin.ext (by simp; omega)]
    refine ⟨⟨0, mem_closedBall_self zero_le_one⟩, by simp, (diagram.ball_mem_openHandlebody_iff _).2
      ⟨?_, Or.inl (by simp)⟩, ?_⟩
    · rintro _ ⟨i, -⟩
      exact i.2.elim
    · simp [ballMap, toDiscs, ← Prod.zero_eq_mk]
  setOf_two := by
    refine (setOf_index 1).trans ?_
    have : Nonempty (Fin diagram.numHandles) := ⟨theHandle⟩
    rw [range_const, handleMap]
    simp [← Prod.zero_eq_mk]
  strictAntiOn _ _ _ := strictAntiOn_height
  strictMonoOn _ _ _ _ := strictMonoOn_height
  encard_four := (congrArg encard (setOf_index 2)).trans (encard_singleton _)

end Published5.ClosedPlane

end
