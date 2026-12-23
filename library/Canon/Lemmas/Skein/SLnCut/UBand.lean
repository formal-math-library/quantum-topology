/-
Bands of arcs along nested turns at a wall.
-/
import Canon.Lemmas.Skein.SLnCut.UTurn
import Canon.Lemmas.Skein.SLnCut.FanTangle

/-!
# Bands of arcs in the coordinates of nested turns

An arc given by its size, its time along the turns and its height has the point
`Skein.WallTangle.uMap`.  Its velocity vanishes in no plane projection while the time moves, so
sizes without coincidences give bands.

## Main definitions

* `Skein.WallTangle.uMap`: the point with given coordinates and height.

## Main results

* `Skein.WallTangle.velocity_uMap_ne`: the velocity.
* `Skein.WallTangle.isArcs_uMap`: nested turns with heights form a band of arcs.
-/

open scoped ContDiff
open Set Real

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

/-- The point with the coordinates `(w, t)` of the turns for the parameter `r`, at the height
`h`. -/
def uMap (r w t h : ℝ) : ModelVec :=
  (!₂[uX r w t, w * uY t], h)

/-- The velocity of `Skein.WallTangle.uMap` for the rates `w'`, `t'` and `h'`. -/
def uMapVelocity (r w t w' t' h' : ℝ) : ModelVec :=
  (!₂[uXt r w t * t' + uXw r t * w', w' * uY t + w * (deriv uY t * t')], h')

/-- The velocity of the point with moving coordinates. -/
theorem hasDerivAt_uMap {W T H : ℝ → ℝ} {r W' T' H' u : ℝ} (hW : HasDerivAt W W' u)
    (hT : HasDerivAt T T' u) (hH : HasDerivAt H H' u) :
    HasDerivAt (fun u => uMap r (W u) (T u) (H u))
      (uMapVelocity r (W u) (T u) W' T' H') u := by
  refine HasDerivAt.prodMk ?_ hH
  have h : HasDerivAt (fun u => ![uX r (W u) (T u), W u * uY (T u)])
      ![uXt r (W u) (T u) * T' + uXw r (T u) * W',
        W' * uY (T u) + W u * (deriv uY (T u) * T')] u :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2
      ⟨hasDerivAt_uX rfl (hasDerivAt_const u r) hW hT rfl,
        hW.mul ((hasDerivAt_uY (T u)).comp u hT)⟩)
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt u h

/-- The point depends smoothly on the parameter, the coordinates and the height. -/
theorem contDiff_uMap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {R W T H : P → ℝ}
    (hR : ContDiff ℝ ∞ R) (hW : ContDiff ℝ ∞ W) (hT : ContDiff ℝ ∞ T) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ fun p => uMap (R p) (W p) (T p) (H p) := by
  refine ContDiff.prodMk ?_ hH
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_uX.comp (hR.prodMk (hW.prodMk hT))
  · exact hW.mul (contDiff_uY.comp hT)

/-- While the time moves, the velocity does not vanish in the plane. -/
theorem velocity_uMap_ne {r w t w' t' h' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : 0 < w)
    (ht : t ∈ Icc (-3 / 2 : ℝ) (3 / 2)) (ht' : t' ≠ 0) :
    (uMapVelocity r w t w' t' h').1 ≠ 0 := by
  intro h
  have h1 : uXt r w t * t' + uXw r t * w' = 0 := congrArg (fun z => z 0) h
  have h2 : w' * uY t + w * (deriv uY t * t') = 0 := congrArg (fun z => z 1) h
  have h3 : t' * (uXt r w t * uY t - uXw r t * (w * deriv uY t)) = 0 := by
    linear_combination uY t * h1 - uXw r t * h2
  exact mul_ne_zero ht' (uDet_neg hr hw ht).ne h3

/-- Coordinates and heights within the bounds give a point of the box. -/
theorem uMap_mem_box {r w t h : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : w ∈ Ioc (0 : ℝ) (5 / 4))
    (ht : t ∈ Icc (-3 / 2 : ℝ) (3 / 2)) (hh : |h| ≤ 3) : uMap r w t h ∈ box := by
  refine ⟨uX_nonneg hr hw.1 ht, fun l => ?_, hh⟩
  fin_cases l
  · show |uX r w t| ≤ 3
    rw [abs_of_nonneg (uX_nonneg hr hw.1 ht)]
    exact uX_le hr hw.2 ht
  · show |w * uY t| ≤ 3
    obtain ⟨h1, h2⟩ := uY_mem t
    rw [abs_mul, abs_of_pos hw.1]
    exact (mul_le_of_le_one_right hw.1.le (abs_le.2 ⟨h1, h2⟩)).trans (by linarith [hw.2])

/-- The ends of the turns lie on the wall. -/
theorem uMap_fst_zero_of_eq {r w t h : ℝ} (ht : t = -3 / 2 ∨ t = 3 / 2) :
    (uMap r w t h).1 0 = 0 := by
  show uX r w t = 0
  rcases ht with rfl | rfl <;> norm_num [uX_of_abs_ge, turnX_eq_of_le, turnX_eq_of_ge, abs_le]

/-- The time along the turns from the start time `t₀`. -/
def uTime (t₀ u : ℝ) : ℝ :=
  t₀ + (3 / 2 - t₀) * u

/-- The time along the turns moves at a constant rate. -/
theorem hasDerivAt_uTime (t₀ u : ℝ) : HasDerivAt (uTime t₀) (3 / 2 - t₀) u :=
  (((hasDerivAt_id u).const_mul (3 / 2 - t₀)).const_add t₀).congr_deriv (mul_one _)

/-- The time along the turns stays between its start and the end. -/
theorem uTime_mem {t₀ u : ℝ} (h₀ : t₀ ∈ Icc (-3 / 2 : ℝ) (3 / 2)) (hu : u ∈ Icc (0 : ℝ) 1) :
    uTime t₀ u ∈ Icc t₀ (3 / 2) := by
  have h1 := mul_nonneg (sub_nonneg.2 h₀.2) hu.1
  have h2 := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 h₀.2)
  rw [mem_Icc, uTime]
  constructor <;> linarith

/-- The time along the turns stays in the interval of the turns. -/
theorem uTime_mem_Icc {t₀ u : ℝ} (h₀ : t₀ ∈ Icc (-3 / 2 : ℝ) (3 / 2)) (hu : u ∈ Icc (0 : ℝ) 1) :
    uTime t₀ u ∈ Icc (-3 / 2 : ℝ) (3 / 2) :=
  ⟨h₀.1.trans (uTime_mem h₀ hu).1, (uTime_mem h₀ hu).2⟩

/-- The time along the turns is smooth. -/
theorem contDiff_uTime (t₀ : ℝ) : ContDiff ℝ ∞ (uTime t₀) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

/-- The point at the time `u` on an arc of constant size over the whole turn. -/
def uArc (r w : ℝ) (h : ℝ → ℝ) (u : ℝ) : ModelVec :=
  uMap r w (uTime (-3 / 2) u) (h (uTime (-3 / 2) u))

/-- An arc of constant size with a smooth height is smooth. -/
theorem contDiff_uArc {r w : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (uArc r w h) :=
  contDiff_uMap contDiff_const contDiff_const (contDiff_uTime _) (hh.comp (contDiff_uTime _))

/-- **Nested turns with heights that differ at the wall form a band of arcs.** -/
theorem isArcs_uMap {m : ℕ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {w : Fin m → ℝ}
    {h : Fin m → ℝ → ℝ} (hw : ∀ a, w a ∈ Ioc (0 : ℝ) (5 / 4)) (hinj : Function.Injective w)
    (hh : ∀ a, ContDiff ℝ ∞ (h a))
    (hb : ∀ a, ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), |h a t| ≤ 3)
    (hends : Function.Injective (Sum.elim (fun a => h a (-3 / 2)) fun a => h a (3 / 2))) :
    IsArcs (fun a => uArc r (w a) (h a)) (fun a => deriv (uArc r (w a) (h a))) := by
  have h₀ : (-3 / 2 : ℝ) ∈ Icc (-3 / 2 : ℝ) (3 / 2) := by norm_num
  have hd : ∀ a u, HasDerivAt (uArc r (w a) (h a)) (deriv (uArc r (w a) (h a)) u) u :=
    fun a u => ((contDiff_uArc (hh a)).differentiable (by simp) u).hasDerivAt
  have hs : uTime (-3 / 2) 0 = -3 / 2 := by norm_num [uTime]
  have he : uTime (-3 / 2) 1 = 3 / 2 := by norm_num [uTime]
  refine ⟨hd, fun a => contDiff_uArc (hh a), fun a u hu => uX_pos hr (hw a).1 ?_,
    fun a => ⟨uMap_fst_zero_of_eq (.inl hs), uMap_fst_zero_of_eq (.inr he)⟩,
    fun a u hu => uMap_mem_box hr (hw a) (uTime_mem_Icc h₀ hu) (hb a _ (uTime_mem_Icc h₀ hu)),
    fun a u hu => ?_, fun a a' u hu u' hu' he => ?_, ?_⟩
  · rw [mem_Ioo, uTime]
    constructor <;> linarith [hu.1, hu.2]
  · rw [(hd a u).unique (hasDerivAt_uMap (hasDerivAt_const u (w a)) (hasDerivAt_uTime _ u)
      (((hh a).differentiable (by simp) _).hasDerivAt.comp u (hasDerivAt_uTime _ u)))]
    exact velocity_uMap_ne hr (hw a).1 (uTime_mem_Icc h₀ hu) (by norm_num)
  · obtain ⟨e1, e2⟩ := eq_of_uX_eq_of_uY_eq hr (hw a).1 (hw a').1 (uTime_mem_Icc h₀ hu)
      (uTime_mem_Icc h₀ hu') (congrArg (fun z => z.1 0) he) (congrArg (fun z => z.1 1) he)
    refine ⟨hinj e1, ?_⟩
    simp only [uTime] at e2
    linarith
  · have e : Sum.elim (fun a => (uArc r (w a) (h a) 0).2) (fun a => (uArc r (w a) (h a) 1).2) =
        Sum.elim (fun a => h a (-3 / 2)) fun a => h a (3 / 2) := by
      funext x
      rcases x with a | a <;> simp [uArc, uMap, hs, he]
    rw [e]
    exact hends

end WallTangle

end Skein
