import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Waypoint
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEye

/-!
# The frames of the legs

At an upward node the cross sections of a leg of the last waypoint keep their orientation with the
velocity, and so does every mixture of them with the frame of the eye.

## Main definitions

* `Canon.CraneYetter.legSign`: the orientation of a leg, `1` for those of the first two slots;
* `Canon.CraneYetter.legVelocity`: the velocity of a leg;
* `Canon.CraneYetter.legEye`: the frame of the eye of a leg.

## Main results

* `Canon.CraneYetter.tripleVolume_legNode`: at the node the two frames mix;
* `Canon.CraneYetter.tripleVolume_legBlend_pos`: they mix all along the leg.
-/

open Set Real Filter
open scoped Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The orientation of a leg. -/
def legSign (m : Fin 4) : ℝ := if m < 2 then 1 else -1

/-- A cross section of a leg at the node. -/
def legCross (m : Fin 4) (w : ℂ) : E := endLinear (legSection m w)

/-- The frame of the eye of a leg of velocity `c`. -/
def legEye (m : Fin 4) (c : E) : E × E :=
  (!₂[0, 0, eyeHeight], -legSign m • shadowLeft c)

/-- The volume of the velocity of a leg with a mixture of two frames, signed by the leg. -/
def legVolume (m : Fin 4) (v : ℝ) (c : E) (F G : E × E) : ℝ :=
  legSign m * tripleVolume c ((1 - v) • F.1 + v • G.1) ((1 - v) • F.2 + v • G.2)

/-- The velocity at the time `t` of a leg. -/
def legVelocity (m : Fin 4) (t : ℝ) : E :=
  let r := 1 - smoothTransition (2 * (16 * (t - (1 - turnLoss / 16))))
  !₂[r * (legAim m).1,
    -1 / 75 + ((1 - legUnshear t) * r - deriv legUnshear t * legReach t) * (1 / 75 + legRise m),
    r * (legAim m).2]

theorem legSection_zero (m : Fin 4) : legSection m 0 = 0 := by
  ext i
  fin_cases i <;> fin_cases m <;>
    simp [legSection, nodeVector, triangleLift, strandFace, Fin.insertNth, Fin.succAboveCases,
      Fin.castPred, Fin.castLT]

theorem legChart_axis (m : Fin 4) (t : ℝ) :
    legChart m (t, 0) = !₂[legReach t * (legAim m).1,
      -t / 75 + (1 - legUnshear t) * legReach t * (1 / 75 + legRise m),
      legReach t * (legAim m).2] := by
  have := legShear_aim m
  ext i
  fin_cases i <;>
    simp [legChart, legFootprint, legRiseAt, legTilt, legSection_zero, endLinear]
  linear_combination (-(1 - legUnshear t) * legReach t) * this

theorem hasDerivAt_legReach (t : ℝ) :
    HasDerivAt legReach (1 - smoothTransition (2 * (16 * (t - (1 - turnLoss / 16))))) t := by
  have h := (hasDerivAt_turnPrimitive (16 * (t - (1 - turnLoss / 16)))).comp t
    (((hasDerivAt_id t).sub_const (1 - turnLoss / 16)).const_mul 16)
  exact ((hasDerivAt_id t).sub (h.div_const 16)).congr_deriv (by simp)

theorem differentiable_legUnshear : Differentiable ℝ legUnshear :=
  ((smoothTransition.contDiff (n := 1)).comp (by fun_prop)).differentiable one_ne_zero

theorem hasDerivAt_legChart (m : Fin 4) (t : ℝ) :
    HasDerivAt (fun t => legChart m (t, 0)) (legVelocity m t) t := by
  rw [funext (legChart_axis m)]
  have hr := hasDerivAt_legReach t
  have hu := (differentiable_legUnshear t).hasDerivAt
  have h : HasDerivAt (fun t : ℝ => ![legReach t * (legAim m).1,
      -t / 75 + (1 - legUnshear t) * legReach t * (1 / 75 + legRise m),
      legReach t * (legAim m).2]) (fun i => legVelocity m t i) t := hasDerivAt_pi.2 fun i => by
    fin_cases i <;> simp [legVelocity]
    · exact hr.mul_const _
    · exact (((hasDerivAt_id t).neg.div_const 75).add
        (((hu.const_sub 1).mul hr).mul_const _)).congr_deriv (by ring)
    · exact hr.mul_const _
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

theorem deriv_legUnshear_eq_zero {t : ℝ} (h : t ≤ 2) : deriv legUnshear t = 0 := by
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
  rw [show legUnshear t = 0 from smoothTransition.zero_of_nonpos (by linarith)]
  exact smoothTransition.nonneg _

/-- Up to the time `5/4` the velocity is between the direction at the node and downwards. -/
theorem exists_legVelocity_of_le (m : Fin 4) {t : ℝ} (h : t ≤ 5 / 4) :
    ∃ a ∈ Icc (0 : ℝ) 1, legVelocity m t = a • endLinear (legDir m) + (1 - a) • !₂[0, -1 / 75, 0] ∧
      (t ≤ 31 / 32 → a = 1) := by
  refine ⟨1 - smoothTransition (2 * (16 * (t - (1 - turnLoss / 16)))), ⟨sub_nonneg.2
    (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩, ?_, fun ht => ?_⟩
  · rw [endLinear_legDir, legVelocity, deriv_legUnshear_eq_zero (by linarith),
      show legUnshear t = 0 from smoothTransition.zero_of_nonpos (by linarith)]
    ext i
    fin_cases i <;> simp
    ring
  · rw [smoothTransition.zero_of_nonpos]
    · simp
    · linarith [turnLoss_mem.2]

/-- From the time `5/4` on the velocity points straight down, not slower than at the node. -/
theorem exists_legVelocity_of_ge (m : Fin 4) {t : ℝ} (h : 5 / 4 ≤ t) :
    ∃ y, 1 / 75 ≤ y ∧ legVelocity m t = !₂[0, -y, 0] ∧ (t ≤ 2 → y = 1 / 75) := by
  have hr : smoothTransition (2 * (16 * (t - (1 - turnLoss / 16)))) = 1 :=
    smoothTransition.one_of_one_le (by linarith [turnLoss_mem.1])
  have hk : 0 ≤ 1 / 75 + legRise m := by fin_cases m <;> simp [legRise] <;> norm_num
  have hm : Monotone legUnshear := fun a b hab => smoothTransition.monotone (by linarith)
  refine ⟨1 / 75 + deriv legUnshear t * (1 / 75 + legRise m),
    le_add_of_nonneg_right (mul_nonneg hm.deriv_nonneg hk), ?_, fun ht => ?_⟩
  · rw [legVelocity, hr, legReach_of_ge (by linarith)]
    ext i
    fin_cases i <;> simp
    ring
  · rw [deriv_legUnshear_eq_zero ht]
    ring

/-- A quadratic form with positive ends is positive between them if its middle is not too
negative. -/
private theorem blend_pos {D M N L v : ℝ} (hD : 0 < D) (hM : 0 ≤ M + 2 * L)
    (hLN : L ^ 2 < D * N) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < (1 - v) ^ 2 * D + v * (1 - v) * M + v ^ 2 * N := by
  obtain ⟨h0, h1⟩ := hv
  rcases h0.eq_or_lt with rfl | h
  · simpa using hD
  have key : D * ((1 - v) ^ 2 * D - 2 * L * (v * (1 - v)) + v ^ 2 * N) =
      (D * (1 - v) - L * v) ^ 2 + v ^ 2 * (D * N - L ^ 2) := by ring
  have h2 : 0 < v ^ 2 * (D * N - L ^ 2) := mul_pos (pow_pos h 2) (by linarith)
  have h3 : 0 < (1 - v) ^ 2 * D - 2 * L * (v * (1 - v)) + v ^ 2 * N :=
    pos_of_mul_pos_right (a := D) (by nlinarith [sq_nonneg (D * (1 - v) - L * v)]) hD.le
  nlinarith [mul_nonneg (mul_nonneg h.le (sub_nonneg.2 h1)) hM]

private theorem inv_sqrt_three : (5773 / 10000 : ℝ) ≤ (√3)⁻¹ ∧ (√3)⁻¹ ≤ 5775 / 10000 := by
  have h : (0 : ℝ) < √3 := by positivity
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [le_inv_comm₀ (by norm_num) h, inv_le_comm₀ h (by norm_num)]
  constructor
  · rw [Real.sqrt_le_iff]; norm_num
  · exact Real.le_sqrt_of_sq_le (by norm_num)

/-- At the node the frame of the node mixes with that of the eye. -/
theorem tripleVolume_legNode (m : Fin 4) :
    0 < legSign m * tripleVolume (endLinear (legDir m)) (legCross m 1) (legCross m Complex.I) ∧
      0 ≤ legSign m * (tripleVolume (endLinear (legDir m)) (legCross m 1)
          (legEye m (endLinear (legDir m))).2 +
        tripleVolume (endLinear (legDir m)) (legEye m (endLinear (legDir m))).1
          (legCross m Complex.I)) := by
  obtain ⟨l, u⟩ := inv_sqrt_three
  rw [endLinear_legDir]
  fin_cases m <;>
    simp [legSign, tripleVolume, legEye, shadowLeft, eyeHeight, legCross, legAim, legRise,
      strandPlace, endLinear, legSection, nodeVector, triangleLift, strandFace, Fin.insertNth,
      Fin.succAboveCases, Fin.castPred, Fin.castLT, div_eq_mul_inv] <;>
    constructor <;> nlinarith

/-- A cross section slid along the leg until it is level under the shear. -/
private def legLevelled (m : Fin 4) (w : ℂ) : E :=
  legCross m w + (75 * legTilt m w) • endLinear (legDir m)

/-- The velocity on the bend of a leg, between the direction at the node and downwards. -/
private def legBend (m : Fin 4) (a : ℝ) : E :=
  a • !₂[(legAim m).1, legRise m, (legAim m).2] + (1 - a) • !₂[0, -1 / 75, 0]

private theorem bend_level (m : Fin 4) (a : ℝ) :
    935 / 1000000000 ≤
      legSign m * tripleVolume (legBend m a) (legLevelled m 1) (legLevelled m Complex.I) := by
  obtain ⟨l, u⟩ := inv_sqrt_three
  simp only [legLevelled, endLinear_legDir]
  fin_cases m <;>
    simp [legSign, tripleVolume, legCross, legTilt,
      legShear, legBend, legAim, legRise, strandPlace, endLinear, legSection,
      nodeVector, triangleLift, strandFace, Fin.insertNth, Fin.succAboveCases, Fin.castPred,
      Fin.castLT, div_eq_mul_inv] <;>
    ring_nf <;> linarith

private theorem bend_eye (m : Fin 4) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (4444 / 1000 - 178 / 10 * a + 19 * a ^ 2) / 1000000 ≤ legSign m *
        tripleVolume (legBend m a) (legEye m (legBend m a)).1 (legEye m (legBend m a)).2 ∧
      0 < (4444 / 1000 - 178 / 10 * a + 19 * a ^ 2) / 1000000 := by
  refine ⟨?_, by nlinarith [sq_nonneg (a - 89 / 190)]⟩
  fin_cases m <;>
    simp [legSign, tripleVolume, legEye, shadowLeft, eyeHeight, legBend, legAim, legRise,
      strandPlace] <;>
    ring_nf <;> nlinarith [ha.1, sq_nonneg a, mul_nonneg ha.1 (sub_nonneg.2 ha.2)]

private theorem bend_mix (m : Fin 4) {a L : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hL : a ≤ 2 / 5 ∧ L = (2 - 21 / 5 * a) / 1000000 ∨ 2 / 5 ≤ a ∧ L = 0) :
    0 ≤ legSign m * (tripleVolume (legBend m a) (legLevelled m 1) (legEye m (legBend m a)).2 +
      tripleVolume (legBend m a) (legEye m (legBend m a)).1 (legLevelled m Complex.I)) + 2 * L := by
  obtain ⟨l, u⟩ := inv_sqrt_three
  obtain ⟨a0, a1⟩ := ha
  have h1 := mul_nonneg a0 (sub_nonneg.2 l)
  have h2 := mul_nonneg a0 (sub_nonneg.2 a1)
  have h3 := sq_nonneg a
  simp only [legLevelled, endLinear_legDir]
  fin_cases m <;>
    simp [legSign, tripleVolume, legEye, shadowLeft, eyeHeight, legCross, legTilt,
      legShear, legBend, legAim, legRise, strandPlace, endLinear, legSection,
      nodeVector, triangleLift, strandFace, Fin.insertNth, Fin.succAboveCases, Fin.castPred,
      Fin.castLT, div_eq_mul_inv] <;>
    rcases hL with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> ring_nf <;> nlinarith

/-- On the bend the level frame mixes with that of the eye. -/
private theorem bend_pos (m : Fin 4) {a v : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < legVolume m v (legBend m a) (legLevelled m 1, legLevelled m Complex.I)
      (legEye m (legBend m a)) := by
  obtain ⟨L, hLa⟩ : ∃ L : ℝ,
      a ≤ 2 / 5 ∧ L = (2 - 21 / 5 * a) / 1000000 ∨ 2 / 5 ≤ a ∧ L = 0 := by
    rcases le_total a (2 / 5) with h | h
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · exact ⟨0, .inr ⟨h, rfl⟩⟩
  have hD := bend_level m a
  obtain ⟨hN, hN0⟩ := bend_eye m ha
  have hM := bend_mix m ha hLa
  set c := legBend m a
  set G := legEye m c
  set A := legLevelled m 1
  set B := legLevelled m Complex.I
  have e : legVolume m v c (A, B) G = (1 - v) ^ 2 * (legSign m * tripleVolume c A B) +
      v * (1 - v) * (legSign m * (tripleVolume c A G.2 + tripleVolume c G.1 B)) +
      v ^ 2 * (legSign m * tripleVolume c G.1 G.2) := by
    simp [legVolume, tripleVolume]
    ring
  rw [e]
  refine blend_pos (by linarith) hM ?_ hv
  refine lt_of_lt_of_le ?_ (mul_le_mul hD hN hN0.le (by linarith))
  rcases hLa with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> nlinarith [ha.1, sq_nonneg a]

/-- An upright leg mixes its level frame with the one of its strand and that of the eye. -/
private theorem upright_pos (m : Fin 4) {α p r : ℝ} (hα : 0 ≤ α) (hr : r ≤ p)
    (hp : p ≤ 15 / 8 * r) (h : 0 < α ∨ 0 < r) :
    0 < legSign m * tripleVolume !₂[0, -1, 0]
      (α • legLevelled m 1 + p • !₂[0, 0, 1])
      (α • legLevelled m Complex.I + (-legSign m * r) • !₂[1, 0, 0]) := by
  obtain ⟨l, u⟩ := inv_sqrt_three
  have r0 : 0 ≤ r := by linarith
  have p0 : 0 ≤ p := by linarith
  have aa := mul_nonneg hα hα
  have ar := mul_nonneg hα r0
  have hq := mul_nonneg r0 (sub_nonneg.2 hr)
  rcases r0.eq_or_lt with rfl | r1
  · obtain rfl : p = 0 := le_antisymm (by linarith) p0
    simp only [legLevelled, endLinear_legDir]
    have := mul_pos (h.resolve_right (lt_irrefl _)) (h.resolve_right (lt_irrefl _))
    fin_cases m <;>
      simp [legSign, tripleVolume, legCross, legTilt, legShear, legAim, legRise, strandPlace,
        endLinear, legSection, nodeVector, triangleLift, strandFace, Fin.insertNth,
        Fin.succAboveCases, Fin.castPred, Fin.castLT, div_eq_mul_inv] <;>
      ring_nf <;> nlinarith
  have h1 := mul_nonneg r1.le (sub_nonneg.2 hr)
  have h2 := mul_pos r1 r1
  have h3 := mul_nonneg hα (sub_nonneg.2 hr)
  have h4 := mul_nonneg hα (sub_nonneg.2 hp)
  have h5 := mul_nonneg (mul_nonneg hα hα) (sub_nonneg.2 l)
  have h6 := mul_nonneg (mul_nonneg hα p0) (sub_nonneg.2 u)
  simp only [legLevelled, endLinear_legDir]
  fin_cases m <;>
    simp [legSign, tripleVolume, legCross, legTilt, legShear, legAim, legRise, strandPlace,
      endLinear, legSection, nodeVector, triangleLift, strandFace, Fin.insertNth,
      Fin.succAboveCases, Fin.castPred, Fin.castLT, div_eq_mul_inv] <;>
    ring_nf <;> nlinarith [sq_nonneg (r - α / 200)]

/-- The cross sections of a leg before they turn, modulo the direction at the node. -/
private theorem legChart_sub_of_le (m : Fin 4) {t : ℝ} (h : t ≤ 5 / 4) (w : ℂ) :
    legChart m (t, w) - legChart m (t, 0) =
      legCross m w + (legLevel t * (75 * legTilt m w)) • endLinear (legDir m) := by
  have hk := legShear_aim m
  have hq : legQuarterTurn t = 0 := smoothTransition.zero_of_nonpos (by linarith)
  have hu : legUnshear t = 0 := smoothTransition.zero_of_nonpos (by linarith)
  rw [endLinear_legDir, legChart_axis]
  ext i
  fin_cases i <;> simp [legChart, legFootprint, legRiseAt, hq, hu, legCross]
  · left; ring
  · simp only [legTilt]
    linear_combination (-(legReach t + legLevel t * 75 * (endLinear (legSection m w) 1 +
      (legShear m).1 * endLinear (legSection m w) 0 +
      (legShear m).2 * endLinear (legSection m w) 2))) * hk
  · left; ring

/-- Near the node the slide along the leg does not change the volume. -/
private theorem node_pos (m : Fin 4) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    let c := endLinear (legDir m)
    0 < legVolume m μ c (legCross m 1, legCross m Complex.I) (legEye m c) := by
  intro c
  obtain ⟨hD, hM⟩ := tripleVolume_legNode m
  have hN : 0 < legSign m * tripleVolume c (legEye m c).1 (legEye m c).2 := by
    simp only [c, endLinear_legDir]
    fin_cases m <;> simp [legSign, tripleVolume, legEye, shadowLeft, eyeHeight, legAim, legRise,
      strandPlace] <;> norm_num
  have e : legVolume m μ c (legCross m 1, legCross m Complex.I) (legEye m c) =
      (1 - μ) ^ 2 * (legSign m * tripleVolume c (legCross m 1) (legCross m Complex.I)) +
      μ * (1 - μ) * (legSign m * (tripleVolume c (legCross m 1) (legEye m c).2 +
        tripleVolume c (legEye m c).1 (legCross m Complex.I))) +
      μ ^ 2 * (legSign m * tripleVolume c (legEye m c).1 (legEye m c).2) := by
    simp [legVolume, tripleVolume]
    ring
  rw [e]
  exact blend_pos (L := 0) hD (by linarith) (by simpa using mul_pos hD hN) hμ

/-- The volume does not see multiples of the velocity. -/
private theorem legVolume_slide (m : Fin 4) (v τ α β : ℝ) (c A B : E) (G : E × E) :
    legVolume m v c (A + α • c, B + β • c) ((1 - τ) • A + τ • G.1, (1 - τ) • B + τ • G.2) =
      legVolume m (v * τ) c (A, B) G := by
  simp [legVolume, tripleVolume]
  left; ring

/-- On an upright part the volume is that of the places across. -/
private theorem legVolume_upright (m : Fin 4) (v : ℝ) {t y : ℝ} (h : 5 / 4 ≤ t) :
    legVolume m v !₂[0, -y, 0]
        (legChart m (t, 1) - legChart m (t, 0), legChart m (t, Complex.I) - legChart m (t, 0))
        (legEye m !₂[0, -y, 0]) =
      y * (legSign m * tripleVolume !₂[0, -1, 0]
        (((1 - v) * (1 - legQuarterTurn t)) • legLevelled m 1 +
          ((1 - v) * legQuarterTurn t * (2 * tubeRadius) + v * eyeHeight) • !₂[0, 0, 1])
        (((1 - v) * (1 - legQuarterTurn t)) • legLevelled m Complex.I +
          (-legSign m * ((1 - v) * legQuarterTurn t * (2 * tubeRadius) + v * y)) •
            !₂[1, 0, 0])) := by
  have hl : legLevel t = 1 := smoothTransition.one_of_one_le (by linarith)
  have hs : (if m < 2 then -1 else 1 : ℝ) = -legSign m := by
    unfold legSign; split_ifs <;> norm_num
  have hx : ∀ w : ℂ, legChart m (t, w) 0 - legChart m (t, 0) 0 =
      (1 - legQuarterTurn t) * legLevelled m w 0 +
        legQuarterTurn t * (-legSign m * (2 * tubeRadius * w.im)) := fun w => by
    rw [legChart_axis]
    simp [legChart, legFootprint, hl, legLevelled, legCross, hs, endLinear_legDir]
    ring
  have hz : ∀ w : ℂ, legChart m (t, w) 2 - legChart m (t, 0) 2 =
      (1 - legQuarterTurn t) * legLevelled m w 2 +
        legQuarterTurn t * (2 * tubeRadius * w.re) := fun w => by
    rw [legChart_axis]
    simp [legChart, legFootprint, hl, legLevelled, legCross, endLinear_legDir]
    ring
  simp [legVolume, tripleVolume, legEye, shadowLeft, hx, hz]
  ring

/-- All along a leg its frame mixes with that of the eye, which is there from the time `1/2` on
and fades out towards the node. -/
theorem tripleVolume_legBlend_pos (m : Fin 4) {t τ v : ℝ} (ht : t ≤ 5 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτt : 1 / 2 ≤ t → τ = 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < legVolume m v (legVelocity m t)
      (legChart m (t, 1) - legChart m (t, 0), legChart m (t, Complex.I) - legChart m (t, 0))
      ((1 - τ) • legCross m 1 + τ • (legEye m (legVelocity m t)).1,
        (1 - τ) • legCross m Complex.I + τ • (legEye m (legVelocity m t)).2) := by
  obtain ⟨τ0, τ1⟩ := hτ
  obtain ⟨v0, v1⟩ := hv
  rcases le_or_gt t (5 / 4) with h | h
  · obtain ⟨a, ha, hc, ha1⟩ := exists_legVelocity_of_le m h
    rw [legChart_sub_of_le m h, legChart_sub_of_le m h]
    rcases le_or_gt (1 / 2) t with h' | h'
    · rw [hτt h']
      simp only [sub_self, zero_smul, zero_add, one_smul,
        show legLevel t = 1 from smoothTransition.one_of_one_le (by linarith), one_mul]
      rw [hc, endLinear_legDir]
      have := bend_pos m ha ⟨v0, v1⟩
      simpa only [legBend, legLevelled, endLinear_legDir] using this
    · rw [hc, ha1 (by linarith), one_smul, sub_self, zero_smul, add_zero, legVolume_slide]
      exact node_pos m ⟨mul_nonneg v0 τ0, mul_le_one₀ v1 τ0 τ1⟩
  · obtain ⟨y, hy, hc, hy1⟩ := exists_legVelocity_of_ge m h.le
    rw [hτt (by linarith), hc]
    simp only [sub_self, zero_smul, zero_add, one_smul]
    rw [legVolume_upright m v h.le]
    refine mul_pos (by linarith) ?_
    set q := legQuarterTurn t with hq
    have q0 : 0 ≤ q := smoothTransition.nonneg _
    have q1 : q ≤ 1 := smoothTransition.le_one _
    rcases q1.eq_or_lt with hq1 | hq1
    · rw [hq1]
      have hp1 : 0 < (1 - v) * (2 * tubeRadius) + v * y := by
        simp only [tubeRadius]; nlinarith
      have hp2 : 0 < (1 - v) * (2 * tubeRadius) + v * eyeHeight := by
        simp only [tubeRadius, eyeHeight]; nlinarith
      fin_cases m <;> simp [legSign, tripleVolume] <;> nlinarith [mul_pos hp1 hp2]
    · rw [hy1 (by
        by_contra hne
        exact absurd (smoothTransition.one_of_one_le (by linarith) : q = 1) hq1.ne)]
      have s1 := mul_nonneg (sub_nonneg.2 v1) q0
      refine upright_pos m (mul_nonneg (sub_nonneg.2 v1) (by linarith)) ?_ ?_ ?_
      · simp only [tubeRadius, eyeHeight]; linarith
      · simp only [tubeRadius, eyeHeight]; linarith
      · rcases v1.eq_or_lt with rfl | hv1
        · right; norm_num
        · exact .inl (mul_pos (by linarith) (by linarith))

end Canon.CraneYetter

end
