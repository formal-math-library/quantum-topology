/-
The fingers and the turn-backs of the strip swap are the two smoothings of the crossing of the
connectors.
-/
import Canon.Lemmas.Skein.FiniteGeneration.SwapRegular
import Canon.Lemmas.Skein.Kauffman.StandardCrossing
import Canon.Lemmas.Skein.RibbonPictures
import Canon.Lemmas.Skein.SqrtSign

/-!
# The two smoothings of the crossing of the connectors

In the chart `Skein.StripSwap.crossChart` at the crossing of the two connectors of the strip
swap the stack is the standard crossing.  This file compares the pictures of the skein relation
in this chart with the curves of the swap, as sets of points:

* the points of the stack in the standard ball of the chart are the points of the two connectors
  near their crossing;
* the fingered curve at the time `0` consists of the points of the stack off the standard ball and
  of the two arcs of the `∞`-smoothing in the ball;
* the two arcs of the `0`-smoothing, the *turn-backs*, lie over the rectangle, off its middle
  line;
* the reflection `y ↦ -y` of the chart exchanges the two smoothings.

## Main results

* `Skein.StripSwap.Setup.mem_range_fingered_zero_iff`: the points of the fingered curve at the
  time `0`.
* `Skein.StripSwap.Setup.exists_fingered_zero_iff`: the fingered curve at the time `0` is the
  `∞`-smoothing of the stack.
* `Skein.StripSwap.exists_of_mem_zeroArcs`: the shadows of the turn-backs.
* `Skein.StripSwap.crossChart_neg_one_image_zeroArcs`,
  `Skein.StripSwap.crossChart_neg_one_image_inftyArcs`: the reflection exchanges the smoothings.
-/

open Set Function Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.StripSwap

open Skein.Fibred

open Skein.KauffmanSphere (zeroArcs inftyArcs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-! ### The chart at the crossing -/

section Chart

variable (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (P : Profile)

omit [ChartedSpace H F] in
/-- The chart at the crossing, in coordinates. -/
theorem crossChart_one (x y z : ℝ) :
    crossChart e P 1 !₂[x, y, z] =
      thick e !₂[P.x₀ + P.c * P.Λ * (x + y), P.c * (y - x), hill y - hill x + z] := by
  simp [crossChart]

omit [ChartedSpace H F] in
/-- The shadow of a point of the chart at the crossing. -/
theorem crossChart_one_fst (q : EuclideanSpace ℝ (Fin 3)) :
    (crossChart e P 1 q).1 = e.symm !₂[P.x₀ + P.c * P.Λ * (q 0 + q 1), P.c * (q 1 - q 0)] := by
  simp [crossChart, thick]

omit [ChartedSpace H F] in
/-- The chart at the crossing with the other sign is the chart composed with the reflection
`y ↦ -y`. -/
theorem crossChart_neg_one (q : EuclideanSpace ℝ (Fin 3)) :
    crossChart e P (-1) q = crossChart e P 1 !₂[q 0, -q 1, q 2] := by
  simp [crossChart]

variable {e}

omit [ChartedSpace H F] in
/-- Two points of the chart of the thickened surface coincide only if their coordinates do. -/
theorem thick_injective (he : e.target = univ) {a b c a' b' c' : ℝ}
    (h : thick e !₂[a, b, c] = thick e !₂[a', b', c']) : a = a' ∧ b = b' ∧ c = c' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rw [thick_fst, thick_fst] at h1
  obtain ⟨ha, hb⟩ := eq_of_symm_eq he h1
  simp only [thick] at h2
  simp at h2
  exact ⟨ha, hb, h2⟩

end Chart

/-! ### The reflection of the standard pictures -/

section Reflection

/-- The reflection `y ↦ -y` of `ℝ³`. -/
def reflectY (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, -q 1, q 2]

/-- The reflection is an involution. -/
theorem reflectY_reflectY (q : EuclideanSpace ℝ (Fin 3)) : reflectY (reflectY q) = q := by
  ext k
  fin_cases k <;> simp [reflectY]

/-- The reflection preserves the standard ball. -/
theorem reflectY_mem_standardBall {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall) :
    reflectY q ∈ standardBall := by
  intro k
  fin_cases k
  · simpa [reflectY] using hq 0
  · simpa [reflectY] using hq 1
  · simpa [reflectY] using hq 2

/-- The reflection maps the arcs of the `0`-smoothing to the arcs of the `∞`-smoothing. -/
theorem reflectY_mem_inftyArcs {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ zeroArcs) :
    reflectY q ∈ inftyArcs := by
  obtain ⟨h2, h⟩ := hq
  refine ⟨by simpa [reflectY] using h2, ?_⟩
  have h1 : (reflectY q) 0 + (reflectY q) 1 = -(q 1 - q 0) := by simp [reflectY]; ring
  have h3 : (reflectY q) 1 - (reflectY q) 0 = -(q 0 + q 1) := by simp [reflectY]; ring
  rw [h1, h3, abs_neg, smoothAbs_neg]
  exact h

/-- The reflection maps the arcs of the `∞`-smoothing to the arcs of the `0`-smoothing. -/
theorem reflectY_mem_zeroArcs {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ inftyArcs) :
    reflectY q ∈ zeroArcs := by
  obtain ⟨h2, h⟩ := hq
  refine ⟨by simpa [reflectY] using h2, ?_⟩
  have h1 : (reflectY q) 1 - (reflectY q) 0 = -(q 0 + q 1) := by simp [reflectY]; ring
  have h3 : (reflectY q) 0 + (reflectY q) 1 = -(q 1 - q 0) := by simp [reflectY]; ring
  rw [h1, h3, abs_neg, smoothAbs_neg]
  exact h

variable (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (P : Profile)

omit [ChartedSpace H F] in
/-- The two charts at the crossing have the same standard ball. -/
theorem crossChart_neg_one_image_standardBall :
    crossChart e P (-1) '' standardBall = crossChart e P 1 '' standardBall := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨reflectY q, reflectY_mem_standardBall hq, (crossChart_neg_one e P q).symm⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨reflectY q, reflectY_mem_standardBall hq, ?_⟩
    rw [crossChart_neg_one]
    exact congrArg _ (reflectY_reflectY q)

omit [ChartedSpace H F] in
/-- The `0`-smoothing in the chart with the other sign is the `∞`-smoothing in the chart. -/
theorem crossChart_neg_one_image_zeroArcs :
    crossChart e P (-1) '' (zeroArcs ∩ standardBall) =
      crossChart e P 1 '' (inftyArcs ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨reflectY q, ⟨reflectY_mem_inftyArcs hq.1, reflectY_mem_standardBall hq.2⟩,
      (crossChart_neg_one e P q).symm⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨reflectY q, ⟨reflectY_mem_zeroArcs hq.1, reflectY_mem_standardBall hq.2⟩, ?_⟩
    rw [crossChart_neg_one]
    exact congrArg _ (reflectY_reflectY q)

omit [ChartedSpace H F] in
/-- The `∞`-smoothing in the chart with the other sign is the `0`-smoothing in the chart. -/
theorem crossChart_neg_one_image_inftyArcs :
    crossChart e P (-1) '' (inftyArcs ∩ standardBall) =
      crossChart e P 1 '' (zeroArcs ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨reflectY q, ⟨reflectY_mem_zeroArcs hq.1, reflectY_mem_standardBall hq.2⟩,
      (crossChart_neg_one e P q).symm⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨reflectY q, ⟨reflectY_mem_inftyArcs hq.1, reflectY_mem_standardBall hq.2⟩, ?_⟩
    rw [crossChart_neg_one]
    exact congrArg _ (reflectY_reflectY q)

end Reflection

/-! ### The connectors and the fingers in the chart -/

section Fingers

variable {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Profile}

omit [ChartedSpace H F] in
/-- Points of the chart of the thickened surface with the same coordinates coincide. -/
theorem thick_congr {a b c a' b' c' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') :
    thick e !₂[a, b, c] = thick e !₂[a', b', c'] := by
  rw [ha, hb, hc]

/-- Near the crossing the connectors run at the heights `1` and `-1`. -/
theorem abs_connZ_of_abs_le (i : Fin 2) {t : ℝ} (ht : |t| ≤ P.d / 2) : |connZ P i t| = 1 := by
  have hχ : P.χ t = 1 := P.χ_of_abs_le ht
  fin_cases i
  · show |2 - P.χ t| = 1
    rw [hχ]
    norm_num
  · show |-(2 - P.χ t)| = 1
    rw [hχ]
    norm_num

omit [ChartedSpace H F] in
/-- The points of the connectors near their crossing lie in the standard ball of the chart. -/
theorem conn_mem_ball (i : Fin 2) {t : ℝ} (ht : |t| ≤ 3 * P.c) :
    thick e !₂[connG P i t, t, connZ P i t] ∈ crossChart e P 1 '' standardBall := by
  have hc := P.c_pos
  have hcd := P.c_le
  have hκ : P.κ t = P.x₀ - P.Λ * t := P.κ_of_abs_le (by linarith)
  have hκ' : P.κ (-t) = P.x₀ - P.Λ * (-t) := P.κ_of_abs_le (by rw [abs_neg]; linarith)
  have hχ : P.χ t = 1 := P.χ_of_abs_le (by linarith)
  have h3 : |t / P.c| ≤ 3 := by
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    exact ht
  have hcancel : P.c * (t / P.c) = t := mul_div_cancel₀ t hc.ne'
  fin_cases i
  · refine ⟨!₂[-(t / P.c), 0, hill (-(t / P.c))], ?_, ?_⟩
    · intro k
      fin_cases k
      · simpa using h3
      · simp
      · have h1 := hill_nonneg (-(t / P.c))
        have h2 := hill_le_one (-(t / P.c))
        show |hill (-(t / P.c))| ≤ 3
        rw [abs_of_nonneg h1]
        linarith
    · rw [crossChart_one]
      refine thick_congr ?_ ?_ ?_
      · show P.x₀ + P.c * P.Λ * (-(t / P.c) + 0) = P.κ t
        rw [hκ]
        linear_combination (-P.Λ) * hcancel
      · show P.c * (0 - -(t / P.c)) = t
        linear_combination hcancel
      · show hill 0 - hill (-(t / P.c)) + hill (-(t / P.c)) = 2 - P.χ t
        rw [hχ, hill_zero]
        ring
  · refine ⟨!₂[0, t / P.c, -hill (t / P.c)], ?_, ?_⟩
    · intro k
      fin_cases k
      · simp
      · simpa using h3
      · have h1 := hill_nonneg (t / P.c)
        have h2 := hill_le_one (t / P.c)
        show |-hill (t / P.c)| ≤ 3
        rw [abs_neg, abs_of_nonneg h1]
        linarith
    · rw [crossChart_one]
      refine thick_congr ?_ ?_ ?_
      · show P.x₀ + P.c * P.Λ * (0 + t / P.c) = P.κ (-t)
        rw [hκ']
        linear_combination P.Λ * hcancel
      · show P.c * (t / P.c - 0) = t
        linear_combination hcancel
      · show hill (t / P.c) - hill 0 + -hill (t / P.c) = -(2 - P.χ t)
        rw [hχ, hill_zero]
        ring

omit [ChartedSpace H F] in
/-- Above the crossing the left finger is the first connector. -/
theorem fingerA_of_ge {t : ℝ} (ht : 3 / 2 * P.c ≤ t) :
    thick e !₂[P.κ (P.w t), t, P.hA t] = thick e !₂[connG P 0 t, t, connZ P 0 t] := by
  have hc := P.c_pos
  have hw : P.w t = t := by
    rw [P.w_eq_abs (by rw [abs_of_nonneg (by linarith)]; exact ht), abs_of_nonneg (by linarith)]
  show _ = thick e !₂[P.κ t, t, 2 - P.χ t]
  rw [hw, P.hA_of_ge ht]

omit [ChartedSpace H F] in
/-- Above the crossing the right finger is the second connector. -/
theorem fingerB_of_ge {t : ℝ} (ht : 3 / 2 * P.c ≤ t) :
    thick e !₂[P.κ (-P.w t), t, -P.hA t] = thick e !₂[connG P 1 t, t, connZ P 1 t] := by
  have hc := P.c_pos
  have hw : P.w t = t := by
    rw [P.w_eq_abs (by rw [abs_of_nonneg (by linarith)]; exact ht), abs_of_nonneg (by linarith)]
  show _ = thick e !₂[P.κ (-t), t, -(2 - P.χ t)]
  rw [hw, P.hA_of_ge ht]

omit [ChartedSpace H F] in
/-- Below the crossing the left finger is the second connector. -/
theorem fingerA_of_le {t : ℝ} (ht : t ≤ -(3 / 2 * P.c)) :
    thick e !₂[P.κ (P.w t), t, P.hA t] = thick e !₂[connG P 1 t, t, connZ P 1 t] := by
  have hc := P.c_pos
  have hw : P.w t = -t := by
    rw [P.w_eq_abs (by rw [abs_of_nonpos (by linarith)]; linarith), abs_of_nonpos (by linarith)]
  show _ = thick e !₂[P.κ (-t), t, -(2 - P.χ t)]
  rw [hw, P.hA_of_le ht]

omit [ChartedSpace H F] in
/-- Below the crossing the right finger is the first connector. -/
theorem fingerB_of_le {t : ℝ} (ht : t ≤ -(3 / 2 * P.c)) :
    thick e !₂[P.κ (-P.w t), t, -P.hA t] = thick e !₂[connG P 0 t, t, connZ P 0 t] := by
  have hc := P.c_pos
  have hw : P.w t = -t := by
    rw [P.w_eq_abs (by rw [abs_of_nonpos (by linarith)]; linarith), abs_of_nonpos (by linarith)]
  show _ = thick e !₂[P.κ t, t, 2 - P.χ t]
  rw [hw, P.hA_of_le ht, neg_neg, neg_neg]

/-- The rounded absolute value at the scale of the chart, in the coordinate of the chart. -/
theorem w_mul (v : ℝ) : P.w (P.c * v) = P.c * smoothAbs v := by
  show corner P.c (P.c * v) = _
  rw [corner, mul_div_cancel_left₀ v P.c_pos.ne']

omit [ChartedSpace H F] in
/-- The left finger near the crossing, in the chart: the arc `x + y = -smoothAbs (y - x)` of the
`∞`-smoothing. -/
theorem crossChart_fingerA {v : ℝ} (hv : |v| ≤ 3) :
    crossChart e P 1 !₂[(-v - smoothAbs v) / 2, (v - smoothAbs v) / 2, 0] =
      thick e !₂[P.κ (P.w (P.c * v)), P.c * v, P.hA (P.c * v)] := by
  have hc := P.c_pos
  have hcd := P.c_le
  have ha := smoothAbs_le_three hv
  have ha1 := one_le_smoothAbs v
  have hw := w_mul (P := P) v
  have hw8 : |P.w (P.c * v)| ≤ 8 * P.c := by
    rw [hw, abs_of_pos (by positivity)]
    nlinarith
  have hκ : P.κ (P.w (P.c * v)) = P.x₀ - P.Λ * P.w (P.c * v) := P.κ_of_abs_le hw8
  have hχ : P.χ (P.w (P.c * v)) = 1 := P.χ_of_abs_le (by
    rw [hw, abs_of_pos (by positivity)]
    nlinarith)
  have hA : P.hA (P.c * v) = fingerSign v := by
    show fingerSign (P.c * v / P.c) * (2 - P.χ (P.w (P.c * v))) = _
    rw [hχ, mul_div_cancel_left₀ v hc.ne']
    ring
  rw [crossChart_one, hκ, hw, hA]
  refine thick_congr ?_ ?_ ?_
  · ring
  · ring
  · unfold fingerSign
    ring

omit [ChartedSpace H F] in
/-- The right finger near the crossing, in the chart: the arc `x + y = smoothAbs (y - x)` of the
`∞`-smoothing. -/
theorem crossChart_fingerB {v : ℝ} (hv : |v| ≤ 3) :
    crossChart e P 1 !₂[(smoothAbs v - v) / 2, (smoothAbs v + v) / 2, 0] =
      thick e !₂[P.κ (-P.w (P.c * v)), P.c * v, -P.hA (P.c * v)] := by
  have hc := P.c_pos
  have hcd := P.c_le
  have ha := smoothAbs_le_three hv
  have ha1 := one_le_smoothAbs v
  have hw := w_mul (P := P) v
  have hw8 : |-P.w (P.c * v)| ≤ 8 * P.c := by
    rw [hw, abs_neg, abs_of_pos (by positivity)]
    nlinarith
  have hκ : P.κ (-P.w (P.c * v)) = P.x₀ - P.Λ * -P.w (P.c * v) := P.κ_of_abs_le hw8
  have hχ : P.χ (P.w (P.c * v)) = 1 := P.χ_of_abs_le (by
    rw [hw, abs_of_pos (by positivity)]
    nlinarith)
  have hA : P.hA (P.c * v) = fingerSign v := by
    show fingerSign (P.c * v / P.c) * (2 - P.χ (P.w (P.c * v))) = _
    rw [hχ, mul_div_cancel_left₀ v hc.ne']
    ring
  have e1 : hill ((-v - smoothAbs v) / 2) = hill ((smoothAbs v + v) / 2) := by
    rw [← hill_neg]
    congr 1
    ring
  have e2 : hill ((v - smoothAbs v) / 2) = hill ((smoothAbs v - v) / 2) := by
    rw [← hill_neg]
    congr 1
    ring
  rw [crossChart_one, hκ, hw, hA]
  refine thick_congr ?_ ?_ ?_
  · ring
  · ring
  · unfold fingerSign
    rw [e1, e2]
    ring

/-- The arc `x + y = -smoothAbs (y - x)` of the `∞`-smoothing lies in the standard ball for
`|y - x| ≤ 3`. -/
theorem fingerA_mem_inftyArcs {v : ℝ} (hv : |v| ≤ 3) :
    (!₂[(-v - smoothAbs v) / 2, (v - smoothAbs v) / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      inftyArcs ∩ standardBall := by
  have ha := smoothAbs_le_three hv
  have ha1 := one_le_smoothAbs v
  have hv' := abs_le.1 hv
  refine ⟨⟨by simp, ?_⟩, fun k => ?_⟩
  · show |(-v - smoothAbs v) / 2 + (v - smoothAbs v) / 2| =
      smoothAbs ((v - smoothAbs v) / 2 - (-v - smoothAbs v) / 2)
    have e1 : (-v - smoothAbs v) / 2 + (v - smoothAbs v) / 2 = -smoothAbs v := by ring
    have e2 : (v - smoothAbs v) / 2 - (-v - smoothAbs v) / 2 = v := by ring
    rw [e1, e2, abs_neg, abs_of_pos (smoothAbs_pos v)]
  · fin_cases k
    · show |(-v - smoothAbs v) / 2| ≤ 3
      rw [abs_le]
      constructor <;> linarith [hv'.1, hv'.2]
    · show |(v - smoothAbs v) / 2| ≤ 3
      rw [abs_le]
      constructor <;> linarith [hv'.1, hv'.2]
    · simp

/-- The arc `x + y = smoothAbs (y - x)` of the `∞`-smoothing lies in the standard ball for
`|y - x| ≤ 3`. -/
theorem fingerB_mem_inftyArcs {v : ℝ} (hv : |v| ≤ 3) :
    (!₂[(smoothAbs v - v) / 2, (smoothAbs v + v) / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      inftyArcs ∩ standardBall := by
  have ha := smoothAbs_le_three hv
  have ha1 := one_le_smoothAbs v
  have hv' := abs_le.1 hv
  refine ⟨⟨by simp, ?_⟩, fun k => ?_⟩
  · show |(smoothAbs v - v) / 2 + (smoothAbs v + v) / 2| =
      smoothAbs ((smoothAbs v + v) / 2 - (smoothAbs v - v) / 2)
    have e1 : (smoothAbs v - v) / 2 + (smoothAbs v + v) / 2 = smoothAbs v := by ring
    have e2 : (smoothAbs v + v) / 2 - (smoothAbs v - v) / 2 = v := by ring
    rw [e1, e2, abs_of_pos (smoothAbs_pos v)]
  · fin_cases k
    · show |(smoothAbs v - v) / 2| ≤ 3
      rw [abs_le]
      constructor <;> linarith [hv'.1, hv'.2]
    · show |(smoothAbs v + v) / 2| ≤ 3
      rw [abs_le]
      constructor <;> linarith [hv'.1, hv'.2]
    · simp

omit [ChartedSpace H F] in
/-- The arcs of the `∞`-smoothing in the standard ball of the chart are pieces of the two
fingers. -/
theorem exists_finger_of_mem_inftyArcs {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ inftyArcs ∩ standardBall) :
    ∃ t, |t| ≤ 3 * P.c ∧
      (crossChart e P 1 q = thick e !₂[P.κ (P.w t), t, P.hA t] ∨
        crossChart e P 1 q = thick e !₂[P.κ (-P.w t), t, -P.hA t]) := by
  obtain ⟨⟨h2, habs⟩, hb⟩ := hq
  obtain ⟨v, hv⟩ : ∃ v, v = q 1 - q 0 := ⟨_, rfl⟩
  rw [← hv] at habs
  have ha := abs_le_smoothAbs v
  have hq0 := abs_le.1 (hb 0)
  have hq1 := abs_le.1 (hb 1)
  have hv3 : |v| ≤ 3 := by
    rw [← habs] at ha
    rcases abs_cases v with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (q 0 + q 1) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h1] at ha ⊢ <;>
      rw [h3] at ha <;> linarith
  refine ⟨P.c * v, by rw [abs_mul, abs_of_pos P.c_pos]; nlinarith [P.c_pos], ?_⟩
  rcases (abs_eq (smoothAbs_pos v).le).1 habs with hu | hu
  · right
    have hqeq : q = !₂[(smoothAbs v - v) / 2, (smoothAbs v + v) / 2, 0] := by
      ext k
      fin_cases k
      · simp
        linarith
      · simp
        linarith
      · simpa using h2
    rw [hqeq]
    exact crossChart_fingerB hv3
  · left
    have hqeq : q = !₂[(-v - smoothAbs v) / 2, (v - smoothAbs v) / 2, 0] := by
      ext k
      fin_cases k
      · simp
        linarith
      · simp
        linarith
      · simpa using h2
    rw [hqeq]
    exact crossChart_fingerA hv3

omit [ChartedSpace H F] in
/-- The shadow of the standard ball of the chart lies in the rectangle. -/
theorem crossChart_fst_mem_rect {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall) :
    (crossChart e P 1 q).1 ∈ rect e P.d := by
  have hc := P.c_pos
  have hΛ := P.Λ_pos
  have hq0 := abs_le.1 (hq 0)
  have hq1 := abs_le.1 (hq 1)
  have hcΛ := mul_pos hc hΛ
  rw [crossChart_one_fst]
  refine ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩
  · show 0 ≤ P.x₀ + P.c * P.Λ * (q 0 + q 1)
    nlinarith [P.c_lt_left, P.η_pos]
  · show P.x₀ + P.c * P.Λ * (q 0 + q 1) ≤ 1
    nlinarith [P.c_lt_right, P.η_pos]
  · show |P.c * (q 1 - q 0)| ≤ P.d
    rw [abs_le]
    constructor <;> nlinarith [P.c_le]

omit [ChartedSpace H F] in
/-- **The shadows of the turn-backs.**  The arcs of the `0`-smoothing in the standard ball of the
chart lie over the rectangle, off its middle line. -/
theorem exists_of_mem_zeroArcs {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ zeroArcs ∩ standardBall) :
    ∃ ξ t, (crossChart e P 1 q).1 = e.symm !₂[ξ, t] ∧ 0 ≤ ξ ∧ ξ ≤ 1 ∧ |t| ≤ P.d ∧ t ≠ 0 := by
  have hc := P.c_pos
  have hΛ := P.Λ_pos
  have hcΛ := mul_pos hc hΛ
  obtain ⟨⟨-, habs⟩, hb⟩ := hq
  have hq0 := abs_le.1 (hb 0)
  have hq1 := abs_le.1 (hb 1)
  refine ⟨P.x₀ + P.c * P.Λ * (q 0 + q 1), P.c * (q 1 - q 0), crossChart_one_fst e P q,
    ?_, ?_, ?_, ?_⟩
  · nlinarith [P.c_lt_left, P.η_pos]
  · nlinarith [P.c_lt_right, P.η_pos]
  · rw [abs_le]
    constructor <;> nlinarith [P.c_le]
  · intro h0
    have h1 : q 1 - q 0 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hc.ne'
      · exact h
    rw [h1, abs_zero] at habs
    linarith [one_le_smoothAbs (q 0 + q 1)]

end Fingers

/-! ### The fingered curve and the smoothing of the stack -/

section Smoothing

variable [IsManifold I ∞ F] {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {K : ℝ → F × ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Profile}
  {ι : Type*} {h : ι → ℝ → ℝ} {sa sb : ℝ}

/-- Every arc of a cycle of four arcs is reached from the first. -/
theorem exists_iterate_finRotate (p : Fin 4) : ∃ k : ℕ, (finRotate 4)^[k] 0 = p := by
  fin_cases p
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩

namespace Setup

variable (hS : Setup o K e P h sa sb)

include hS

/-- **The points of the fingered curve at the time `0`**: the arc `α` at the height `2`, the
right finger, the arc `β` at the height `-2` and the left finger. -/
theorem mem_range_fingered_zero_iff (x : F × ℝ) :
    (∃ s, fingered K e P sa sb 0 s = x) ↔
      (∃ σ ∈ Icc (sa + P.d) (sb - P.d), x = ((K σ).1, (2 : ℝ))) ∨
      (∃ t, |t| ≤ P.d ∧ x = thick e !₂[P.κ (-P.w t), t, -P.hA t]) ∨
      (∃ σ ∈ Icc (sb + P.d) (sa + 1 - P.d), x = ((K σ).1, (-2 : ℝ))) ∨
      ∃ t, |t| ≤ P.d ∧ x = thick e !₂[P.κ (P.w t), t, P.hA t] := by
  have hd := P.d_pos
  have key := mem_range_pieceCurve_iff (fingerPiece K e P sa sb 0) (finRotate 4) 0
    exists_iterate_finRotate (ρ := P.d / 4) (by positivity) hS.fingerLength_pos
    (hS.finger_join 0) (x := x)
  rw [← mem_range, fingered, key]
  constructor
  · rintro ⟨p, y, hy, rfl⟩
    fin_cases p
    · have hy' : y ∈ Icc 0 (sb - sa - 2 * P.d) := hy
      exact Or.inl ⟨sa + P.d + y, ⟨by linarith [hy'.1], by linarith [hy'.2]⟩, rfl⟩
    · have hy' : y ∈ Icc 0 (2 * P.d) := hy
      refine Or.inr (Or.inl ⟨y - P.d, abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩, ?_⟩)
      show chartArc e P.d (fun t => 1 - (1 - 0) * (1 - P.κ (-P.w t))) (fun t => -P.hA t) y = _
      simp [chartArc]
    · have hy' : y ∈ Icc 0 (sa + 1 - sb - 2 * P.d) := hy
      exact Or.inr (Or.inr (Or.inl ⟨sb + P.d + y,
        ⟨by linarith [hy'.1], by linarith [hy'.2]⟩, rfl⟩))
    · have hy' : y ∈ Icc 0 (2 * P.d) := hy
      refine Or.inr (Or.inr (Or.inr ⟨y - P.d,
        abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩, ?_⟩))
      show chartArc e P.d (fun t => (1 - 0) * P.κ (P.w t)) P.hA y = _
      simp [chartArc]
  · rintro (⟨σ, hσ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨σ, hσ, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨0, σ - sa - P.d, ?_, ?_⟩
      · show σ - sa - P.d ∈ Icc 0 (sb - sa - 2 * P.d)
        exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      · show arc K (sa + P.d) 2 (σ - sa - P.d) = _
        rw [arc_eq K (sa + P.d) 2 (by ring : sa + P.d + (σ - sa - P.d) = σ)]
    · refine ⟨1, t + P.d, ?_, ?_⟩
      · show t + P.d ∈ Icc 0 (2 * P.d)
        have := abs_le.1 ht
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · show chartArc e P.d (fun t => 1 - (1 - 0) * (1 - P.κ (-P.w t))) (fun t => -P.hA t)
          (t + P.d) = _
        simp [chartArc]
    · refine ⟨2, σ - sb - P.d, ?_, ?_⟩
      · show σ - sb - P.d ∈ Icc 0 (sa + 1 - sb - 2 * P.d)
        exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      · show arc K (sb + P.d) (-2) (σ - sb - P.d) = _
        rw [arc_eq K (sb + P.d) (-2) (by ring : sb + P.d + (σ - sb - P.d) = σ)]
    · refine ⟨3, t + P.d, ?_, ?_⟩
      · show t + P.d ∈ Icc 0 (2 * P.d)
        have := abs_le.1 ht
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · show chartArc e P.d (fun t => (1 - 0) * P.κ (P.w t)) P.hA (t + P.d) = _
        simp [chartArc]

/-- **The stack in the standard ball of the chart.**  A point of the stack which lies in the
image of the standard ball under the chart at the crossing is a point of one of the two
connectors near the crossing. -/
theorem stack_mem_ball {x : F × ℝ} (hx : ∃ i s, stack K e P sa sb i s = x)
    (hB : x ∈ crossChart e P 1 '' standardBall) :
    ∃ i t, |t| ≤ 3 * P.c ∧ x = thick e !₂[connG P i t, t, connZ P i t] := by
  have he := hS.chart.target_eq
  have hc := P.c_pos
  have hΛ := P.Λ_pos
  have hcd := P.c_le
  have hcΛ := mul_pos hc hΛ
  obtain ⟨q, hq, rfl⟩ := hB
  obtain ⟨i, s, hs⟩ := hx
  have hq0 := abs_le.1 (hq 0)
  have hq1 := abs_le.1 (hq 1)
  have hsh := crossChart_one_fst e P q
  have ht6 : |P.c * (q 1 - q 0)| ≤ 6 * P.c := by
    rw [abs_le]
    constructor <;> nlinarith
  have hξ6 : |P.x₀ + P.c * P.Λ * (q 0 + q 1) - P.x₀| ≤ 6 * P.c * P.Λ := by
    rw [abs_le]
    constructor <;> nlinarith
  rcases (hS.mem_range_stack_iff i _).1 ⟨s, hs⟩ with ⟨σ, hσ, hx⟩ | ⟨t', ht', hx⟩
  · exfalso
    have hK : (K σ).1 = e.symm !₂[P.x₀ + P.c * P.Λ * (q 0 + q 1), P.c * (q 1 - q 0)] := by
      rw [← hsh, hx]
    have hξ' := abs_le.1 hξ6
    obtain ⟨-, -, r, hr⟩ := hS.arc_cases i hσ (by linarith)
      (by linarith [P.c_lt_left, P.η_pos]) (by linarith [P.c_lt_right, P.η_pos]) hK
    have hgap := hS.gap r _ (by linarith : |P.c * (q 1 - q 0)| ≤ 8 * P.c)
    rw [← hr] at hgap
    linarith
  · have h1 := hx
    unfold crossChart at h1
    obtain ⟨hg, htt, -⟩ := thick_injective he h1
    simp only [one_mul] at hg htt
    refine ⟨i, t', ?_, hx⟩
    have ht8 : |t'| ≤ 8 * P.c := by
      rw [← htt]
      linarith
    fin_cases i
    · have hκ : P.κ t' = P.x₀ - P.Λ * t' := P.κ_of_abs_le ht8
      have hg' : P.x₀ + P.c * P.Λ * (q 0 + q 1) = P.κ t' := hg
      rw [hκ, ← htt] at hg'
      have h2 : P.c * P.Λ * (2 * q 1) = 0 := by linear_combination hg'
      have hq1' : q 1 = 0 := by
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 hcΛ.ne'
        · linarith
      rw [← htt, hq1', abs_le]
      constructor <;> nlinarith
    · have hκ : P.κ (-t') = P.x₀ - P.Λ * (-t') := P.κ_of_abs_le (by rw [abs_neg]; exact ht8)
      have hg' : P.x₀ + P.c * P.Λ * (q 0 + q 1) = P.κ (-t') := hg
      rw [hκ, ← htt] at hg'
      have h2 : P.c * P.Λ * (2 * q 0) = 0 := by linear_combination hg'
      have hq0' : q 0 = 0 := by
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 hcΛ.ne'
        · linarith
      rw [← htt, hq0', abs_le]
      constructor <;> nlinarith

/-- **The fingers are the `∞`-smoothing of the crossing of the connectors.**  The points of the
fingered curve at the time `0` are the points of the stack off the standard ball of the chart at
the crossing, and the points of the two arcs of the `∞`-smoothing in the ball. -/
theorem exists_fingered_zero_iff (x : F × ℝ) :
    (∃ s, fingered K e P sa sb 0 s = x) ↔
      ((∃ i s, stack K e P sa sb i s = x) ∧ x ∉ crossChart e P 1 '' standardBall) ∨
        x ∈ crossChart e P 1 '' (inftyArcs ∩ standardBall) := by
  have he := hS.chart.target_eq
  have hc := P.c_pos
  have hcd := P.c_le
  have hd := P.d_pos
  -- a point of the stack on an arc is not in the ball
  have harc : ∀ (i : Fin 2), ∀ σ ∈ arcDom P sa sb i,
      ((K σ).1, level i) ∉ crossChart e P 1 '' standardBall := by
    intro i σ hσ hB
    obtain ⟨j, t, ht, hx⟩ := hS.stack_mem_ball
      ⟨i, (hS.mem_range_stack_iff i _).2 (Or.inl ⟨σ, hσ, rfl⟩)⟩ hB
    have h3 : |connZ P j t| = 1 := abs_connZ_of_abs_le j (by linarith)
    have h4 : level i = connZ P j t := by simpa [thick] using congrArg Prod.snd hx
    rw [← h4] at h3
    fin_cases i
    · norm_num [level] at h3
    · norm_num [level] at h3
  -- a point of a connector away from the crossing is not in the ball
  have hconn : ∀ (i : Fin 2) (t : ℝ), |t| ≤ P.d → 3 * P.c < |t| →
      thick e !₂[connG P i t, t, connZ P i t] ∉ crossChart e P 1 '' standardBall := by
    intro i t htd ht hB
    obtain ⟨j, t', ht', hx⟩ := hS.stack_mem_ball
      ⟨i, (hS.mem_range_stack_iff i _).2 (Or.inr ⟨t, htd, rfl⟩)⟩ hB
    obtain ⟨-, htt, -⟩ := thick_injective he hx
    rw [htt] at ht
    linarith
  have hmem : ∀ (i : Fin 2) (t : ℝ), |t| ≤ P.d → 3 * P.c < |t| →
      (∃ j s, stack K e P sa sb j s = thick e !₂[connG P i t, t, connZ P i t]) ∧
        thick e !₂[connG P i t, t, connZ P i t] ∉ crossChart e P 1 '' standardBall :=
    fun i t htd ht => ⟨⟨i, (hS.mem_range_stack_iff i _).2 (Or.inr ⟨t, htd, rfl⟩)⟩,
      hconn i t htd ht⟩
  rw [hS.mem_range_fingered_zero_iff]
  constructor
  · rintro (⟨σ, hσ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨σ, hσ, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨⟨0, (hS.mem_range_stack_iff 0 _).2 (Or.inl ⟨σ, hσ, rfl⟩)⟩, harc 0 σ hσ⟩
    · by_cases h3 : |t| ≤ 3 * P.c
      · right
        have hv : |t / P.c| ≤ 3 := by
          rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
          exact h3
        have hcancel : P.c * (t / P.c) = t := mul_div_cancel₀ t hc.ne'
        refine ⟨_, fingerB_mem_inftyArcs hv, ?_⟩
        rw [crossChart_fingerB hv, hcancel]
      · left
        rw [not_le] at h3
        rcases lt_abs.1 h3 with h4 | h4
        · rw [fingerB_of_ge (by linarith)]
          exact hmem 1 t ht h3
        · rw [fingerB_of_le (by linarith)]
          exact hmem 0 t ht h3
    · exact Or.inl ⟨⟨1, (hS.mem_range_stack_iff 1 _).2 (Or.inl ⟨σ, hσ, rfl⟩)⟩, harc 1 σ hσ⟩
    · by_cases h3 : |t| ≤ 3 * P.c
      · right
        have hv : |t / P.c| ≤ 3 := by
          rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
          exact h3
        have hcancel : P.c * (t / P.c) = t := mul_div_cancel₀ t hc.ne'
        refine ⟨_, fingerA_mem_inftyArcs hv, ?_⟩
        rw [crossChart_fingerA hv, hcancel]
      · left
        rw [not_le] at h3
        rcases lt_abs.1 h3 with h4 | h4
        · rw [fingerA_of_ge (by linarith)]
          exact hmem 0 t ht h3
        · rw [fingerA_of_le (by linarith)]
          exact hmem 1 t ht h3
  · rintro (⟨⟨i, s, hs⟩, hB⟩ | ⟨q, hq, rfl⟩)
    · rcases (hS.mem_range_stack_iff i x).1 ⟨s, hs⟩ with ⟨σ, hσ, rfl⟩ | ⟨t, ht, rfl⟩
      · fin_cases i
        · exact Or.inl ⟨σ, hσ, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨σ, hσ, rfl⟩))
      · have h3 : 3 * P.c < |t| := by
          by_contra hcon
          exact hB (conn_mem_ball i (not_lt.1 hcon))
        rcases lt_abs.1 h3 with h4 | h4
        · fin_cases i
          · exact Or.inr (Or.inr (Or.inr ⟨t, ht, (fingerA_of_ge (by linarith)).symm⟩))
          · exact Or.inr (Or.inl ⟨t, ht, (fingerB_of_ge (by linarith)).symm⟩)
        · fin_cases i
          · exact Or.inr (Or.inl ⟨t, ht, (fingerB_of_le (by linarith)).symm⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨t, ht, (fingerA_of_le (by linarith)).symm⟩))
    · obtain ⟨t, ht, h | h⟩ := exists_finger_of_mem_inftyArcs (e := e) (P := P) hq
      · exact Or.inr (Or.inr (Or.inr ⟨t, by linarith, h⟩))
      · exact Or.inr (Or.inl ⟨t, by linarith, h⟩)

end Setup

end Smoothing

end Skein.StripSwap
