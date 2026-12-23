/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.Knot.Tangle.Basic
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.TangleSkeleton.Ends

/-!
# An oriented tangle with two bottom and four top end points

The tangle of this file has three arcs in the plane `y = 0` of a box of width `5`: a strand that
runs upwards from the bottom point `1` to the top point `1`, a strand that runs downwards from
the top point `2` to the bottom point `2`, and an arch that leaves the top point `3` downwards,
turns and arrives at the top point `4` upwards.  Read with the sign `+1` for an end point where
the tangle points upwards and `-1` where it points downwards, its bottom end points carry the
signs `(1, -1)` and its top end points the signs `(1, -1, -1, 1)`.

The tangle comes in a family with five parameters: the height `h` of the box, the depth `c / 2`
of the arch, and three numbers `β`, `γ`, `δ` that bow the first strand sideways: by
`β s (1 - s)` and `δ (s (1 - s))²` in the direction of `x` and by `γ s (1 - s)` in the direction
of `y`.  For `β = γ = δ = 0` all arcs are vertical near their end points, and only then; for
`β = γ = 0` and `δ ≠ 0` the first strand is perpendicular to the top and bottom faces at its end
points without being vertical near them.

## Main definitions

* `TangleSkeleton.figure12`: the skeleton, three arcs with four top and two bottom end points.
* `TangleSkeleton.bottomArc`: the skeleton of one arc with both ends on the bottom.
* `Tangle.figure12Arc`, `Tangle.figure12`: the arcs and the tangle.
* `figure12Tangle`: the tangle of height `1` with an arch of depth `1/2` and a straight first
  strand.

## Main statements

* `Tangle.figure12_vertical_iff`: the arcs are vertical near their ends exactly for
  `β = γ = δ = 0`.
* `Tangle.contDiff_figure12Arc`: the arcs depend smoothly on the parameters.
* `Tangle.figure12_toFun_smul`: rescaling the height of the box rescales `h` and `c`.
* `Tangle.orientedImage_figure12`: the oriented image of the tangle with a straight first
  strand.
-/

open Set
open scoped ContDiff

noncomputable section

/-- The skeleton of a tangle with three arcs, four top and two bottom end points: the arc `0`
runs from the bottom point `0` to the top point `0`, the arc `1` from the top point `1` to the
bottom point `1`, and the arc `2` from the top point `2` to the top point `3`. -/
def TangleSkeleton.figure12 : TangleSkeleton where
  circles := 0
  arcs := 3
  top := 4
  bottom := 2
  ends :=
    { toFun := fun p =>
        if p.2 then (![.inl 0, .inr 1, .inl 3] : Fin 3 → Fin 4 ⊕ Fin 2) p.1
        else (![.inr 0, .inl 1, .inl 2] : Fin 3 → Fin 4 ⊕ Fin 2) p.1
      invFun := Sum.elim (![(0, true), (1, false), (2, false), (2, true)] : Fin 4 → Fin 3 × Bool)
        (![(0, false), (1, true)] : Fin 2 → Fin 3 × Bool)
      left_inv := by decide
      right_inv := by decide }

/-- The skeleton of a tangle with one arc, which runs from the bottom point `0` to the bottom
point `1`. -/
def TangleSkeleton.bottomArc : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 0
  bottom := 2
  ends :=
    { toFun := fun p => if p.2 then .inr 1 else .inr 0
      invFun := Sum.elim (fun k => k.elim0) (![(0, false), (0, true)] : Fin 2 → Fin 1 × Bool)
      left_inv := by decide
      right_inv := by decide }

namespace Tangle

/-- A map into space with smooth coordinates is smooth. -/
theorem contDiff_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v w : E → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ fun p => (!₂[u p, v p, w p] : EuclideanSpace ℝ (Fin 3)) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact hu
  · exact hv
  · exact hw

/-- The three arcs of the tangle: the strand
`s ↦ (1 + β s (1 - s) + δ (s (1 - s))², γ s (1 - s), h s)`, the strand `s ↦ (2, 0, h (1 - s))`
and the arch `s ↦ (3 + smoothTransition (2 s - 1/2), 0, h - 2 c s (1 - s))`. -/
def figure12Arc (h c β γ δ : ℝ) : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun s => !₂[1 + β * (s * (1 - s)) + δ * (s * (1 - s)) ^ 2, γ * (s * (1 - s)), h * s],
    fun s => !₂[2, 0, h * (1 - s)],
    fun s => !₂[3 + Real.smoothTransition (2 * s - 1 / 2), 0, h - 2 * c * (s * (1 - s))]]

/-- The first strand. -/
theorem figure12Arc_zero (h c β γ δ s : ℝ) :
    figure12Arc h c β γ δ 0 s =
      !₂[1 + β * (s * (1 - s)) + δ * (s * (1 - s)) ^ 2, γ * (s * (1 - s)), h * s] :=
  rfl

/-- The second strand. -/
theorem figure12Arc_one (h c β γ δ s : ℝ) : figure12Arc h c β γ δ 1 s = !₂[2, 0, h * (1 - s)] :=
  rfl

/-- The arch. -/
theorem figure12Arc_two (h c β γ δ s : ℝ) :
    figure12Arc h c β γ δ 2 s =
      !₂[3 + Real.smoothTransition (2 * s - 1 / 2), 0, h - 2 * c * (s * (1 - s))] :=
  rfl

/-- The arcs depend smoothly on the parameters and on the point of the arc. -/
theorem contDiff_figure12Arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h c β γ δ s : E → ℝ} (hh : ContDiff ℝ ∞ h) (hc : ContDiff ℝ ∞ c) (hβ : ContDiff ℝ ∞ β)
    (hγ : ContDiff ℝ ∞ γ) (hδ : ContDiff ℝ ∞ δ) (hs : ContDiff ℝ ∞ s) (j : Fin 3) :
    ContDiff ℝ ∞ fun p => figure12Arc (h p) (c p) (β p) (γ p) (δ p) j (s p) := by
  have hq : ContDiff ℝ ∞ fun p => s p * (1 - s p) := hs.mul (contDiff_const.sub hs)
  fin_cases j
  · exact contDiff_vec3 ((contDiff_const.add (hβ.mul hq)).add (hδ.mul (hq.pow 2))) (hγ.mul hq)
      (hh.mul hs)
  · exact contDiff_vec3 contDiff_const contDiff_const (hh.mul (contDiff_const.sub hs))
  · exact contDiff_vec3
      (contDiff_const.add (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul hs).sub contDiff_const)))
      contDiff_const (hh.sub ((contDiff_const.mul hc).mul hq))

/-- The velocity of the parabola `s ↦ s (1 - s)`. -/
theorem hasDerivAt_mul_one_sub (s : ℝ) : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * s) s :=
  ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)).congr_deriv (by ring)

/-- The velocity of the first strand. -/
theorem hasDerivAt_figure12Arc_zero (h c β γ δ s : ℝ) :
    HasDerivAt (figure12Arc h c β γ δ 0)
      !₂[β * (1 - 2 * s) + δ * (2 * (s * (1 - s)) * (1 - 2 * s)), γ * (1 - 2 * s), h] s := by
  have hz : HasDerivAt (fun s : ℝ => h * s) h s := by
    simpa using (hasDerivAt_id' s).const_mul h
  have hq2 : HasDerivAt (fun s : ℝ => (s * (1 - s)) ^ 2) (2 * (s * (1 - s)) * (1 - 2 * s)) s := by
    simpa using (hasDerivAt_mul_one_sub s).fun_pow 2
  exact EuclideanSurface.hasDerivAt_vec3
    ((((hasDerivAt_mul_one_sub s).const_mul β).const_add 1).add (hq2.const_mul δ))
    ((hasDerivAt_mul_one_sub s).const_mul γ) hz

/-- The velocity of the second strand. -/
theorem hasDerivAt_figure12Arc_one (h c β γ δ s : ℝ) :
    HasDerivAt (figure12Arc h c β γ δ 1) !₂[0, 0, -h] s := by
  have hz : HasDerivAt (fun s : ℝ => h * (1 - s)) (-h) s := by
    simpa using ((hasDerivAt_id' s).const_sub 1).const_mul h
  exact EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const s (2 : ℝ)) (hasDerivAt_const s (0 : ℝ))
    hz

/-- The velocity of the arch. -/
theorem hasDerivAt_figure12Arc_two (h c β γ δ s : ℝ) :
    HasDerivAt (figure12Arc h c β γ δ 2)
      !₂[2 * deriv Real.smoothTransition (2 * s - 1 / 2), 0, -(2 * c * (1 - 2 * s))] s := by
  have ha : HasDerivAt (fun s : ℝ => 2 * s - 1 / 2) 2 s := by
    simpa using ((hasDerivAt_id' s).const_mul 2).sub_const (1 / 2)
  have h0 := (Real.hasDerivAt_smoothTransition (2 * s - 1 / 2)).comp s ha
  have h1 : HasDerivAt (fun s : ℝ => 3 + Real.smoothTransition (2 * s - 1 / 2))
      (deriv Real.smoothTransition (2 * s - 1 / 2) * 2) s := h0.const_add 3
  have hx : HasDerivAt (fun s : ℝ => 3 + Real.smoothTransition (2 * s - 1 / 2))
      (2 * deriv Real.smoothTransition (2 * s - 1 / 2)) s := h1.congr_deriv (by ring)
  exact EuclideanSurface.hasDerivAt_vec3 hx (hasDerivAt_const s (0 : ℝ))
    (((hasDerivAt_mul_one_sub s).const_mul (2 * c)).const_sub h)

/-- The arcs are regular. -/
theorem deriv_figure12Arc_ne_zero {h c : ℝ} (β γ δ : ℝ) (hh : 0 < h) (hc : 0 < c)
    (j : Fin 3) (s : ℝ) : deriv (figure12Arc h c β γ δ j) s ≠ 0 := by
  intro e
  fin_cases j
  · change deriv (figure12Arc h c β γ δ 0) s = 0 at e
    rw [(hasDerivAt_figure12Arc_zero h c β γ δ s).deriv] at e
    have e2 : h = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    exact hh.ne' e2
  · change deriv (figure12Arc h c β γ δ 1) s = 0 at e
    rw [(hasDerivAt_figure12Arc_one h c β γ δ s).deriv] at e
    have e2 : -h = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    exact hh.ne' (neg_eq_zero.1 e2)
  · change deriv (figure12Arc h c β γ δ 2) s = 0 at e
    rw [(hasDerivAt_figure12Arc_two h c β γ δ s).deriv] at e
    have e0 : 2 * deriv Real.smoothTransition (2 * s - 1 / 2) = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have e2 : -(2 * c * (1 - 2 * s)) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    have e3 : c * (1 - 2 * s) = 0 := by linarith
    have hs : 2 * s - 1 / 2 = 1 / 2 := by
      rcases mul_eq_zero.1 e3 with h0 | h0
      · exact absurd h0 hc.ne'
      · linarith
    rw [hs, Real.smoothTransition_hasDerivAt_half.deriv] at e0
    norm_num at e0

/-- Distinct points of the arcs have distinct images. -/
theorem figure12Arc_injective {h c β γ δ : ℝ} (hh : 0 < h) (hc : 0 < c) (hβ : |β| ≤ 1)
    (hδ : |δ| ≤ 1) {j j' : Fin 3} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : figure12Arc h c β γ δ j s = figure12Arc h c β γ δ j' s') : j = j' ∧ s = s' := by
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
  have hst := Real.smoothTransition.nonneg (2 * s - 1 / 2)
  have hst' := Real.smoothTransition.nonneg (2 * s' - 1 / 2)
  have hq : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
  have hq' : 0 ≤ s' * (1 - s') := mul_nonneg hs'.1 (sub_nonneg.2 hs'.2)
  have hq4 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hq4' : s' * (1 - s') ≤ 1 / 4 := by nlinarith [sq_nonneg (s' - 1 / 2)]
  obtain ⟨hβ1, hβ2⟩ := abs_le.1 hβ
  have hb := mul_le_mul_of_nonneg_right hβ2 hq
  have hb' := mul_le_mul_of_nonneg_right hβ2 hq'
  have hb1 := mul_le_mul_of_nonneg_right hβ1 hq
  have hb1' := mul_le_mul_of_nonneg_right hβ1 hq'
  obtain ⟨hδ1, hδ2⟩ := abs_le.1 hδ
  have hqq : (s * (1 - s)) ^ 2 ≤ 1 / 16 := by nlinarith
  have hqq' : (s' * (1 - s')) ^ 2 ≤ 1 / 16 := by nlinarith
  have hd := mul_le_mul_of_nonneg_right hδ2 (sq_nonneg (s * (1 - s)))
  have hd' := mul_le_mul_of_nonneg_right hδ2 (sq_nonneg (s' * (1 - s')))
  have hd1 := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg (s * (1 - s)))
  have hd1' := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg (s' * (1 - s')))
  fin_cases j <;> fin_cases j'
  · exact ⟨rfl, mul_left_cancel₀ hh.ne' e2⟩
  · exfalso
    have e0' : 1 + β * (s * (1 - s)) + δ * (s * (1 - s)) ^ 2 = 2 := e0
    linarith
  · exfalso
    have e0' : 1 + β * (s * (1 - s)) + δ * (s * (1 - s)) ^ 2 =
        3 + Real.smoothTransition (2 * s' - 1 / 2) := e0
    linarith
  · exfalso
    have e0' : (2 : ℝ) = 1 + β * (s' * (1 - s')) + δ * (s' * (1 - s')) ^ 2 := e0
    linarith
  · have e2' : h * (1 - s) = h * (1 - s') := e2
    exact ⟨rfl, by linarith [mul_left_cancel₀ hh.ne' e2']⟩
  · exfalso
    have e0' : (2 : ℝ) = 3 + Real.smoothTransition (2 * s' - 1 / 2) := e0
    linarith
  · exfalso
    have e0' : 3 + Real.smoothTransition (2 * s - 1 / 2) =
        1 + β * (s' * (1 - s')) + δ * (s' * (1 - s')) ^ 2 := e0
    linarith
  · exfalso
    have e0' : 3 + Real.smoothTransition (2 * s - 1 / 2) = (2 : ℝ) := e0
    linarith
  · have e0' : 3 + Real.smoothTransition (2 * s - 1 / 2) =
        3 + Real.smoothTransition (2 * s' - 1 / 2) := e0
    have e2' : h - 2 * c * (s * (1 - s)) = h - 2 * c * (s' * (1 - s')) := e2
    have e3 : c * (s * (1 - s)) = c * (s' * (1 - s')) := by linarith
    have e4 : (s - s') * (1 - s - s') = 0 := by
      have := mul_left_cancel₀ hc.ne' e3
      ring_nf
      ring_nf at this
      linarith
    rcases mul_eq_zero.1 e4 with h1 | h1
    · exact ⟨rfl, by linarith⟩
    · have hs'' : 2 * s' - 1 / 2 = 1 - (2 * s - 1 / 2) := by linarith
      rw [hs'', Real.smoothTransition_one_sub] at e0'
      have e5 : Real.smoothTransition (2 * s - 1 / 2) = 1 / 2 := by linarith
      have e6 := Real.smoothTransition_eq_half_iff.1 e5
      exact ⟨rfl, by linarith⟩

/-- The end points of the arcs. -/
theorem figure12Arc_ends (h c β γ δ : ℝ) :
    figure12Arc h c β γ δ 0 0 = !₂[1, 0, 0] ∧ figure12Arc h c β γ δ 0 1 = !₂[1, 0, h] ∧
      figure12Arc h c β γ δ 1 0 = !₂[2, 0, h] ∧ figure12Arc h c β γ δ 1 1 = !₂[2, 0, 0] ∧
      figure12Arc h c β γ δ 2 0 = !₂[3, 0, h] ∧ figure12Arc h c β γ δ 2 1 = !₂[4, 0, h] := by
  have h0 : Real.smoothTransition (2 * 0 - 1 / 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h1 : Real.smoothTransition (2 * 1 - 1 / 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [figure12Arc_zero]
    norm_num
  · rw [figure12Arc_zero]
    norm_num
  · rw [figure12Arc_one]
    norm_num
  · rw [figure12Arc_one]
    norm_num
  · rw [figure12Arc_two, h0]
    norm_num
  · rw [figure12Arc_two, h1]
    norm_num

/-- The interior points of the arcs lie in the open box of width `5` and height `h`. -/
theorem figure12Arc_mem {h c β γ δ : ℝ} (hc : 0 < c) (hch : c < 2 * h) (hβ : |β| ≤ 1)
    (hγ : |γ| ≤ 1) (hδ : |δ| ≤ 1) (j : Fin 3) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    figure12Arc h c β γ δ j s ∈ tangleBoxInterior 5 h := by
  obtain ⟨hs0, hs1⟩ := hs
  have hst := Real.smoothTransition.nonneg (2 * s - 1 / 2)
  have hst1 := Real.smoothTransition.le_one (2 * s - 1 / 2)
  have hq : 0 < s * (1 - s) := mul_pos hs0 (sub_pos.2 hs1)
  have hq4 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  obtain ⟨hβ1, hβ2⟩ := abs_le.1 hβ
  obtain ⟨hγ1, hγ2⟩ := abs_le.1 hγ
  have hb := mul_le_mul_of_nonneg_right hβ2 hq.le
  have hb1 := mul_le_mul_of_nonneg_right hβ1 hq.le
  have hg := mul_le_mul_of_nonneg_right hγ2 hq.le
  have hg1 := mul_le_mul_of_nonneg_right hγ1 hq.le
  obtain ⟨hδ1, hδ2⟩ := abs_le.1 hδ
  have hqq : (s * (1 - s)) ^ 2 ≤ 1 / 16 := by nlinarith
  have hd := mul_le_mul_of_nonneg_right hδ2 (sq_nonneg (s * (1 - s)))
  have hd1 := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg (s * (1 - s)))
  have hh : 0 < h := by linarith
  fin_cases j
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · change 0 < 1 + β * (s * (1 - s)) + δ * (s * (1 - s)) ^ 2
      linarith
    · change 1 + β * (s * (1 - s)) + δ * (s * (1 - s)) ^ 2 < 5
      linarith
    · change -1 < γ * (s * (1 - s))
      linarith
    · change γ * (s * (1 - s)) < 1
      linarith
    · change 0 < h * s
      positivity
    · change h * s < h
      nlinarith
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · change (0 : ℝ) < 2
      norm_num
    · change (2 : ℝ) < 5
      norm_num
    · change (-1 : ℝ) < 0
      norm_num
    · change (0 : ℝ) < 1
      norm_num
    · change 0 < h * (1 - s)
      exact mul_pos hh (sub_pos.2 hs1)
    · change h * (1 - s) < h
      nlinarith
  · have hcq := mul_pos hc hq
    have hcq4 := mul_le_mul_of_nonneg_left hq4 hc.le
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · change 0 < 3 + Real.smoothTransition (2 * s - 1 / 2)
      linarith
    · change 3 + Real.smoothTransition (2 * s - 1 / 2) < 5
      linarith
    · change (-1 : ℝ) < 0
      norm_num
    · change (0 : ℝ) < 1
      norm_num
    · change 0 < h - 2 * c * (s * (1 - s))
      linarith
    · change h - 2 * c * (s * (1 - s)) < h
      linarith

/-- The tangle with the three arcs `Tangle.figure12Arc h c β γ δ`, in the box of width `5` and
height `h`: its bottom end points are `(1, 0, 0)`, `(2, 0, 0)` and its top end points
`(1, 0, h)`, …, `(4, 0, h)`. -/
def figure12 (h c β γ δ : ℝ) (hh : 0 < h) (hc : 0 < c) (hch : c < 2 * h) (hβ : |β| ≤ 1)
    (hγ : |γ| ≤ 1) (hδ : |δ| ≤ 1) : Tangle TangleSkeleton.figure12 where
  width := 5
  height := h
  width_pos := by norm_num
  height_pos := hh
  circ i := i.elim0
  arc := figure12Arc h c β γ δ
  circ_contDiff i := i.elim0
  arc_contDiff j := contDiff_figure12Arc contDiff_const contDiff_const contDiff_const
    contDiff_const contDiff_const contDiff_id j
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero j s _ := deriv_figure12Arc_ne_zero β γ δ hh hc j s
  injective := by
    rintro (⟨i, _⟩ | ⟨j, s, hs⟩) (⟨i', _⟩ | ⟨j', s', hs'⟩) e
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · obtain ⟨rfl, rfl⟩ := figure12Arc_injective hh hc hβ hδ hs hs' e
      rfl
  topX k := (k.val : ℝ) + 1
  bottomX k := (k.val : ℝ) + 1
  topX_strictMono _ _ hab := (add_lt_add_iff_right 1).2 (Nat.cast_lt.2 hab)
  bottomX_strictMono _ _ hab := (add_lt_add_iff_right 1).2 (Nat.cast_lt.2 hab)
  topX_mem k := by
    have hk : (k.val : ℝ) + 1 ≤ 4 := by exact_mod_cast k.isLt
    exact ⟨by positivity, by linarith⟩
  bottomX_mem k := by
    have hk : (k.val : ℝ) + 1 ≤ 2 := by exact_mod_cast k.isLt
    exact ⟨by positivity, by linarith⟩
  arc_end j b := by
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := figure12Arc_ends h c β γ δ
    fin_cases j <;> cases b
    · refine e1.trans ?_
      change (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[((0 : Fin 2).val : ℝ) + 1, 0, 0]
      norm_num
    · refine e2.trans ?_
      change (!₂[1, 0, h] : EuclideanSpace ℝ (Fin 3)) = !₂[((0 : Fin 4).val : ℝ) + 1, 0, h]
      norm_num
    · refine e3.trans ?_
      change (!₂[2, 0, h] : EuclideanSpace ℝ (Fin 3)) = !₂[((1 : Fin 4).val : ℝ) + 1, 0, h]
      norm_num
    · refine e4.trans ?_
      change (!₂[2, 0, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[((1 : Fin 2).val : ℝ) + 1, 0, 0]
      norm_num
    · refine e5.trans ?_
      change (!₂[3, 0, h] : EuclideanSpace ℝ (Fin 3)) = !₂[((2 : Fin 4).val : ℝ) + 1, 0, h]
      norm_num
    · refine e6.trans ?_
      change (!₂[4, 0, h] : EuclideanSpace ℝ (Fin 3)) = !₂[((3 : Fin 4).val : ℝ) + 1, 0, h]
      norm_num
  circ_mem i := i.elim0
  arc_mem j _ hs := figure12Arc_mem hc hch hβ hγ hδ j hs

section Fields

variable {h c β γ δ : ℝ} (hh : 0 < h) (hc : 0 < c) (hch : c < 2 * h) (hβ : |β| ≤ 1)
  (hγ : |γ| ≤ 1) (hδ : |δ| ≤ 1)

/-- The width of the box of the tangle. -/
theorem figure12_width : (figure12 h c β γ δ hh hc hch hβ hγ hδ).width = 5 :=
  rfl

/-- The height of the box of the tangle. -/
theorem figure12_height : (figure12 h c β γ δ hh hc hch hβ hγ hδ).height = h :=
  rfl

/-- The top end points of the tangle lie above `1`, `2`, `3`, `4`. -/
theorem figure12_topX :
    (figure12 h c β γ δ hh hc hch hβ hγ hδ).topX = fun k => (k.val : ℝ) + 1 :=
  rfl

/-- The bottom end points of the tangle lie at `1`, `2`. -/
theorem figure12_bottomX :
    (figure12 h c β γ δ hh hc hch hβ hγ hδ).bottomX = fun k => (k.val : ℝ) + 1 :=
  rfl

/-- The arcs of the tangle. -/
theorem figure12_arc :
    (figure12 h c β γ δ hh hc hch hβ hγ hδ).arc = figure12Arc h c β γ δ :=
  rfl

end Fields

/-- The tangle depends on its parameters only. -/
theorem figure12_congr {h c β γ δ h' c' β' γ' δ' : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hch : c < 2 * h) (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1) (hδ : |δ| ≤ 1) (hh' : 0 < h')
    (hc' : 0 < c') (hch' : c' < 2 * h') (hβ' : |β'| ≤ 1) (hγ' : |γ'| ≤ 1) (hδ' : |δ'| ≤ 1)
    (eh : h = h') (ec : c = c') (eβ : β = β') (eγ : γ = γ') (eδ : δ = δ') :
    figure12 h c β γ δ hh hc hch hβ hγ hδ = figure12 h' c' β' γ' δ' hh' hc' hch' hβ' hγ' hδ' := by
  subst eh ec eβ eγ eδ
  rfl

/-- The coordinates in the directions of `x` and `y` of the velocity of the arcs, on the first
and on the last quarter of each arc: they vanish but for the first strand. -/
theorem figure12_deriv_near_ends {h c β γ δ : ℝ} (hh : 0 < h) (hc : 0 < c) (hch : c < 2 * h)
    (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1) (hδ : |δ| ≤ 1) (j : Fin 3) {s : ℝ}
    (hs : s ∈ Icc 0 (1 / 4) ∪ Icc (3 / 4) 1) :
    deriv ((figure12 h c β γ δ hh hc hch hβ hγ hδ).arc j) s 0 =
        (if j = 0 then β * (1 - 2 * s) + δ * (2 * (s * (1 - s)) * (1 - 2 * s)) else 0) ∧
      deriv ((figure12 h c β γ δ hh hc hch hβ hγ hδ).arc j) s 1 =
        if j = 0 then γ * (1 - 2 * s) else 0 := by
  change deriv (figure12Arc h c β γ δ j) s 0 = _ ∧ deriv (figure12Arc h c β γ δ j) s 1 = _
  fin_cases j
  · change deriv (figure12Arc h c β γ δ 0) s 0 = _ ∧ deriv (figure12Arc h c β γ δ 0) s 1 = _
    rw [(hasDerivAt_figure12Arc_zero h c β γ δ s).deriv]
    exact ⟨rfl, rfl⟩
  · change deriv (figure12Arc h c β γ δ 1) s 0 = _ ∧ deriv (figure12Arc h c β γ δ 1) s 1 = _
    rw [(hasDerivAt_figure12Arc_one h c β γ δ s).deriv]
    exact ⟨rfl, rfl⟩
  · change deriv (figure12Arc h c β γ δ 2) s 0 = _ ∧ deriv (figure12Arc h c β γ δ 2) s 1 = _
    rw [(hasDerivAt_figure12Arc_two h c β γ δ s).deriv]
    refine ⟨?_, rfl⟩
    change 2 * deriv Real.smoothTransition (2 * s - 1 / 2) = 0
    rcases hs with hs | hs
    · rw [Real.deriv_smoothTransition_of_nonpos (by linarith [hs.2]), mul_zero]
    · rw [Real.deriv_smoothTransition_of_one_le (by linarith [hs.1]), mul_zero]

/-- The arcs of the tangle are vertical near their end points exactly when the first strand is
straight: the velocity of the first strand at the point `s` has the coordinates
`β (1 - 2 s) + 2 δ s (1 - s) (1 - 2 s)` and `γ (1 - 2 s)` in the directions of `x` and `y`. -/
theorem figure12_vertical_iff {h c β γ δ : ℝ} (hh : 0 < h) (hc : 0 < c) (hch : c < 2 * h)
    (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1) (hδ : |δ| ≤ 1) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ j, ∀ s ∈ Icc 0 ε ∪ Icc (1 - ε) 1,
      deriv ((figure12 h c β γ δ hh hc hch hβ hγ hδ).arc j) s 0 = 0 ∧
        deriv ((figure12 h c β γ δ hh hc hch hβ hγ hδ).arc j) s 1 = 0) ↔
      β = 0 ∧ γ = 0 ∧ δ = 0 := by
  constructor
  · rintro ⟨ε, hε, hv⟩
    have h0 := hv (0 : Fin 3) 0 (Or.inl ⟨le_rfl, hε.le⟩)
    change deriv (figure12Arc h c β γ δ 0) 0 0 = 0 ∧ deriv (figure12Arc h c β γ δ 0) 0 1 = 0 at h0
    rw [(hasDerivAt_figure12Arc_zero h c β γ δ 0).deriv] at h0
    have h1 : β * (1 - 2 * 0) + δ * (2 * (0 * (1 - 0)) * (1 - 2 * 0)) = 0 := h0.1
    have h2 : γ * (1 - 2 * 0) = 0 := h0.2
    have hβ0 : β = 0 := by linarith
    refine ⟨hβ0, by linarith, ?_⟩
    have hm : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
    have hm4 : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
    have h3 := hv (0 : Fin 3) (min ε (1 / 4)) (Or.inl ⟨hm.le, min_le_left _ _⟩)
    change deriv (figure12Arc h c β γ δ 0) (min ε (1 / 4)) 0 = 0 ∧
      deriv (figure12Arc h c β γ δ 0) (min ε (1 / 4)) 1 = 0 at h3
    rw [(hasDerivAt_figure12Arc_zero h c β γ δ (min ε (1 / 4))).deriv] at h3
    have h4 : β * (1 - 2 * min ε (1 / 4)) +
        δ * (2 * (min ε (1 / 4) * (1 - min ε (1 / 4))) * (1 - 2 * min ε (1 / 4))) = 0 := h3.1
    rw [hβ0, zero_mul, zero_add] at h4
    have hpos : 0 < 2 * (min ε (1 / 4) * (1 - min ε (1 / 4))) * (1 - 2 * min ε (1 / 4)) :=
      mul_pos (mul_pos two_pos (mul_pos hm (by linarith))) (by linarith)
    exact (mul_eq_zero.1 h4).resolve_right hpos.ne'
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨1 / 4, by norm_num, fun j s hs => ?_⟩
    change deriv (figure12Arc h c 0 0 0 j) s 0 = 0 ∧ deriv (figure12Arc h c 0 0 0 j) s 1 = 0
    fin_cases j
    · change deriv (figure12Arc h c 0 0 0 0) s 0 = 0 ∧ deriv (figure12Arc h c 0 0 0 0) s 1 = 0
      rw [(hasDerivAt_figure12Arc_zero h c 0 0 0 s).deriv]
      refine ⟨?_, zero_mul _⟩
      change 0 * (1 - 2 * s) + 0 * (2 * (s * (1 - s)) * (1 - 2 * s)) = 0
      rw [zero_mul, zero_mul, add_zero]
    · change deriv (figure12Arc h c 0 0 0 1) s 0 = 0 ∧ deriv (figure12Arc h c 0 0 0 1) s 1 = 0
      rw [(hasDerivAt_figure12Arc_one h c 0 0 0 s).deriv]
      exact ⟨rfl, rfl⟩
    · change deriv (figure12Arc h c 0 0 0 2) s 0 = 0 ∧ deriv (figure12Arc h c 0 0 0 2) s 1 = 0
      rw [(hasDerivAt_figure12Arc_two h c 0 0 0 s).deriv]
      refine ⟨?_, rfl⟩
      change 2 * deriv Real.smoothTransition (2 * s - 1 / 2) = 0
      rcases hs with hs | hs
      · rw [Real.deriv_smoothTransition_of_nonpos (by linarith [hs.2]), mul_zero]
      · rw [Real.deriv_smoothTransition_of_one_le (by linarith [hs.1]), mul_zero]

/-- Rescaling the heights by the factor `l` turns the tangle with the parameters `h`, `c` into
the tangle with the parameters `l h`, `l c`. -/
theorem figure12_toFun_smul {l h c β γ δ : ℝ} (hl : 0 < l) (hh : 0 < h) (hc : 0 < c)
    (hch : c < 2 * h) (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1) (hδ : |δ| ≤ 1)
    (p : TangleSkeleton.figure12.Point) :
    (figure12 (l * h) (l * c) β γ δ (mul_pos hl hh) (mul_pos hl hc)
        (by nlinarith) hβ hγ hδ).toFun p =
      !₂[(figure12 h c β γ δ hh hc hch hβ hγ hδ).toFun p 0,
        (figure12 h c β γ δ hh hc hch hβ hγ hδ).toFun p 1,
        l * (figure12 h c β γ δ hh hc hch hβ hγ hδ).toFun p 2] := by
  rcases p with ⟨i, _⟩ | ⟨j, s⟩
  · exact i.elim0
  · change figure12Arc (l * h) (l * c) β γ δ j s =
      !₂[figure12Arc h c β γ δ j s 0, figure12Arc h c β γ δ j s 1, l * figure12Arc h c β γ δ j s 2]
    fin_cases j
    · change (!₂[1 + β * ((s : ℝ) * (1 - s)) + δ * ((s : ℝ) * (1 - s)) ^ 2,
          γ * ((s : ℝ) * (1 - s)), l * h * s] : EuclideanSpace ℝ (Fin 3)) =
        !₂[1 + β * ((s : ℝ) * (1 - s)) + δ * ((s : ℝ) * (1 - s)) ^ 2,
          γ * ((s : ℝ) * (1 - s)), l * (h * s)]
      rw [mul_assoc]
    · change (!₂[2, 0, l * h * (1 - (s : ℝ))] : EuclideanSpace ℝ (Fin 3)) =
        !₂[2, 0, l * (h * (1 - (s : ℝ)))]
      rw [mul_assoc]
    · change (!₂[3 + Real.smoothTransition (2 * (s : ℝ) - 1 / 2), 0,
          l * h - 2 * (l * c) * ((s : ℝ) * (1 - s))] : EuclideanSpace ℝ (Fin 3)) =
        !₂[3 + Real.smoothTransition (2 * (s : ℝ) - 1 / 2), 0,
          l * (h - 2 * c * ((s : ℝ) * (1 - s)))]
      have e : l * h - 2 * (l * c) * ((s : ℝ) * (1 - s)) =
          l * (h - 2 * c * ((s : ℝ) * (1 - s))) := by ring
      rw [e]

/-- Raising the box by `l` raises the arch by `l`. -/
theorem figure12Arc_two_add {h h' l : ℝ} (e : h' = h + l) (c β γ δ : ℝ) :
    figure12Arc h' c β γ δ 2 = fun s => figure12Arc h c β γ δ 2 s + !₂[0, 0, l] := by
  subst e
  funext s
  rw [figure12Arc_two, figure12Arc_two]
  ext i
  fin_cases i
  · simp
  · simp
  · change h + l - 2 * c * (s * (1 - s)) = h - 2 * c * (s * (1 - s)) + l
    ring

/-- The oriented image of the arch in the box raised by `l` is the oriented image of the arch,
raised by `l`. -/
theorem image_unitTangent_figure12Arc_two {h h' l : ℝ} (e : h' = h + l) (c β γ δ : ℝ) :
    unitTangent (figure12Arc h' c β γ δ 2) '' Icc 0 1 =
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => (q.1 + !₂[0, 0, l], q.2)) ''
        (unitTangent (figure12Arc h c β γ δ 2) '' Icc 0 1) := by
  rw [figure12Arc_two_add e, image_image]
  exact image_congr fun s _ => unitTangent_add_const _ _ s

/-- The union of three sets indexed by `Fin 3`. -/
theorem iUnion_fin_three {α : Type*} (A : Fin 3 → Set α) : ⋃ j, A j = A 0 ∪ A 1 ∪ A 2 := by
  ext q
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl (Or.inl hj)
    · exact Or.inl (Or.inr hj)
    · exact Or.inr hj
  · rintro ((hj | hj) | hj)
    · exact ⟨0, hj⟩
    · exact ⟨1, hj⟩
    · exact ⟨2, hj⟩

/-- The oriented image of the tangle with a straight first strand: the segment above the point
`(1, 0, 0)` with the unit vector that points upwards, the segment above the point `(2, 0, 0)`
with the unit vector that points downwards, and the oriented image of the arch. -/
theorem orientedImage_figure12 {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (hch : c < 2 * h)
    (h0 : |(0 : ℝ)| ≤ 1) :
    (figure12 h c 0 0 0 hh hc hch h0 h0 h0).orientedImage =
      (fun z => ((!₂[1, 0, z] : EuclideanSpace ℝ (Fin 3)),
          (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))) '' Icc 0 h ∪
        (fun z => ((!₂[2, 0, z] : EuclideanSpace ℝ (Fin 3)),
          (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)))) '' Icc 0 h ∪
        unitTangent (figure12Arc h c 0 0 0 2) '' Icc 0 1 := by
  have hcirc : (⋃ i : Fin TangleSkeleton.figure12.circles, range (unitTangent fun t =>
      (figure12 h c 0 0 0 hh hc hch h0 h0 h0).circ i (Circle.exp t))) = ∅ :=
    iUnion_eq_empty.2 fun i => i.elim0
  have e0 : figure12Arc h c 0 0 0 0 = fun t => !₂[1, 0, 0 + h * t] := by
    funext t
    rw [figure12Arc_zero]
    simp
  have e1 : figure12Arc h c 0 0 0 1 = fun t => !₂[2, 0, 0 + h * (1 - t)] := by
    funext t
    rw [figure12Arc_one]
    simp
  have hu := image_unitTangent_strand_up 1 0 hh
  have hd := image_unitTangent_strand_down 2 0 hh
  rw [zero_add] at hu hd
  rw [orientedImage, hcirc, empty_union, figure12_arc]
  change ⋃ j : Fin 3, unitTangent (figure12Arc h c 0 0 0 j) '' Icc 0 1 = _
  rw [iUnion_fin_three, e0, e1, hu, hd]

end Tangle

/-- The tangle with two bottom and four top end points, in the box of width `5` and height `1`:
an upward strand from the bottom point `1` to the top point `1`, a downward strand from the top
point `2` to the bottom point `2`, and an arch of depth `1/2` from the top point `3` to the top
point `4`. -/
def figure12Tangle : Σ X : TangleSkeleton, Tangle X :=
  ⟨TangleSkeleton.figure12,
    Tangle.figure12 1 1 0 0 0 one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩
