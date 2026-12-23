/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TangleSkeleton.Figure
import Canon.Topology.Knot.Invariant.Basic

/-!
# Tangles on which the height is read off: vertical circles and caps over a profile

Two families of tangles in the plane `y = 0` whose third coordinate, the height, is explicit.

* A chain of vertical unit circles: the `i`-th circle has centre `(3 i + 2, 0, c i + 2)`, so the
  circles are side by side and each is `c` higher than the one before.  Along the circle of
  index `i` the height at the angle `θ` is `c i + 2 + sin θ`: its critical points are the top and
  the bottom of the circle, at the heights `c i + 3` and `c i + 1`.
* A cap over a profile `z`: the arc `s ↦ (1 + s, 0, z s)` from the bottom point `1` to the bottom
  point `2`, where `z` is smooth, vanishes at `0` and at `1` and takes values in `(0, 2)` between
  them.  Along the arc the height is `z` itself.

## Main definitions

* `Tangle.circleChain n c hc`: the chain of `n` vertical circles of slope `0 ≤ c ≤ 2`, a tangle
  without arcs in the box of width `3 n + 1` and height `2 n + 3`.
* `Tangle.graphCap z hz h0 h1 hpos`: the cap over the profile `z`, a tangle with one arc in the
  box of width `3` and height `2`.
* `Tangle.parabolaCap`, `Tangle.flatCap`, `Tangle.doubleCap`: the caps over `4 s (1 - s)`, over
  `1 - (2 s - 1) ^ 4` and over `1 + (2 s - 1) ^ 2 - 2 (2 s - 1) ^ 4`.

## Main statements

* `Tangle.circleChain_circ_exp`, `Tangle.graphCap_arc`: the coordinates.
* `Tangle.periodic_deriv`: the derivative of a periodic curve is periodic.
* `Tangle.circleChainPoint_eq_iff_two`: on a chain of two circles, the tops and bottoms of the
  circles lie at four different heights exactly when the slope is neither `0` nor `2`.
* `Tangle.deriv_flatProfile`, `Tangle.deriv_doubleProfile` and their companions: the derivatives
  of the three profiles.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Tangle

/-! ### Periodic curves -/

/-- The derivative of a periodic curve is periodic, with the same period. -/
theorem periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {p : ℝ}
    (h : Function.Periodic f p) : Function.Periodic (deriv f) p := fun x => by
  rw [← deriv_comp_add_const, funext h]

/-! ### Sines and cosines -/

/-- The derivative of `θ ↦ a + sin θ` is the cosine. -/
theorem deriv_const_add_sin (a : ℝ) : deriv (fun θ => a + sin θ) = cos :=
  funext fun θ => ((hasDerivAt_sin θ).const_add a).deriv

/-- The second derivative of `θ ↦ a + sin θ` is minus the sine. -/
theorem deriv_deriv_const_add_sin (a : ℝ) : deriv (deriv fun θ => a + sin θ) = fun θ => -sin θ := by
  rw [deriv_const_add_sin]
  exact funext fun θ => (hasDerivAt_cos θ).deriv

/-- The derivative of `θ ↦ a + cos θ` is minus the sine. -/
theorem deriv_const_add_cos (a : ℝ) : deriv (fun θ => a + cos θ) = fun θ => -sin θ :=
  funext fun θ => ((hasDerivAt_cos θ).const_add a).deriv

/-- Where the cosine vanishes, the sine is `1` or `-1`. -/
theorem sin_eq_one_or_neg_one {θ : ℝ} (h : cos θ = 0) : sin θ = 1 ∨ sin θ = -1 := by
  have e := sin_sq_add_cos_sq θ
  rw [h] at e
  have e' : (sin θ - 1) * (sin θ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 e' with e1 | e1
  · exact .inl (by linarith)
  · exact .inr (by linarith)

/-! ### A chain of vertical circles -/

/-- The point `(3 i + 2 + Re w, 0, c i + 2 + Im w)` of the vertical unit circle with centre
`(3 i + 2, 0, c i + 2)`. -/
def circleChainPoint (c : ℝ) (i : ℕ) (w : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 * i + 2 + (w : ℂ).re, 0, c * i + 2 + (w : ℂ).im]

/-- At the angle `θ` the point of the circle of index `i` is
`(3 i + 2 + cos θ, 0, c i + 2 + sin θ)`. -/
theorem circleChainPoint_exp (c : ℝ) (i : ℕ) (θ : ℝ) :
    circleChainPoint c i (Circle.exp θ) = !₂[3 * i + 2 + cos θ, 0, c * i + 2 + sin θ] := by
  rw [circleChainPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The velocity of the circle of index `i` at the angle `θ` is `(-sin θ, 0, cos θ)`. -/
theorem hasDerivAt_circleChainPoint (c : ℝ) (i : ℕ) (θ : ℝ) :
    HasDerivAt (fun t => circleChainPoint c i (Circle.exp t)) !₂[-sin θ, 0, cos θ] θ := by
  rw [funext (circleChainPoint_exp c i)]
  exact EuclideanSurface.hasDerivAt_vec3 ((hasDerivAt_cos θ).const_add _)
    (hasDerivAt_const θ (0 : ℝ)) ((hasDerivAt_sin θ).const_add _)

/-- The real part of a point of the unit circle lies between `-1` and `1`. -/
theorem circle_re_mem (w : Circle) : (w : ℂ).re ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((Complex.abs_re_le_norm (w : ℂ)).trans_eq (Circle.norm_coe w))

/-- The imaginary part of a point of the unit circle lies between `-1` and `1`. -/
theorem circle_im_mem (w : Circle) : (w : ℂ).im ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((Complex.abs_im_le_norm (w : ℂ)).trans_eq (Circle.norm_coe w))

/-- Two points of the circles of a chain are equal only if they lie on the same circle and are
the same point of it. -/
theorem circleChainPoint_injective {c : ℝ} {i i' : ℕ} {w w' : Circle}
    (h : circleChainPoint c i w = circleChainPoint c i' w') : i = i' ∧ w = w' := by
  have h0 : 3 * (i : ℝ) + 2 + (w : ℂ).re = 3 * (i' : ℝ) + 2 + (w' : ℂ).re :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h2 : c * (i : ℝ) + 2 + (w : ℂ).im = c * (i' : ℝ) + 2 + (w' : ℂ).im :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have hw := circle_re_mem w
  have hw' := circle_re_mem w'
  have hii : i = i' := by
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hlt
      linarith [hw.1, hw.2, hw'.1, hw'.2]
    · exact heq
    · have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hgt
      linarith [hw.1, hw.2, hw'.1, hw'.2]
  subst hii
  exact ⟨rfl, Circle.ext (Complex.ext (by linarith) (by linarith))⟩

/-- The chain of `n` vertical unit circles of slope `c`, for `0 ≤ c ≤ 2`: the circle of index
`i` lies in the plane `y = 0` and has centre `(3 i + 2, 0, c i + 2)`; the box has width
`3 n + 1` and height `2 n + 3`. -/
def circleChain (n : ℕ) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2) : Tangle (TangleSkeleton.ofLink n) where
  width := 3 * n + 1
  height := 2 * n + 3
  width_pos := by positivity
  height_pos := by positivity
  circ i w := circleChainPoint c i w
  arc j := j.elim0
  circ_contDiff i := by
    rw [funext (circleChainPoint_exp c i)]
    exact contDiff_vec3 (contDiff_const.add contDiff_cos) contDiff_const
      (contDiff_const.add contDiff_sin)
  arc_contDiff j := j.elim0
  circ_deriv_ne_zero i θ h := by
    rw [(hasDerivAt_circleChainPoint c i θ).deriv] at h
    have h0 : -sin θ = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h2 : cos θ = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have e := sin_sq_add_cos_sq θ
    rw [h2, neg_eq_zero.1 h0] at e
    norm_num at e
  arc_deriv_ne_zero j := j.elim0
  injective := by
    rintro (⟨i, w⟩ | ⟨j, _⟩) (⟨i', w'⟩ | ⟨j', _⟩) h
    · obtain ⟨hi, hw⟩ := circleChainPoint_injective h
      have hi' : i = i' := Fin.ext hi
      have hw' : w = w' := hw
      rw [hi', hw']
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  topX k := k.elim0
  bottomX k := k.elim0
  topX_strictMono a := a.elim0
  bottomX_strictMono a := a.elim0
  topX_mem k := k.elim0
  bottomX_mem k := k.elim0
  arc_end j := j.elim0
  circ_mem i w := by
    have hw := circle_re_mem w
    have hw' := circle_im_mem w
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ c * ((i : ℕ) : ℝ) := mul_nonneg hc.1 hi0
    have h2 : c * ((i : ℕ) : ℝ) ≤ 2 * ((i : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hc.2 hi0
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · show (0 : ℝ) < 3 * ((i : ℕ) : ℝ) + 2 + (w : ℂ).re
      linarith [hw.1]
    · show 3 * ((i : ℕ) : ℝ) + 2 + (w : ℂ).re < 3 * (n : ℝ) + 1
      linarith [hw.2]
    · show (-1 : ℝ) < 0
      norm_num
    · show (0 : ℝ) < 1
      norm_num
    · show (0 : ℝ) < c * ((i : ℕ) : ℝ) + 2 + (w : ℂ).im
      linarith [hw'.1]
    · show c * ((i : ℕ) : ℝ) + 2 + (w : ℂ).im < 2 * (n : ℝ) + 3
      linarith [hw'.2]
  arc_mem j := j.elim0

variable {n : ℕ} {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 2)

/-- The circles of the chain. -/
theorem circleChain_circ (i : Fin n) (w : Circle) :
    (circleChain n c hc).circ i w = circleChainPoint c i w :=
  rfl

/-- At the angle `θ` the point of the circle of index `i` of the chain is
`(3 i + 2 + cos θ, 0, c i + 2 + sin θ)`. -/
theorem circleChain_circ_exp (i : Fin n) (θ : ℝ) :
    (circleChain n c hc).circ i (Circle.exp θ) =
      !₂[3 * (i : ℕ) + 2 + cos θ, 0, c * (i : ℕ) + 2 + sin θ] :=
  circleChainPoint_exp c i θ

/-- The height along the circle of index `i` of the chain is `c i + 2 + sin θ`. -/
theorem circleChain_height (i : Fin n) :
    (fun θ => (circleChain n c hc).circ i (Circle.exp θ) 2) = fun θ => c * (i : ℕ) + 2 + sin θ :=
  funext fun θ => by rw [circleChain_circ_exp]; rfl

/-- The first coordinate along the circle of index `i` of the chain is `3 i + 2 + cos θ`. -/
theorem circleChain_abscissa (i : Fin n) :
    (fun θ => (circleChain n c hc).circ i (Circle.exp θ) 0) = fun θ => 3 * (i : ℕ) + 2 + cos θ :=
  funext fun θ => by rw [circleChain_circ_exp]; rfl

/-- Two critical points of the height on one circle of a chain that lie at the same height are
the same point: the top, or the bottom, of the circle. -/
theorem circleChainPoint_eq_of_sin_eq (c : ℝ) (i : ℕ) {s s' : ℝ} (hs : cos s = 0)
    (hs' : cos s' = 0) (h : sin s = sin s') :
    circleChainPoint c i (Circle.exp s) = circleChainPoint c i (Circle.exp s') := by
  rw [circleChainPoint_exp, circleChainPoint_exp, hs, hs', h]

/-- On a chain of two circles of slope `0 ≤ c ≤ 2`, any two critical points of the height at the
same height are the same point exactly when `c` is neither `0`, where the two tops are at the
same height, nor `2`, where the top of the first circle is at the height of the bottom of the
second. -/
theorem circleChainPoint_eq_iff_two {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 2) :
    (∀ (i : Fin 2) (s : ℝ) (i' : Fin 2) (s' : ℝ), cos s = 0 → cos s' = 0 →
        c * (i : ℕ) + 2 + sin s = c * (i' : ℕ) + 2 + sin s' →
        circleChainPoint c i (Circle.exp s) = circleChainPoint c i' (Circle.exp s')) ↔
      c ≠ 0 ∧ c ≠ 2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      have e := h 0 (π / 2) 1 (π / 2) cos_pi_div_two cos_pi_div_two (by simp)
      have e0 := (circleChainPoint_injective e).1
      norm_num at e0
    · rintro rfl
      have e := h 0 (π / 2) 1 (-(π / 2)) cos_pi_div_two
        (by rw [cos_neg, cos_pi_div_two]) (by rw [sin_neg, sin_pi_div_two]; norm_num)
      have e0 := (circleChainPoint_injective e).1
      norm_num at e0
  · rintro ⟨h0, h2⟩ i s i' s' hs hs' hh
    rcases sin_eq_one_or_neg_one hs with e | e <;> rcases sin_eq_one_or_neg_one hs' with e' | e' <;>
      rw [e, e'] at hh <;> fin_cases i <;> fin_cases i' <;>
      first
      | exact circleChainPoint_eq_of_sin_eq c _ hs hs' (e.trans e'.symm)
      | exact absurd (show c = 0 by simp at hh; linarith) h0
      | exact absurd (show c = 2 by simp at hh; linarith) h2
      | exact absurd hc.1 (by simp at hh; linarith)

/-! ### The cap over a profile -/

/-- The cap over a profile `z`: the arc `s ↦ (1 + s, 0, z s)` from the bottom point `1` to the
bottom point `2`, in the box of width `3` and height `2`.  The profile is smooth, vanishes at
`0` and at `1` and takes values in `(0, 2)` between them. -/
def graphCap (z : ℝ → ℝ) (hz : ContDiff ℝ ∞ z) (h0 : z 0 = 0) (h1 : z 1 = 0)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, z s ∈ Ioo (0 : ℝ) 2) : Tangle TangleSkeleton.bottomArc where
  width := 3
  height := 2
  width_pos := by norm_num
  height_pos := by norm_num
  circ i := i.elim0
  arc _ s := !₂[1 + s, 0, z s]
  circ_contDiff i := i.elim0
  arc_contDiff _ := contDiff_vec3 (contDiff_const.add contDiff_id) contDiff_const hz
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero _ s _ h := by
    have d := EuclideanSurface.hasDerivAt_vec3 ((hasDerivAt_id s).const_add 1)
      (hasDerivAt_const s (0 : ℝ)) ((hz.differentiable (by simp)) s).hasDerivAt
    have e : (1 : ℝ) = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (d.deriv.symm.trans h)
    exact one_ne_zero e
  injective := by
    rintro (⟨i, _⟩ | ⟨j, a, ha⟩) (⟨i', _⟩ | ⟨j', a', ha'⟩) e
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · have e0 : 1 + a = 1 + a' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
      obtain rfl : a = a' := by linarith
      rw [show j = j' from Subsingleton.elim (α := Fin 1) j j']
  topX k := k.elim0
  bottomX k := (k : ℕ) + 1
  topX_strictMono k := k.elim0
  bottomX_strictMono _ _ h := by simpa using h
  topX_mem k := k.elim0
  bottomX_mem k := by
    fin_cases k <;> norm_num
  arc_end _ b := by
    cases b
    · show (!₂[1 + 0, 0, z 0] : EuclideanSpace ℝ (Fin 3)) = !₂[(((0 : Fin 2) : ℕ) : ℝ) + 1, 0, 0]
      rw [h0]
      norm_num
    · show (!₂[1 + 1, 0, z 1] : EuclideanSpace ℝ (Fin 3)) = !₂[(((1 : Fin 2) : ℕ) : ℝ) + 1, 0, 0]
      rw [h1]
      norm_num
  circ_mem i := i.elim0
  arc_mem _ s hs :=
    ⟨⟨by show (0 : ℝ) < 1 + s; linarith [hs.1], by show 1 + s < (3 : ℝ); linarith [hs.2]⟩,
      ⟨by show (-1 : ℝ) < 0; norm_num, by show (0 : ℝ) < 1; norm_num⟩, hpos s hs⟩

/-- The arc of the cap over `z`. -/
theorem graphCap_arc (z : ℝ → ℝ) (hz : ContDiff ℝ ∞ z) (h0 : z 0 = 0) (h1 : z 1 = 0)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, z s ∈ Ioo (0 : ℝ) 2) (j : Fin 1) (s : ℝ) :
    (graphCap z hz h0 h1 hpos).arc j s = !₂[1 + s, 0, z s] :=
  rfl

/-- The height along the cap over `z` is `z`. -/
theorem graphCap_height (z : ℝ → ℝ) (hz : ContDiff ℝ ∞ z) (h0 : z 0 = 0) (h1 : z 1 = 0)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, z s ∈ Ioo (0 : ℝ) 2) (j : Fin 1) :
    (fun s => (graphCap z hz h0 h1 hpos).arc j s 2) = z :=
  rfl

/-! ### Three profiles -/

/-- The parabola `s ↦ 4 s (1 - s)`, with its maximum `1` at `s = 1 / 2`. -/
def parabolaProfile (s : ℝ) : ℝ := 4 * s * (1 - s)

/-- The quartic `s ↦ 1 - (2 s - 1) ^ 4`, with a flat maximum `1` at `s = 1 / 2`. -/
def flatProfile (s : ℝ) : ℝ := 1 - (2 * s - 1) ^ 4

/-- The quartic `s ↦ 1 + (2 s - 1) ^ 2 - 2 (2 s - 1) ^ 4`, with two maxima `9 / 8` at
`s = 1 / 4` and `s = 3 / 4` and the minimum `1` at `s = 1 / 2` between them. -/
def doubleProfile (s : ℝ) : ℝ := 1 + (2 * s - 1) ^ 2 - 2 * (2 * s - 1) ^ 4

/-- The parabola has the derivative `4 - 8 s` at `s`. -/
theorem hasDerivAt_parabolaProfile (s : ℝ) : HasDerivAt parabolaProfile (4 - 8 * s) s :=
  (((hasDerivAt_id' s).const_mul 4).mul ((hasDerivAt_id' s).const_sub 1)).congr_deriv (by ring)

/-- The derivative of the parabola is `4 - 8 s`. -/
theorem deriv_parabolaProfile : deriv parabolaProfile = fun s => 4 - 8 * s :=
  funext fun s => (hasDerivAt_parabolaProfile s).deriv

/-- The second derivative of the parabola is `-8`. -/
theorem deriv_deriv_parabolaProfile : deriv (deriv parabolaProfile) = fun _ => -8 := by
  rw [deriv_parabolaProfile]
  exact funext fun s => (((hasDerivAt_id' s).const_mul 8).const_sub 4).deriv.trans (by ring)

/-- The affine map `s ↦ 2 s - 1` has the derivative `2`. -/
theorem hasDerivAt_two_mul_sub_one (s : ℝ) : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 s := by
  simpa using ((hasDerivAt_id' s).const_mul 2).sub_const 1

/-- The derivative of the flat quartic is `-8 (2 s - 1) ^ 3`. -/
theorem deriv_flatProfile : deriv flatProfile = fun s => -8 * (2 * s - 1) ^ 3 :=
  funext fun s =>
    ((((hasDerivAt_two_mul_sub_one s).fun_pow 4).const_sub 1).congr_deriv (by ring)).deriv

/-- The second derivative of the flat quartic is `-48 (2 s - 1) ^ 2`. -/
theorem deriv_deriv_flatProfile : deriv (deriv flatProfile) = fun s => -48 * (2 * s - 1) ^ 2 := by
  rw [deriv_flatProfile]
  exact funext fun s =>
    ((((hasDerivAt_two_mul_sub_one s).fun_pow 3).const_mul (-8)).congr_deriv (by ring)).deriv

/-- The derivative of the quartic with two maxima is `4 (2 s - 1) (1 - 4 (2 s - 1) ^ 2)`. -/
theorem deriv_doubleProfile :
    deriv doubleProfile = fun s => 4 * (2 * s - 1) - 16 * (2 * s - 1) ^ 3 :=
  funext fun s =>
    (((((hasDerivAt_two_mul_sub_one s).fun_pow 2).const_add 1).sub
      (((hasDerivAt_two_mul_sub_one s).fun_pow 4).const_mul 2)).congr_deriv (by ring)).deriv

/-- The second derivative of the quartic with two maxima is `8 - 96 (2 s - 1) ^ 2`. -/
theorem deriv_deriv_doubleProfile :
    deriv (deriv doubleProfile) = fun s => 8 - 96 * (2 * s - 1) ^ 2 := by
  rw [deriv_doubleProfile]
  exact funext fun s =>
    ((((hasDerivAt_two_mul_sub_one s).const_mul 4).sub
      (((hasDerivAt_two_mul_sub_one s).fun_pow 3).const_mul 16)).congr_deriv (by ring)).deriv

/-- The cap over the parabola `4 s (1 - s)`. -/
def parabolaCap : Tangle TangleSkeleton.bottomArc :=
  graphCap parabolaProfile (by unfold parabolaProfile; fun_prop) (by simp [parabolaProfile])
    (by simp [parabolaProfile]) fun s hs => by
      constructor <;> simp only [parabolaProfile] <;> nlinarith [hs.1, hs.2]

/-- The cap over the flat quartic `1 - (2 s - 1) ^ 4`. -/
def flatCap : Tangle TangleSkeleton.bottomArc :=
  graphCap flatProfile (by unfold flatProfile; fun_prop) (by norm_num [flatProfile])
    (by norm_num [flatProfile]) fun s hs => by
      have h1 : (2 * s - 1) ^ 2 < 1 := by nlinarith [hs.1, hs.2]
      have h2 : 0 ≤ (2 * s - 1) ^ 2 := sq_nonneg _
      have e : (2 * s - 1) ^ 4 = ((2 * s - 1) ^ 2) ^ 2 := by ring
      constructor <;> simp only [flatProfile] <;> nlinarith

/-- The cap over the quartic `1 + (2 s - 1) ^ 2 - 2 (2 s - 1) ^ 4`, with two maxima. -/
def doubleCap : Tangle TangleSkeleton.bottomArc :=
  graphCap doubleProfile (by unfold doubleProfile; fun_prop) (by norm_num [doubleProfile])
    (by norm_num [doubleProfile]) fun s hs => by
      have h1 : (2 * s - 1) ^ 2 < 1 := by nlinarith [hs.1, hs.2]
      have h2 : 0 ≤ (2 * s - 1) ^ 2 := sq_nonneg _
      have e : (2 * s - 1) ^ 4 = ((2 * s - 1) ^ 2) ^ 2 := by ring
      constructor <;> simp only [doubleProfile] <;> nlinarith

end Tangle
