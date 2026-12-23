/-
Explicit framed tangles: the blackboard framing of a tangle whose velocity is nowhere parallel to
the `y`-axis, straight strands and the strand with a hump in the blackboard framing, a vertical
strand whose framing turns a whole number of times, a vertical strand beside a horizontal
round circle framed by the vertical direction, a round circle in the plane `y = 0` whose
framing turns a whole number of times about it, and the framed tangle without arcs of a framed
link of `Canon.Knot.Framed` that lies in the open box, with the framed link of the closed
components of a framed tangle as its inverse.
-/
import Canon.Tangle.Framed
import Canon.Lemmas.Tangle.Examples
import Canon.Lemmas.Tangle.FrameCurves
import Canon.Lemmas.Tangle.StrandFamilies
import Canon.Lemmas.Tangle.ClosedLink
import Canon.Lemmas.Knot.Framed

open Set
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ}

/-- Two framed tangles with the same underlying tangle and the same framing fields are equal. -/
theorem ext_of {T T' : FramedTangleB a c} (h : T.toTangleB = T'.toTangleB)
    (harc : ∀ i t, T.arcFrame i t = T'.arcFrame i t)
    (hcirc : ∀ j t, T.circleFrame j t = T'.circleFrame j t) : T = T' := by
  obtain ⟨T₀, af, cf, _, _, _, _, _, _, _⟩ := T
  obtain ⟨T₀', af', cf', _, _, _, _, _, _, _⟩ := T'
  simp only at h harc hcirc
  subst h
  have h1 : af = af' := funext fun i => funext fun t => harc i t
  have h2 : cf = cf' := funext fun j => funext fun t => hcirc j t
  subst h1 h2
  rfl

/-- The blackboard framing of a tangle whose velocity is nowhere parallel to the `y`-axis: the
constant field `(0, -1, 0)` along every component. -/
def blackboard (T : TangleB a c)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0)
    (hcircle : ∀ j t, (deriv (T.circle j) t).1 ≠ 0 ∨ (deriv (T.circle j) t).2.2 ≠ 0) :
    FramedTangleB a c :=
  { T with
    arcFrame := fun _ _ => (0, -1, 0)
    circleFrame := fun _ _ => (0, -1, 0)
    arcFrame_not_tangent := fun i t ht r => TangleB.depth_ne_smul (harc i t ht) r
    arcFrame_zero := fun _ => rfl
    arcFrame_one := fun _ => rfl
    arcFrame_contDiff := fun _ => contDiff_const
    circleFrame_not_tangent := fun j t r => TangleB.depth_ne_smul (hcircle j t) r
    circleFrame_periodic := fun _ _ => rfl
    circleFrame_contDiff := fun _ => contDiff_const }

/-- The underlying tangle of the blackboard framing. -/
@[simp] theorem blackboard_toTangle (T : TangleB a c)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0)
    (hcircle : ∀ j t, (deriv (T.circle j) t).1 ≠ 0 ∨ (deriv (T.circle j) t).2.2 ≠ 0) :
    (blackboard T harc hcircle).toTangleB = T := rfl

/-- The blackboard framing along the arcs. -/
@[simp] theorem blackboard_arcFrame (T : TangleB a c)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0)
    (hcircle : ∀ j t, (deriv (T.circle j) t).1 ≠ 0 ∨ (deriv (T.circle j) t).2.2 ≠ 0)
    (i : Fin a) (t : ℝ) : (blackboard T harc hcircle).arcFrame i t = (0, -1, 0) := rfl

/-- The blackboard framing along the closed components. -/
@[simp] theorem blackboard_circleFrame (T : TangleB a c)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0)
    (hcircle : ∀ j t, (deriv (T.circle j) t).1 ≠ 0 ∨ (deriv (T.circle j) t).2.2 ≠ 0)
    (j : Fin c) (t : ℝ) : (blackboard T harc hcircle).circleFrame j t = (0, -1, 0) := rfl

/-- The straight strand of `TangleB.slantedStrand`, descending from `(x₀, 0, h)` on the top line to
`(x₁, 0, 0)` on the bottom line of the box of width `w` and height `h`, in the blackboard
framing. -/
def slantedStrand (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ) (h₀ : x₀ ∈ Ioo (0 : ℝ) w)
    (h₁ : x₁ ∈ Ioo (0 : ℝ) w) : FramedTangleB 1 0 :=
  blackboard (TangleB.slantedStrand w h hw hh x₀ x₁ h₀ h₁)
    (fun _ t _ => Or.inr (by
      show (deriv (TangleB.slantCurve x₀ x₁ h) t).2.2 ≠ 0
      rw [TangleB.deriv_slantCurve]
      exact neg_ne_zero.2 hh.ne'))
    (fun j => j.elim0)

/-- The underlying tangle of the blackboard-framed straight strand. -/
@[simp] theorem slantedStrand_toTangle (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ)
    (h₀ : x₀ ∈ Ioo (0 : ℝ) w) (h₁ : x₁ ∈ Ioo (0 : ℝ) w) :
    (slantedStrand w h hw hh x₀ x₁ h₀ h₁).toTangleB = TangleB.slantedStrand w h hw hh x₀ x₁ h₀ h₁ :=
  rfl

/-- The box of the blackboard-framed straight strand has the given width. -/
@[simp] theorem slantedStrand_width (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ)
    (h₀ : x₀ ∈ Ioo (0 : ℝ) w) (h₁ : x₁ ∈ Ioo (0 : ℝ) w) :
    (slantedStrand w h hw hh x₀ x₁ h₀ h₁).width = w := rfl

/-- The box of the blackboard-framed straight strand has the given height. -/
@[simp] theorem slantedStrand_height (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ)
    (h₀ : x₀ ∈ Ioo (0 : ℝ) w) (h₁ : x₁ ∈ Ioo (0 : ℝ) w) :
    (slantedStrand w h hw hh x₀ x₁ h₀ h₁).height = h := rfl

/-- The arc of the blackboard-framed straight strand. -/
theorem slantedStrand_arc (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ)
    (h₀ : x₀ ∈ Ioo (0 : ℝ) w) (h₁ : x₁ ∈ Ioo (0 : ℝ) w) (i : Fin 1) (t : ℝ) :
    (slantedStrand w h hw hh x₀ x₁ h₀ h₁).arc i t = (x₀ + (x₁ - x₀) * t, 0, h * (1 - t)) := rfl

/-- The framing of the blackboard-framed straight strand. -/
@[simp] theorem slantedStrand_arcFrame (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ)
    (h₀ : x₀ ∈ Ioo (0 : ℝ) w) (h₁ : x₁ ∈ Ioo (0 : ℝ) w) (i : Fin 1) (t : ℝ) :
    (slantedStrand w h hw hh x₀ x₁ h₀ h₁).arcFrame i t = (0, -1, 0) := rfl

/-- The strand with a hump of `TangleB.humpedStrand`, which lies in the plane `y = 0`, in the
blackboard framing. -/
noncomputable def humpedStrand (h : ℝ) (hh : 0 < h) (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
    FramedTangleB 1 0 :=
  blackboard (TangleB.humpedStrand h hh l hl)
    (fun _ t _ => by
      show (deriv (TangleB.humpCurve h l) t).1 ≠ 0 ∨ (deriv (TangleB.humpCurve h l) t).2.2 ≠ 0
      refine TangleB.fst_ne_zero_or_of_planar (TangleB.deriv_humpCurve_ne_zero l t hh.ne') ?_
      rw [(TangleB.humpCurve_hasDerivAt h l t).deriv])
    (fun j => j.elim0)

/-- The underlying tangle of the blackboard-framed strand with a hump. -/
@[simp] theorem humpedStrand_toTangle (h : ℝ) (hh : 0 < h) (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
    (humpedStrand h hh l hl).toTangleB = TangleB.humpedStrand h hh l hl := rfl

/-- The arc of the blackboard-framed strand with a hump. -/
theorem humpedStrand_arc (h : ℝ) (hh : 0 < h) (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) (i : Fin 1)
    (t : ℝ) : (humpedStrand h hh l hl).arc i t =
      (1 / 2 + l / 4 * Real.sin (2 * Real.pi * t), 0,
        h * (1 - t) - l * (h / 2) * Real.sin (2 * Real.pi * t)) := rfl

/-- The framing of the blackboard-framed strand with a hump. -/
@[simp] theorem humpedStrand_arcFrame (h : ℝ) (hh : 0 < h) (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1)
    (i : Fin 1) (t : ℝ) : (humpedStrand h hh l hl).arcFrame i t = (0, -1, 0) := rfl

/-- The vertical strand over the point `(1/2, 0)`, in the box of unit width and height `h`,
directed upwards, with the framing that starts at `(0, -1, 0)` and makes `k` full turns around
the strand, towards the direction of positive `x` first when `k > 0`. For `k = 0` this is the
blackboard framing. -/
noncomputable def twistedStrand (h : ℝ) (hh : 0 < h) (k : ℤ) : FramedTangleB 1 0 :=
  { TangleB.risingStrand h hh with
    arcFrame := fun _ => TangleB.twistFrame (2 * Real.pi * k)
    circleFrame := fun j => j.elim0
    arcFrame_not_tangent := fun i t _ r => by
      rw [TangleB.deriv_risingStrand_arc]
      exact TangleB.twistFrame_ne_smul _ t r h
    arcFrame_zero := fun _ => TangleB.twistFrame_zero _
    arcFrame_one := fun _ => TangleB.twistFrame_one k
    arcFrame_contDiff := fun _ => TangleB.twistFrame_contDiff _
    circleFrame_not_tangent := fun j => j.elim0
    circleFrame_periodic := fun j => j.elim0
    circleFrame_contDiff := fun j => j.elim0 }

/-- The underlying tangle of the twisted strand. -/
@[simp] theorem twistedStrand_toTangle (h : ℝ) (hh : 0 < h) (k : ℤ) :
    (twistedStrand h hh k).toTangleB = TangleB.risingStrand h hh := rfl

/-- The framing of the twisted strand. -/
theorem twistedStrand_arcFrame (h : ℝ) (hh : 0 < h) (k : ℤ) (i : Fin 1) (t : ℝ) :
    (twistedStrand h hh k).arcFrame i t =
      (Real.sin (2 * Real.pi * k * t), -Real.cos (2 * Real.pi * k * t), 0) := rfl

/-- The vertical strand beside a horizontal round circle of `TangleB.strandAndCircle`, with the
strand framed by `(0, -1, 0)` and the circle by the vertical direction `(0, 0, 1)`. -/
noncomputable def strandAndRing (h : ℝ) (hh : 0 < h) : FramedTangleB 1 1 :=
  { TangleB.strandAndCircle h hh with
    arcFrame := fun _ _ => (0, -1, 0)
    circleFrame := fun _ _ => (0, 0, 1)
    arcFrame_not_tangent := fun i t _ r => by
      rw [TangleB.deriv_strandAndCircle_arc]
      exact TangleB.ne_smul_vertical (Or.inr (by norm_num)) r _
    arcFrame_zero := fun _ => rfl
    arcFrame_one := fun _ => rfl
    arcFrame_contDiff := fun _ => contDiff_const
    circleFrame_not_tangent := fun j t r => by
      rw [TangleB.deriv_strandAndCircle_circle]
      exact TangleB.ne_smul_horizontal (by norm_num) r _ _
    circleFrame_periodic := fun _ _ => rfl
    circleFrame_contDiff := fun _ => contDiff_const }

/-- The underlying tangle of the framed strand and ring. -/
@[simp] theorem strandAndRing_toTangle (h : ℝ) (hh : 0 < h) :
    (strandAndRing h hh).toTangleB = TangleB.strandAndCircle h hh := rfl

/-- The framing of the ring is vertical. -/
@[simp] theorem strandAndRing_circleFrame (h : ℝ) (hh : 0 < h) (j : Fin 1) (t : ℝ) :
    (strandAndRing h hh).circleFrame j t = (0, 0, 1) := rfl

/-- The framing of the strand beside the ring is `(0, -1, 0)`. -/
@[simp] theorem strandAndRing_arcFrame (h : ℝ) (hh : 0 < h) (i : Fin 1) (t : ℝ) :
    (strandAndRing h hh).arcFrame i t = (0, -1, 0) := rfl

/-- The round circle of radius `1/2` about the point `(1, 0, 1)` in the plane `y = 0`, in the box
of width and height `2`, with a framing that makes `k` full turns about the circle: at the point
of angle `θ = 2πt` the framing vector is
`cos (kθ) • (0, -1, 0) + sin (kθ) • (cos θ, 0, sin θ)`, a combination of the blackboard vector
and the outward unit normal of the circle in its plane. For `k = 0` it is the blackboard
framing. -/
noncomputable def twistedRing (k : ℤ) : FramedTangleB 0 1 :=
  { TangleB.roundCircle 2 2 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) with
    arcFrame := fun i => i.elim0
    circleFrame := fun _ t =>
      (Real.sin (2 * Real.pi * k * t) * Real.cos (2 * Real.pi * t),
        -Real.cos (2 * Real.pi * k * t),
        Real.sin (2 * Real.pi * k * t) * Real.sin (2 * Real.pi * t))
    arcFrame_not_tangent := fun i => i.elim0
    arcFrame_zero := fun i => i.elim0
    arcFrame_one := fun i => i.elim0
    arcFrame_contDiff := fun i => i.elim0
    circleFrame_not_tangent := fun j t r e => by
      change _ = r • deriv (TangleB.Curve.circle 1 1 (1 / 2)) t at e
      rw [TangleB.Curve.deriv_circle] at e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
      have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, neg_eq_zero] at e1 e2 e3
      have hk := Real.sin_sq_add_cos_sq (2 * Real.pi * k * t)
      have ht := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [e2] at hk
      have hs : Real.sin (2 * Real.pi * k * t) = 0 := by
        have : Real.sin (2 * Real.pi * k * t) *
            (Real.sin (2 * Real.pi * t) ^ 2 + Real.cos (2 * Real.pi * t) ^ 2) = 0 := by
          linear_combination Real.cos (2 * Real.pi * t) * e1 + Real.sin (2 * Real.pi * t) * e3
        rwa [ht, mul_one] at this
      rw [hs] at hk
      norm_num at hk
    circleFrame_periodic := fun j t => by
      have h1 : 2 * Real.pi * k * (t + 1) = 2 * Real.pi * k * t + k * (2 * Real.pi) := by ring
      have h2 : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
      simp only [h1, h2, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
        Real.sin_add_two_pi, Real.cos_add_two_pi]
    circleFrame_contDiff := fun j => by
      fun_prop }

/-- The underlying tangle of a twisted ring is the round circle of radius `1/2` about
`(1, 0, 1)`. -/
@[simp] theorem twistedRing_circle (k : ℤ) (j : Fin 1) (t : ℝ) :
    (twistedRing k).circle j t =
      (1 + 1 / 2 * Real.cos (2 * Real.pi * t), 0, 1 + 1 / 2 * Real.sin (2 * Real.pi * t)) := rfl

/-- The framing of a twisted ring. -/
@[simp] theorem twistedRing_circleFrame (k : ℤ) (j : Fin 1) (t : ℝ) :
    (twistedRing k).circleFrame j t =
      (Real.sin (2 * Real.pi * k * t) * Real.cos (2 * Real.pi * t),
        -Real.cos (2 * Real.pi * k * t),
        Real.sin (2 * Real.pi * k * t) * Real.sin (2 * Real.pi * t)) := rfl

/-- The ring without twist carries the blackboard framing. -/
theorem twistedRing_zero_isBlackboard : (twistedRing 0).IsBlackboard :=
  ⟨fun i => i.elim0, fun j t => by simp⟩

/-! ### Framed tangles without arcs and framed links -/

/-- The velocity of the link of closed components of a framed tangle, in terms of the velocity
of its closed curves. -/
theorem deriv_circleLink (T : FramedTangleB a c) (j : Fin c) (t : ℝ) :
    deriv (T.toTangleB.circleLink j) t =
      (1 / (2 * Real.pi)) • deriv (T.circle j) (t / (2 * Real.pi)) := by
  have hd : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
  have hc : HasDerivAt (T.circle j) (deriv (T.circle j) (t / (2 * Real.pi)))
      (t / (2 * Real.pi)) :=
    ((T.circle_contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
  exact (hc.scomp t hd).deriv

/-- The framed link formed by the closed components of a framed tangle: its `j`-th component is
the `j`-th closed curve of the tangle, run with period `2π` instead of period `1`, with the
framing vectors of the tangle. -/
noncomputable def circleFramedLink (T : FramedTangleB a c) : Knot.FramedLink (ℝ × ℝ × ℝ) c :=
  Knot.FramedLink.withFraming T.toTangleB.circleLink
    (fun j t => T.circleFrame j (t / (2 * Real.pi)))
    (fun j => (T.circleFrame_contDiff j).comp (contDiff_id.div_const _))
    (fun j t => by
      have h : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by
        field_simp
      show T.circleFrame j ((t + 2 * Real.pi) / (2 * Real.pi)) = T.circleFrame j (t / (2 * Real.pi))
      rw [h, T.circleFrame_periodic j])
    (fun j t r => by
      rw [deriv_circleLink, smul_smul]
      exact T.circleFrame_not_tangent j _ _)

/-- The curves of the framed link of closed components. -/
theorem circleFramedLink_toFun (T : FramedTangleB a c) (j : Fin c) (t : ℝ) :
    T.circleFramedLink.toFun j t = T.circle j (t / (2 * Real.pi)) := rfl

/-- The field of the framed link of closed components. -/
theorem circleFramedLink_framing (T : FramedTangleB a c) (j : Fin c) (t : ℝ) :
    T.circleFramedLink.framing j t = T.circleFrame j (t / (2 * Real.pi)) := rfl

/-- A framed link that lies in the open box of width `w` and height `h`, as a framed tangle
without arcs in that box: its `j`-th closed curve is the `j`-th component of the link, run with
period `1`, with the vectors of the field of the link. -/
noncomputable def ofFramedLink (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (L : Knot.FramedLink (ℝ × ℝ × ℝ) c) (hL : ∀ j t, L.toFun j t ∈ TangleB.openBox w h) :
    FramedTangleB 0 c :=
  { TangleB.ofLink w h hw hh L.toLink hL with
    arcFrame := fun i _ => i.elim0
    circleFrame := fun j t => L.framing j (2 * Real.pi * t)
    arcFrame_not_tangent := fun i => i.elim0
    arcFrame_zero := fun i => i.elim0
    arcFrame_one := fun i => i.elim0
    arcFrame_contDiff := fun i => i.elim0
    circleFrame_not_tangent := fun j t r => by
      have hd : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hc : HasDerivAt (L.toFun j) (deriv (L.toFun j) (2 * Real.pi * t)) (2 * Real.pi * t) :=
        ((L.toLink.contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
      have h := (hc.scomp t hd).deriv
      show L.framing j (2 * Real.pi * t) ≠ r • deriv (fun s => L.toFun j (2 * Real.pi * s)) t
      rw [show (fun s => L.toFun j (2 * Real.pi * s)) =
        L.toFun j ∘ fun s : ℝ => 2 * Real.pi * s from rfl, h, smul_smul]
      exact L.not_tangent j _ _
    circleFrame_periodic := fun j t => by
      show L.framing j (2 * Real.pi * (t + 1)) = L.framing j (2 * Real.pi * t)
      rw [mul_add, mul_one, L.periodic_framing j]
    circleFrame_contDiff := fun j => (L.contDiff_framing j).comp (contDiff_const.mul contDiff_id) }

/-- A framed tangle without arcs is the framed tangle of the framed link of its closed
components. -/
theorem ofFramedLink_circleFramedLink (T : FramedTangleB 0 c) :
    ofFramedLink T.width T.height T.width_pos T.height_pos T.circleFramedLink
      (fun j _ => T.circle_mem_openBox j _) = T := by
  refine ext_of (TangleB.ofLink_circleLink T.toTangleB) (fun i => i.elim0) fun j t => ?_
  show T.circleFrame j (2 * Real.pi * t / (2 * Real.pi)) = T.circleFrame j t
  congr 1
  field_simp

end FramedTangleB
