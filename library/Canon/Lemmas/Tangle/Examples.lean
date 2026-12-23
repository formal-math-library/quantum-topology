import Canon.Tangle.Basic
import Canon.Lemmas.Tangle.Curves

/-!
# Explicit tangles

Families of explicit parametrised tangles in the plane `y = 0`, built from the curves of
`Canon.Lemmas.Tangle.Curves`: a vertical strand, a half circle standing on the bottom line, a
half circle hanging from the top line, a round circle, and any number of vertical strands with
prescribed positions.  The strands and the half circles come in both directions.
-/

open Set
open scoped ContDiff

namespace TangleB

/-- The horizontal half-axis of a half circle of radius `r`, signed by its direction. -/
def signedRadius (rightward : Bool) (r : ℝ) : ℝ :=
  if rightward then r else -r

/-- The signed radius has the absolute value of the radius. -/
theorem abs_signedRadius (rightward : Bool) (r : ℝ) : |signedRadius rightward r| = |r| := by
  cases rightward <;> simp [signedRadius]

/-- The signed radius of a positive radius is not zero. -/
theorem signedRadius_ne_zero (rightward : Bool) {r : ℝ} (hr : 0 < r) :
    signedRadius rightward r ≠ 0 := by
  cases rightward <;> simp [signedRadius, hr.ne']

/-- The first coordinate of an interior point of an arch lies strictly within `|r|` of that of
its centre. -/
theorem Curve.arch_fst_mem_Ioo_abs (cx cz : ℝ) {r : ℝ} (hr : r ≠ 0) (s : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (Curve.arch cx cz r s t).1 ∈ Ioo (cx - |r|) (cx + |r|) := by
  obtain ⟨h1, h2⟩ := Curve.cos_pi_mul_mem_Ioo ht
  have h3 : |r * Real.cos (Real.pi * t)| < |r| := by
    rw [abs_mul]
    exact mul_lt_of_lt_one_right (abs_pos.2 hr) (abs_lt.2 ⟨h1, h2⟩)
  have h4 := abs_lt.1 h3
  constructor <;> simp only [Curve.arch_fst] <;> linarith [h4.1, h4.2]

/-- The tangle with a single vertical strand over the point `a` of the bottom line, in the box
of width `w` and height `h`; the strand is run from the top to the bottom when `down` is true,
and from the bottom to the top otherwise. -/
noncomputable def segment (w h a : ℝ) (down : Bool) (hh : 0 < h) (ha : 0 < a) (haw : a < w) :
    TangleB 1 0 where
  width := w
  height := h
  width_pos := ha.trans haw
  height_pos := hh
  arc := fun _ => Curve.strand a h down
  circle := fun j => j.elim0
  arc_contDiff := fun _ => Curve.contDiff_strand a h down
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => Curve.deriv_strand_ne_zero a hh.ne' down t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' _ _ _ _ e =>
    ⟨Subsingleton.elim i i', ((Curve.strand_eq_iff hh.ne' down).1 e).2⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := fun _ t ht => by
    obtain ⟨h1, h2⟩ := Curve.strand_snd_snd_mem_Ioo a hh down ht
    exact ⟨ha, haw, by simp, by simp, h1, h2⟩
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := fun _ => by
    rw [Curve.strand_zero]
    refine ⟨ha, haw, rfl, ?_⟩
    cases down <;> simp
  arc_one_mem := fun _ => by
    rw [Curve.strand_one]
    refine ⟨ha, haw, rfl, ?_⟩
    cases down <;> simp

/-- The tangle with a single arc, the upper half circle of radius `r` about the point
`(x, 0, 0)` of the bottom line, in the box of width `w` and height `h`; it is run from left to
right when `rightward` is true, and from right to left otherwise. -/
noncomputable def halfCircleCap (w h x r : ℝ) (rightward : Bool) (hr : 0 < r) (hx : r < x)
    (hxw : x + r < w) (hrh : r < h) : TangleB 1 0 where
  width := w
  height := h
  width_pos := by linarith
  height_pos := by linarith
  arc := fun _ => Curve.arch x 0 (signedRadius rightward r) r
  circle := fun j => j.elim0
  arc_contDiff := fun _ => Curve.contDiff_arch _ _ _ _
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ =>
    Curve.deriv_arch_ne_zero x 0 (signedRadius_ne_zero rightward hr) hr.ne' t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' _ ht _ ht' e =>
    ⟨Subsingleton.elim i i', Curve.arch_injOn x 0 (signedRadius_ne_zero rightward hr) r ht ht' e⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := fun _ t ht => by
    obtain ⟨h1, h2⟩ := Curve.arch_fst_mem_Ioo_abs x 0 (signedRadius_ne_zero rightward hr) r ht
    obtain ⟨h3, h4⟩ := Curve.arch_snd_snd_mem_Ioc x 0 (signedRadius rightward r) hr ht
    rw [abs_signedRadius, abs_of_pos hr] at h1 h2
    exact ⟨by linarith, by linarith, by simp, by simp, h3, by linarith⟩
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := fun _ => by
    rw [Curve.arch_zero]
    have := abs_signedRadius rightward r
    rw [abs_of_pos hr] at this
    have h1 := abs_le.1 this.le
    exact ⟨by linarith [h1.2], by linarith [h1.1], rfl, Or.inl rfl⟩
  arc_one_mem := fun _ => by
    rw [Curve.arch_one]
    have := abs_signedRadius rightward r
    rw [abs_of_pos hr] at this
    have h1 := abs_le.1 this.le
    exact ⟨by linarith [h1.1], by linarith [h1.2], rfl, Or.inl rfl⟩

/-- The tangle with a single arc, the lower half circle of radius `r` about the point
`(x, 0, h)` of the top line, in the box of width `w` and height `h`; it is run from left to
right when `rightward` is true, and from right to left otherwise. -/
noncomputable def halfCircleCup (w h x r : ℝ) (rightward : Bool) (hr : 0 < r) (hx : r < x)
    (hxw : x + r < w) (hrh : r < h) : TangleB 1 0 where
  width := w
  height := h
  width_pos := by linarith
  height_pos := by linarith
  arc := fun _ => Curve.arch x h (signedRadius rightward r) (-r)
  circle := fun j => j.elim0
  arc_contDiff := fun _ => Curve.contDiff_arch _ _ _ _
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ =>
    Curve.deriv_arch_ne_zero x h (signedRadius_ne_zero rightward hr) (neg_ne_zero.2 hr.ne') t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' _ ht _ ht' e =>
    ⟨Subsingleton.elim i i',
      Curve.arch_injOn x h (signedRadius_ne_zero rightward hr) (-r) ht ht' e⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := fun _ t ht => by
    obtain ⟨h1, h2⟩ := Curve.arch_fst_mem_Ioo_abs x h (signedRadius_ne_zero rightward hr) (-r) ht
    obtain ⟨h3, h4⟩ := Curve.arch_snd_snd_mem_Ico x h (signedRadius rightward r)
      (neg_lt_zero.2 hr) ht
    rw [abs_signedRadius, abs_of_pos hr] at h1 h2
    exact ⟨by linarith, by linarith, by simp, by simp, by linarith, h4⟩
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := fun _ => by
    rw [Curve.arch_zero]
    have := abs_signedRadius rightward r
    rw [abs_of_pos hr] at this
    have h1 := abs_le.1 this.le
    exact ⟨by linarith [h1.2], by linarith [h1.1], rfl, Or.inr rfl⟩
  arc_one_mem := fun _ => by
    rw [Curve.arch_one]
    have := abs_signedRadius rightward r
    rw [abs_of_pos hr] at this
    have h1 := abs_le.1 this.le
    exact ⟨by linarith [h1.1], by linarith [h1.2], rfl, Or.inr rfl⟩

/-- The tangle with no arc and a single closed curve, the round circle of radius `r` about the
point `(x, 0, z)`, in the box of width `w` and height `h`; seen from the side of negative `y`,
with `x` to the right and `z` upwards, it is run anticlockwise. -/
noncomputable def roundCircle (w h x z r : ℝ) (hr : 0 < r) (hx : r < x) (hxw : x + r < w)
    (hz : r < z) (hzh : z + r < h) : TangleB 0 1 where
  width := w
  height := h
  width_pos := by linarith
  height_pos := by linarith
  arc := fun i => i.elim0
  circle := fun _ => Curve.circle x z r
  arc_contDiff := fun i => i.elim0
  circle_contDiff := fun _ => Curve.contDiff_circle x z r
  circle_periodic := fun _ => Curve.circle_periodic x z r
  arc_deriv_ne_zero := fun i => i.elim0
  circle_deriv_ne_zero := fun _ t => Curve.deriv_circle_ne_zero x z hr.ne' t
  arc_injective := fun i => i.elim0
  circle_injective := fun j j' _ ht _ ht' e =>
    ⟨Subsingleton.elim j j', Curve.circle_injOn x z hr.ne' ht ht' e⟩
  arc_ne_circle := fun i => i.elim0
  arc_mem_openBox := fun i => i.elim0
  circle_mem_openBox := fun _ t => by
    obtain ⟨h1, h2⟩ := Curve.circle_fst_mem_Icc x z r t
    obtain ⟨h3, h4⟩ := Curve.circle_snd_snd_mem_Icc x z r t
    rw [abs_of_pos hr] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by simp, by simp, by linarith, by linarith⟩
  arc_zero_mem := fun i => i.elim0
  arc_one_mem := fun i => i.elim0

/-- The tangle of `n` vertical strands over the points `(p i, 0)` of the plane `y = 0`, in the
box of width `w` and height `h`. The `i`-th strand is directed downwards when `d i = true` and
upwards otherwise; the positions `p i` need not increase with `i`. -/
noncomputable def signedStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) {n : ℕ} (p : Fin n → ℝ)
    (d : Fin n → Bool) (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) :
    TangleB n 0 where
  width := w
  height := h
  width_pos := hw
  height_pos := hh
  arc := fun i => Curve.strand (p i) h (d i)
  circle := fun j => j.elim0
  arc_contDiff := fun i => Curve.contDiff_strand (p i) h (d i)
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun i t _ => Curve.deriv_strand_ne_zero (p i) hh.ne' (d i) t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun _ _ _ _ _ _ e => Curve.strand_family_injective hp hh.ne' d e
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := fun i t ht => by
    obtain ⟨h0, h1⟩ := Curve.strand_snd_snd_mem_Ioo (p i) hh (d i) ht
    exact ⟨(hpw i).1, (hpw i).2, by simp [Curve.strand], by simp [Curve.strand], h0, h1⟩
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := fun i => by
    rw [Curve.strand_zero]
    exact ⟨(hpw i).1, (hpw i).2, rfl, by cases d i <;> simp⟩
  arc_one_mem := fun i => by
    rw [Curve.strand_one]
    exact ⟨(hpw i).1, (hpw i).2, rfl, by cases d i <;> simp⟩

end TangleB
