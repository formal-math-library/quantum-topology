/-
Explicit tangles made of strands: vertical strands over given points, two strands twisted around
each other, a strand with a hump, a vertical strand beside a round circle, and a strand oriented
upwards.
-/
import Canon.Lemmas.Tangle.OfStrands
import Canon.Lemmas.Tangle.Curves

open Set
open scoped ContDiff

namespace TangleB

/-- The tangle of `n` vertical strands over the points `(p i, 0)` of the plane `y = 0`, each
running from the top of the box of width `w` and height `h` straight down to the bottom. -/
noncomputable def verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) {n : ℕ} (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) : TangleB n 0 :=
  ofStrands w h hw hh (fun i => helixStrand (p i) 0 h 0)
    (fun i => helixStrand_contDiff (p i) 0 h 0)
    (fun i t _ => deriv_helixStrand_ne_zero (p i) 0 0 t hh.ne')
    (fun i i' t _ t' _ hst => by
      refine ⟨hp ?_, helixStrand_eq_param hh.ne' hst⟩
      have hx := congrArg (fun q : ℝ × ℝ × ℝ => q.1) hst
      simpa [helixStrand] using hx)
    (fun i t ht => helixStrand_mem_openBox hh (by simpa using (hpw i).1)
      (by simpa using (hpw i).2) (by simp) ht)
    (fun i => helixStrand_zero_mem (by simpa using (hpw i).1) (by simpa using (hpw i).2))
    (fun i => helixStrand_one_mem (by simpa using (hpw i).1) (by simpa using (hpw i).2) (by simp))

/-- The box of `TangleB.verticalStrands` has the given width. -/
@[simp] theorem verticalStrands_width (w h : ℝ) (hw : 0 < w) (hh : 0 < h) {n : ℕ} (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) :
    (verticalStrands w h hw hh p hp hpw).width = w := rfl

/-- The box of `TangleB.verticalStrands` has the given height. -/
@[simp] theorem verticalStrands_height (w h : ℝ) (hw : 0 < w) (hh : 0 < h) {n : ℕ} (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) :
    (verticalStrands w h hw hh p hp hpw).height = h := rfl

/-- The `i`-th arc of `TangleB.verticalStrands` descends from `(p i, 0, h)` to `(p i, 0, 0)` at
constant speed. -/
theorem verticalStrands_arc (w h : ℝ) (hw : 0 < w) (hh : 0 < h) {n : ℕ} (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (i : Fin n) (t : ℝ) :
    (verticalStrands w h hw hh p hp hpw).arc i t = (p i, 0, h * (1 - t)) := by
  show helixStrand (p i) 0 h 0 t = _
  simp [helixStrand]

/-- The signed radii of the two strands of `TangleB.twoHelix`. -/
noncomputable def twoHelixRadius (i : Fin 2) : ℝ :=
  if i = 0 then -(1 / 4) else 1 / 4

/-- The radii of the two strands of `TangleB.twoHelix` have absolute value `1 / 4`. -/
theorem abs_twoHelixRadius (i : Fin 2) : |twoHelixRadius i| = 1 / 4 := by
  unfold twoHelixRadius
  split_ifs <;> norm_num [abs_of_pos]

/-- The two signed radii of `TangleB.twoHelix` are distinct. -/
theorem twoHelixRadius_injective : Function.Injective twoHelixRadius := by
  intro i j hij
  unfold twoHelixRadius at hij
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hij

/-- Two strands in the box of unit width and height `h` that start at the points
`(1/4, 0, h)` and `(3/4, 0, h)` and descend while turning around the axis `x = 1/2`, `y = 0`
through the total angle `a`, whose sine vanishes. For `a = 0` these are two vertical strands, for
`a = π` a half twist, which exchanges the two end points, and for `a = 2π` a full twist. -/
noncomputable def twoHelix (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) :
    TangleB 2 0 :=
  ofStrands 1 h one_pos hh (fun i : Fin 2 => helixStrand (1 / 2) (twoHelixRadius i) h a)
    (fun i => helixStrand_contDiff _ _ h a)
    (fun i t _ => deriv_helixStrand_ne_zero _ _ a t hh.ne')
    (fun i i' t _ t' _ hst => by
      have htt : t = t' := helixStrand_eq_param hh.ne' hst
      refine ⟨?_, htt⟩
      by_contra hne
      exact helixStrand_ne hh.ne' (fun h' => hne (twoHelixRadius_injective h')) t t' hst)
    (fun i t ht => helixStrand_mem_openBox hh (by rw [abs_twoHelixRadius]; norm_num)
      (by rw [abs_twoHelixRadius]; norm_num) (by rw [abs_twoHelixRadius]; norm_num) ht)
    (fun i => helixStrand_zero_mem (by rw [abs_twoHelixRadius]; norm_num)
      (by rw [abs_twoHelixRadius]; norm_num))
    (fun i => helixStrand_one_mem (by rw [abs_twoHelixRadius]; norm_num)
      (by rw [abs_twoHelixRadius]; norm_num) ha)

/-- The box of `TangleB.twoHelix` has unit width. -/
@[simp] theorem twoHelix_width (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) :
    (twoHelix h hh a ha).width = 1 := rfl

/-- The box of `TangleB.twoHelix` has the given height. -/
@[simp] theorem twoHelix_height (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) :
    (twoHelix h hh a ha).height = h := rfl

/-- The arcs of `TangleB.twoHelix` are the two helix strands of radius `1/4` around the axis
`x = 1/2`, `y = 0`. -/
theorem twoHelix_arc (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) (i : Fin 2) (t : ℝ) :
    (twoHelix h hh a ha).arc i t =
      (1 / 2 + twoHelixRadius i * Real.cos (a * t), twoHelixRadius i * Real.sin (a * t),
        h * (1 - t)) := rfl

/-- The tangle with a single strand, in the box of unit width and height `h`, that runs from
`(1/2, 0, h)` to `(1/2, 0, 0)` along an S-shaped curve in the plane `y = 0`; its height is not
monotone along the strand. -/
noncomputable def humpKnot (h : ℝ) (hh : 0 < h) : TangleB 1 0 :=
  ofStrands 1 h one_pos hh (fun _ : Fin 1 => humpStrand (1 / 2) (1 / 4) h)
    (fun _ => humpStrand_contDiff _ _ h)
    (fun _ t _ => deriv_humpStrand_ne_zero _ t (by norm_num) hh.ne')
    (fun i i' t _ t' _ hst =>
      ⟨Subsingleton.elim i i', humpStrand_injective _ (by norm_num) hh.ne' hst⟩)
    (fun _ t ht => humpStrand_mem_openBox hh (by norm_num [abs_of_pos])
      (by norm_num [abs_of_pos]) ht)
    (fun _ => by
      rw [humpStrand_zero]
      exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩)
    (fun _ => by
      rw [humpStrand_one]
      exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩)

/-- The box of `TangleB.humpKnot` has unit width. -/
@[simp] theorem humpKnot_width (h : ℝ) (hh : 0 < h) : (humpKnot h hh).width = 1 := rfl

/-- The box of `TangleB.humpKnot` has the given height. -/
@[simp] theorem humpKnot_height (h : ℝ) (hh : 0 < h) : (humpKnot h hh).height = h := rfl

/-- The arc of `TangleB.humpKnot`. -/
theorem humpKnot_arc (h : ℝ) (hh : 0 < h) (i : Fin 1) :
    (humpKnot h hh).arc i = humpStrand (1 / 2) (1 / 4) h := rfl

/-- The tangle, in the box of unit width and height `h`, formed by the vertical strand over the
point `(1/4, 0)` and a horizontal round circle of radius `1/8` around the point
`(3/4, 0, h/2)`. -/
noncomputable def strandAndCircle (h : ℝ) (hh : 0 < h) : TangleB 1 1 where
  width := 1
  height := h
  width_pos := one_pos
  height_pos := hh
  arc := fun _ => helixStrand (1 / 4) 0 h 0
  circle := fun _ => ringCurve (3 / 4) (1 / 8) (h / 2)
  arc_contDiff := fun _ => helixStrand_contDiff _ _ _ _
  circle_contDiff := fun _ => ringCurve_contDiff _ _ _
  circle_periodic := fun _ => ringCurve_periodic _ _ _
  arc_deriv_ne_zero := fun _ t _ => deriv_helixStrand_ne_zero _ _ _ t hh.ne'
  circle_deriv_ne_zero := fun _ t => deriv_ringCurve_ne_zero _ _ t (by norm_num)
  arc_injective := fun i i' t _ t' _ hst =>
    ⟨Subsingleton.elim i i', helixStrand_eq_param hh.ne' hst⟩
  circle_injective := fun j j' t ht t' ht' hst =>
    ⟨Subsingleton.elim j j', ringCurve_injOn _ _ (by norm_num) ht ht' hst⟩
  arc_ne_circle := fun _ _ t _ t' hst => by
    have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hst
    simp only [helixStrand, ringCurve] at hx
    have := Real.neg_one_le_cos (2 * Real.pi * t')
    linarith
  arc_mem_openBox := fun _ t ht =>
    helixStrand_mem_openBox hh (by norm_num) (by norm_num) (by norm_num) ht
  circle_mem_openBox := fun _ t => by
    have h1 := Real.neg_one_le_cos (2 * Real.pi * t)
    have h2 := Real.cos_le_one (2 * Real.pi * t)
    have h3 := Real.neg_one_le_sin (2 * Real.pi * t)
    have h4 := Real.sin_le_one (2 * Real.pi * t)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ringCurve] <;> linarith
  arc_zero_mem := fun _ => helixStrand_zero_mem (by norm_num) (by norm_num)
  arc_one_mem := fun _ => helixStrand_one_mem (by norm_num) (by norm_num) (by simp)

/-- The box of `TangleB.strandAndCircle` has unit width. -/
@[simp] theorem strandAndCircle_width (h : ℝ) (hh : 0 < h) : (strandAndCircle h hh).width = 1 :=
  rfl

/-- The box of `TangleB.strandAndCircle` has the given height. -/
@[simp] theorem strandAndCircle_height (h : ℝ) (hh : 0 < h) :
    (strandAndCircle h hh).height = h := rfl

/-- The arc of `TangleB.strandAndCircle` descends from `(1/4, 0, h)` to `(1/4, 0, 0)`. -/
theorem strandAndCircle_arc (h : ℝ) (hh : 0 < h) (i : Fin 1) (t : ℝ) :
    (strandAndCircle h hh).arc i t = (1 / 4, 0, h * (1 - t)) := by
  show helixStrand (1 / 4) 0 h 0 t = _
  simp [helixStrand]

/-- The tangle with a single vertical strand over the point `(1/2, 0)`, in the box of unit width
and height `h`, oriented upwards: it runs from the bottom face to the top face. -/
noncomputable def risingStrand (h : ℝ) (hh : 0 < h) : TangleB 1 0 :=
  ofStrands 1 h one_pos hh (fun _ : Fin 1 => Curve.strand (1 / 2) h false)
    (fun _ => Curve.contDiff_strand _ _ _)
    (fun _ t _ => Curve.deriv_strand_ne_zero _ hh.ne' _ t)
    (fun i i' t _ t' _ hst =>
      ⟨Subsingleton.elim i i', ((Curve.strand_eq_iff hh.ne' false).1 hst).2⟩)
    (fun _ t ht => by
      have hz := Curve.strand_snd_snd_mem_Ioo (1 / 2) hh false ht
      exact ⟨by norm_num [Curve.strand], by norm_num [Curve.strand], by norm_num [Curve.strand],
        by norm_num [Curve.strand], hz.1, hz.2⟩)
    (fun _ => by
      rw [Curve.strand_zero]
      exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩)
    (fun _ => by
      rw [Curve.strand_one]
      exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩)

/-- The box of `TangleB.risingStrand` has unit width. -/
@[simp] theorem risingStrand_width (h : ℝ) (hh : 0 < h) : (risingStrand h hh).width = 1 := rfl

/-- The box of `TangleB.risingStrand` has the given height. -/
@[simp] theorem risingStrand_height (h : ℝ) (hh : 0 < h) : (risingStrand h hh).height = h := rfl

/-- The arc of `TangleB.risingStrand` ascends from `(1/2, 0, 0)` to `(1/2, 0, h)`. -/
theorem risingStrand_arc (h : ℝ) (hh : 0 < h) (i : Fin 1) (t : ℝ) :
    (risingStrand h hh).arc i t = (1 / 2, 0, h * t) := rfl

end TangleB
