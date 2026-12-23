/-
Examples of tangles with one interval, between the planes `z = 0` and `z = 1`, and facts on the
end points and the images of such tangles.
-/
import Canon.Tangle.Isotopy
import Canon.Lemmas.Tangle.OfStrands
import Canon.Lemmas.Tangle.Curves
import Canon.Lemmas.Tangle.HelixCurves
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.Rescale

/-!
# Tangles with one interval between two planes

* `TangleB.risingStrandIn w`: the vertical strand over the midpoint of a box of width `w` and
  height `1`, run upwards.
* `TangleB.risingSlantedStrand a`: the straight strand in the box of unit width and height from
  `(1/2, 0, 0)` to `(1/2 + a, 0, 1)`; the vertical strand is isotopic to it with free ends
  (`TangleB.freeEndIsotopic_risingStrandIn_risingSlantedStrand`).
* `TangleB.strandAndRingAt z`: the vertical strand over the midpoint of the box of unit width and
  height, run upwards, with a horizontal round circle at the height `z` beside it; these tangles
  are fixed-end isotopic to each other (`TangleB.fixedEndIsotopic_strandAndRingAt`).
* `TangleB.eq_arc_zero_of_mem_carrier`, `TangleB.eq_arc_one_of_mem_carrier`: a tangle with one
  interval running from the bottom plane to the top plane meets each of the two planes in one
  point.
* `TangleB.FixedEndIsotopic.arc_zero_eq`, `TangleB.FixedEndIsotopic.arc_one_eq`: a fixed-end
  isotopy of tangles with one interval keeps its two end points.
* `TangleB.exists_isReparam_reverse_of_carrier_eq_of_arc_zero_eq`: two tangles with one interval
  in one box, with the same image and the same initial point of the interval, differ by a change
  of parametrisation and reversals of circles.
-/

open Set
open scoped ContDiff

namespace TangleB

/-! ### Examples -/

/-- The tangle with a single vertical strand over the midpoint `(w / 2, 0)` of the box of width
`w` and height `1`, run upwards from the bottom face to the top face. -/
noncomputable def risingStrandIn (w : ℝ) (hw : 0 < w) : TangleB 1 0 :=
  ofStrands w 1 hw one_pos (fun _ : Fin 1 => Curve.strand (w / 2) 1 false)
    (fun _ => Curve.contDiff_strand _ _ _)
    (fun _ t _ => Curve.deriv_strand_ne_zero _ one_ne_zero _ t)
    (fun i i' t _ t' _ hst =>
      ⟨Subsingleton.elim i i', ((Curve.strand_eq_iff one_ne_zero false).1 hst).2⟩)
    (fun _ t ht => by
      have hz := Curve.strand_snd_snd_mem_Ioo (w / 2) one_pos false ht
      refine ⟨?_, ?_, ?_, ?_, hz.1, hz.2⟩
      · show 0 < w / 2
        linarith
      · show w / 2 < w
        linarith
      · show (-1 : ℝ) < 0
        norm_num
      · show (0 : ℝ) < 1
        norm_num)
    (fun _ => by
      refine ⟨?_, ?_, rfl, Or.inl ?_⟩
      · show 0 < w / 2
        linarith
      · show w / 2 < w
        linarith
      · show (1 : ℝ) * 0 = 0
        ring)
    (fun _ => by
      refine ⟨?_, ?_, rfl, Or.inr ?_⟩
      · show 0 < w / 2
        linarith
      · show w / 2 < w
        linarith
      · show (1 : ℝ) * 1 = 1
        ring)

/-- The box of `TangleB.risingStrandIn` has the given width. -/
@[simp] theorem risingStrandIn_width (w : ℝ) (hw : 0 < w) : (risingStrandIn w hw).width = w := rfl

/-- The box of `TangleB.risingStrandIn` has height `1`. -/
@[simp] theorem risingStrandIn_height (w : ℝ) (hw : 0 < w) : (risingStrandIn w hw).height = 1 :=
  rfl

/-- The arc of `TangleB.risingStrandIn` ascends from `(w / 2, 0, 0)` to `(w / 2, 0, 1)`. -/
theorem risingStrandIn_arc (w : ℝ) (hw : 0 < w) (i : Fin 1) (t : ℝ) :
    (risingStrandIn w hw).arc i t = (w / 2, 0, t) := by
  show (w / 2, (0 : ℝ), (1 : ℝ) * t) = _
  rw [one_mul]

/-- The straight strand `t ↦ (1/2 + a t, 0, t)`, from `(1/2, 0, 0)` to `(1/2 + a, 0, 1)`. -/
noncomputable def risingSlantCurve (a : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  fun t => (1 / 2 + a * t, 0, t)

/-- The rising slanted strand is smooth. -/
theorem risingSlantCurve_contDiff (a : ℝ) : ContDiff ℝ ∞ (risingSlantCurve a) := by
  unfold risingSlantCurve
  fun_prop

/-- The velocity of the rising slanted strand. -/
theorem risingSlantCurve_hasDerivAt (a t : ℝ) : HasDerivAt (risingSlantCurve a) (a, 0, 1) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / 2 + a * t) a t :=
    (((hasDerivAt_id' t).const_mul a).const_add (1 / 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  exact h1.prodMk (h2.prodMk (hasDerivAt_id' t))

/-- The tangle, in the box of unit width and height `1`, made of the straight strand from
`(1/2, 0, 0)` to `(1/2 + a, 0, 1)`, where `0 ≤ a ≤ 1/4`: for `a ≠ 0` its upper end point is not
above its lower end point. -/
noncomputable def risingSlantedStrand (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 4)) : TangleB 1 0 :=
  ofStrands 1 1 one_pos one_pos (fun _ : Fin 1 => risingSlantCurve a)
    (fun _ => risingSlantCurve_contDiff a)
    (fun _ t _ h0 => by
      rw [(risingSlantCurve_hasDerivAt a t).deriv] at h0
      have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
      simp at hz)
    (fun i i' t _ t' _ hst =>
      ⟨Subsingleton.elim i i', congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst⟩)
    (fun _ t ht => by
      have h1 := mul_nonneg ha.1 ht.1.le
      have h2 : a * t ≤ 1 / 4 * 1 := mul_le_mul ha.2 ht.2.le ht.1.le (by norm_num)
      refine ⟨?_, ?_, ?_, ?_, ht.1, ht.2⟩
      · show 0 < 1 / 2 + a * t
        linarith
      · show 1 / 2 + a * t < 1
        linarith
      · show (-1 : ℝ) < 0
        norm_num
      · show (0 : ℝ) < 1
        norm_num)
    (fun _ => by
      refine ⟨?_, ?_, rfl, Or.inl rfl⟩
      · show (0 : ℝ) < 1 / 2 + a * 0
        norm_num
      · show (1 / 2 + a * 0 : ℝ) < 1
        norm_num)
    (fun _ => by
      refine ⟨?_, ?_, rfl, Or.inr rfl⟩
      · show (0 : ℝ) < 1 / 2 + a * 1
        linarith [ha.1]
      · show (1 / 2 + a * 1 : ℝ) < 1
        linarith [ha.2])

/-- The box of `TangleB.risingSlantedStrand` has unit width. -/
@[simp] theorem risingSlantedStrand_width (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 4)) :
    (risingSlantedStrand a ha).width = 1 := rfl

/-- The box of `TangleB.risingSlantedStrand` has height `1`. -/
@[simp] theorem risingSlantedStrand_height (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 4)) :
    (risingSlantedStrand a ha).height = 1 := rfl

/-- The arc of `TangleB.risingSlantedStrand`. -/
theorem risingSlantedStrand_arc (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 4)) (i : Fin 1) (t : ℝ) :
    (risingSlantedStrand a ha).arc i t = (1 / 2 + a * t, 0, t) :=
  rfl

/-- The rising slanted strand depends only on its slope. -/
theorem risingSlantedStrand_congr {a a' : ℝ} (h : a = a') (ha : a ∈ Icc (0 : ℝ) (1 / 4))
    (ha' : a' ∈ Icc (0 : ℝ) (1 / 4)) : risingSlantedStrand a ha = risingSlantedStrand a' ha' := by
  subst h
  rfl

/-- The rising slanted strand of slope zero is the vertical strand. -/
theorem risingSlantedStrand_zero (ha : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4)) :
    risingSlantedStrand 0 ha = risingStrandIn 1 one_pos := by
  refine ext_of rfl rfl (fun i t => ?_) (fun j => j.elim0)
  rw [risingSlantedStrand_arc, risingStrandIn_arc]
  norm_num

/-- The vertical strand is isotopic with free ends to every rising slanted strand: the upper end
point slides along the top line. -/
theorem freeEndIsotopic_risingStrandIn_risingSlantedStrand (a : ℝ)
    (ha : a ∈ Icc (0 : ℝ) (1 / 4)) :
    (risingStrandIn 1 one_pos).FreeEndIsotopic (risingSlantedStrand a ha) := by
  have hmem : ∀ s : ℝ, a * Real.sin (Real.pi * s / 2) ^ 2 ∈ Icc (0 : ℝ) (1 / 4) := by
    intro s
    have h0 := sq_nonneg (Real.sin (Real.pi * s / 2))
    have h1 : Real.sin (Real.pi * s / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    exact ⟨mul_nonneg ha.1 h0, by nlinarith [ha.1, ha.2]⟩
  have e0 : risingSlantedStrand (a * Real.sin (Real.pi * 0 / 2) ^ 2) (hmem 0)
      = risingStrandIn 1 one_pos := by
    rw [risingSlantedStrand_congr (by simp) (hmem 0) (left_mem_Icc.2 (by norm_num))]
    exact risingSlantedStrand_zero _
  have e1 : risingSlantedStrand (a * Real.sin (Real.pi * 1 / 2) ^ 2) (hmem 1)
      = risingSlantedStrand a ha := risingSlantedStrand_congr (by simp) _ _
  refine ⟨risingStrandIn 1 one_pos, IsRescaling.refl _,
    fun s => risingSlantedStrand (a * Real.sin (Real.pi * s / 2) ^ 2) (hmem s),
    ⟨fun _ => rfl, fun _ => rfl, fun i => ?_, fun j => j.elim0⟩, ?_, ?_⟩
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      risingSlantCurve (a * Real.sin (Real.pi * p.1 / 2) ^ 2) p.2
    unfold risingSlantCurve
    fun_prop
  · show (risingStrandIn 1 one_pos).IsReparam
      (risingSlantedStrand (a * Real.sin (Real.pi * 0 / 2) ^ 2) (hmem 0))
    rw [e0]
    exact IsReparam.refl _
  · show (risingSlantedStrand (a * Real.sin (Real.pi * 1 / 2) ^ 2) (hmem 1)).IsReparam
      (risingSlantedStrand a ha)
    rw [e1]
    exact IsReparam.refl _

/-- The tangle, in the box of unit width and height `1`, formed by the vertical strand over the
point `(1/2, 0)`, run upwards, and a horizontal round circle of radius `1/8` around the point
`(3/4, 0, z)`, where `0 < z < 1`. -/
noncomputable def strandAndRingAt (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : TangleB 1 1 where
  width := 1
  height := 1
  width_pos := one_pos
  height_pos := one_pos
  arc := fun _ => Curve.strand (1 / 2) 1 false
  circle := fun _ => ringCurve (3 / 4) (1 / 8) z
  arc_contDiff := fun _ => Curve.contDiff_strand _ _ _
  circle_contDiff := fun _ => ringCurve_contDiff _ _ _
  circle_periodic := fun _ => ringCurve_periodic _ _ _
  arc_deriv_ne_zero := fun _ t _ => Curve.deriv_strand_ne_zero _ one_ne_zero _ t
  circle_deriv_ne_zero := fun _ t => deriv_ringCurve_ne_zero _ _ t (by norm_num)
  arc_injective := fun i i' t _ t' _ hst =>
    ⟨Subsingleton.elim i i', ((Curve.strand_eq_iff one_ne_zero false).1 hst).2⟩
  circle_injective := fun j j' t ht t' ht' hst =>
    ⟨Subsingleton.elim j j', ringCurve_injOn _ _ (by norm_num) ht ht' hst⟩
  arc_ne_circle := fun _ _ t _ t' hst => by
    have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hst
    simp only [Curve.strand, ringCurve] at hx
    have := Real.neg_one_le_cos (2 * Real.pi * t')
    linarith
  arc_mem_openBox := fun _ t ht => by
    have hz := Curve.strand_snd_snd_mem_Ioo (1 / 2) one_pos false ht
    exact ⟨by norm_num [Curve.strand], by norm_num [Curve.strand], by norm_num [Curve.strand],
      by norm_num [Curve.strand], hz.1, hz.2⟩
  circle_mem_openBox := fun _ t => by
    have h1 := Real.neg_one_le_cos (2 * Real.pi * t)
    have h2 := Real.cos_le_one (2 * Real.pi * t)
    have h3 := Real.neg_one_le_sin (2 * Real.pi * t)
    have h4 := Real.sin_le_one (2 * Real.pi * t)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ringCurve] <;> linarith
  arc_zero_mem := fun _ => by
    rw [Curve.strand_zero]
    exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩
  arc_one_mem := fun _ => by
    rw [Curve.strand_one]
    exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩

/-- The box of `TangleB.strandAndRingAt` has unit width. -/
@[simp] theorem strandAndRingAt_width (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    (strandAndRingAt z hz0 hz1).width = 1 := rfl

/-- The box of `TangleB.strandAndRingAt` has height `1`. -/
@[simp] theorem strandAndRingAt_height (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    (strandAndRingAt z hz0 hz1).height = 1 := rfl

/-- The arc of `TangleB.strandAndRingAt` ascends from `(1/2, 0, 0)` to `(1/2, 0, 1)`. -/
theorem strandAndRingAt_arc (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i : Fin 1) (t : ℝ) :
    (strandAndRingAt z hz0 hz1).arc i t = (1 / 2, 0, t) := by
  show ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ) * t) = _
  rw [one_mul]

/-- The tangle `TangleB.strandAndRingAt` depends only on the height of its circle. -/
theorem strandAndRingAt_congr {z z' : ℝ} (h : z = z') (hz0 : 0 < z) (hz1 : z < 1) (hz0' : 0 < z')
    (hz1' : z' < 1) : strandAndRingAt z hz0 hz1 = strandAndRingAt z' hz0' hz1' := by
  subst h
  rfl

/-- The height `z + (z' - z) sin² (π s / 2)` of the circle at the time `s` of the family that
moves the circle from the height `z` to the height `z'`. -/
noncomputable def ringHeight (z z' s : ℝ) : ℝ :=
  z + (z' - z) * Real.sin (Real.pi * s / 2) ^ 2

/-- The moving circle stays strictly between the two planes. -/
theorem ringHeight_mem_Ioo {z z' : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hz' : z' ∈ Ioo (0 : ℝ) 1)
    (s : ℝ) : ringHeight z z' s ∈ Ioo (0 : ℝ) 1 := by
  have h0 := sq_nonneg (Real.sin (Real.pi * s / 2))
  have h1 : Real.sin (Real.pi * s / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  unfold ringHeight
  rcases le_total z z' with h | h
  · have h2 := mul_nonneg (sub_nonneg.2 h) h0
    have h3 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)
    exact ⟨by linarith [hz.1], by linarith [hz'.2]⟩
  · have h2 := mul_nonneg (sub_nonneg.2 h) h0
    have h3 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)
    exact ⟨by linarith [hz'.1], by linarith [hz.2]⟩

/-- The family starts at the height `z`. -/
theorem ringHeight_zero (z z' : ℝ) : ringHeight z z' 0 = z := by
  simp [ringHeight]

/-- The family ends at the height `z'`. -/
theorem ringHeight_one (z z' : ℝ) : ringHeight z z' 1 = z' := by
  simp [ringHeight]

/-- The vertical strand with a round circle beside it at the height `z` is fixed-end isotopic to
the one with the circle at the height `z'`: the circle is moved up or down. -/
theorem fixedEndIsotopic_strandAndRingAt {z z' : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hz0' : 0 < z')
    (hz1' : z' < 1) :
    (strandAndRingAt z hz0 hz1).FixedEndIsotopic (strandAndRingAt z' hz0' hz1') := by
  have hmem : ∀ s, ringHeight z z' s ∈ Ioo (0 : ℝ) 1 :=
    ringHeight_mem_Ioo (mem_Ioo.2 ⟨hz0, hz1⟩) (mem_Ioo.2 ⟨hz0', hz1'⟩)
  have e0 : strandAndRingAt (ringHeight z z' 0) (hmem 0).1 (hmem 0).2
      = strandAndRingAt z hz0 hz1 := strandAndRingAt_congr (ringHeight_zero z z') _ _ _ _
  have e1 : strandAndRingAt (ringHeight z z' 1) (hmem 1).1 (hmem 1).2
      = strandAndRingAt z' hz0' hz1' := strandAndRingAt_congr (ringHeight_one z z') _ _ _ _
  refine ⟨fun s => strandAndRingAt (ringHeight z z' s) (hmem s).1 (hmem s).2,
    ⟨fun _ => rfl, fun _ => rfl, fun i => ?_, fun j => ?_⟩, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => Curve.strand (1 / 2) 1 false p.2
    exact (Curve.contDiff_strand _ _ _).comp contDiff_snd
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => ringCurve (3 / 4) (1 / 8) (ringHeight z z' p.1) p.2
    unfold ringCurve ringHeight
    fun_prop
  · show (strandAndRingAt z hz0 hz1).IsReparam
      (strandAndRingAt (ringHeight z z' 0) (hmem 0).1 (hmem 0).2)
    rw [e0]
    exact IsReparam.refl _
  · show (strandAndRingAt (ringHeight z z' 1) (hmem 1).1 (hmem 1).2).IsReparam
      (strandAndRingAt z' hz0' hz1')
    rw [e1]
    exact IsReparam.refl _

/-! ### The end points and the image of a tangle with one interval -/

/-- A point of a tangle in the bottom plane or in the top plane of its box is an end point of an
interval. -/
theorem exists_eq_arc_end_of_mem_carrier {a c : ℕ} (T : TangleB a c) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ T.carrier) (hz : q.2.2 = 0 ∨ q.2.2 = T.height) :
    ∃ i, q = T.arc i 0 ∨ q = T.arc i 1 := by
  have hbox : ∀ p ∈ openBox T.width T.height, ¬ (p.2.2 = 0 ∨ p.2.2 = T.height) := by
    rintro p ⟨-, -, -, -, h5, h6⟩ (h | h)
    · exact h5.ne' h
    · exact h6.ne h
  rcases hq with hq | hq
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    obtain ⟨t, ht, rfl⟩ := hi
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact ⟨i, Or.inl (by rw [← h0])⟩
    · rcases eq_or_lt_of_le ht.2 with h1 | h1
      · exact ⟨i, Or.inr (by rw [h1])⟩
      · exact absurd hz (hbox _ (T.arc_mem_openBox i t ⟨h0, h1⟩))
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    obtain ⟨t, rfl⟩ := hj
    exact absurd hz (hbox _ (T.circle_mem_openBox j t))

/-- A tangle with one interval that ends in the top plane meets the bottom plane only at the
initial point of the interval. -/
theorem eq_arc_zero_of_mem_carrier {c : ℕ} (T : TangleB 1 c)
    (h1 : (T.arc 0 1).2.2 = T.height) {q : ℝ × ℝ × ℝ} (hq : q ∈ T.carrier) (hz : q.2.2 = 0) :
    q = T.arc 0 0 := by
  obtain ⟨i, hi | hi⟩ := T.exists_eq_arc_end_of_mem_carrier hq (Or.inl hz)
  · rw [hi, Subsingleton.elim i 0]
  · rw [hi, Subsingleton.elim i 0, h1] at hz
    exact absurd hz T.height_pos.ne'

/-- A tangle with one interval that starts in the bottom plane meets the top plane only at the
final point of the interval. -/
theorem eq_arc_one_of_mem_carrier {c : ℕ} (T : TangleB 1 c) (h0 : (T.arc 0 0).2.2 = 0)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ T.carrier) (hz : q.2.2 = T.height) : q = T.arc 0 1 := by
  obtain ⟨i, hi | hi⟩ := T.exists_eq_arc_end_of_mem_carrier hq (Or.inr hz)
  · rw [hi, Subsingleton.elim i 0, h0] at hz
    exact absurd hz.symm T.height_pos.ne'
  · rw [hi, Subsingleton.elim i 0]

/-- A fixed-end isotopy of tangles with one interval keeps the initial point of the interval. -/
theorem FixedEndIsotopic.arc_zero_eq {c : ℕ} {T T' : TangleB 1 c} (h : T.FixedEndIsotopic T') :
    T'.arc 0 0 = T.arc 0 0 := by
  obtain ⟨σ, hσ⟩ := h.exists_perm_endPoint
  have h0 := hσ (0, false)
  rwa [Subsingleton.elim (σ 0) 0] at h0

/-- A fixed-end isotopy of tangles with one interval keeps the final point of the interval. -/
theorem FixedEndIsotopic.arc_one_eq {c : ℕ} {T T' : TangleB 1 c} (h : T.FixedEndIsotopic T') :
    T'.arc 0 1 = T.arc 0 1 := by
  obtain ⟨σ, hσ⟩ := h.exists_perm_endPoint
  have h1 := hσ (0, true)
  rwa [Subsingleton.elim (σ 0) 0] at h1

/-- Two tangles with one interval in one box, with the same image and the same initial point of
the interval, differ by a change of parametrisation that keeps the ends of the interval: after
reversing suitable circles of the first, the second is obtained from it by an
orientation-preserving change of parametrisation. -/
theorem exists_isReparam_reverse_of_carrier_eq_of_arc_zero_eq {c : ℕ} {T T' : TangleB 1 c}
    (hw : T.width = T'.width) (hh : T.height = T'.height) (hc : T.carrier = T'.carrier)
    (h0 : T.arc 0 0 = T'.arc 0 0) :
    ∃ r : Fin c → Bool, (T.reverse (fun _ => false) r).IsReparam T' := by
  obtain ⟨s, r, hre⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  refine ⟨r, ?_⟩
  cases hs : s 0
  · have : s = fun _ => false := funext fun i => by rw [Subsingleton.elim i 0, hs]
    rwa [this] at hre
  · exfalso
    obtain ⟨σ, hσ⟩ := hre.exists_perm_endPoint
    have h1 := hσ (0, false)
    rw [Subsingleton.elim (σ 0) 0] at h1
    have h2 : T'.arc 0 0 = T.arc 0 1 := by
      rw [show T'.arc 0 0 = T'.endPoint (0, false) from rfl, h1]
      show T.arc 0 (revParam (s 0) 0) = T.arc 0 1
      rw [hs]
      simp [revParam]
    have h3 := (T.arc_injective 0 0 0 (left_mem_Icc.2 zero_le_one) 1
      (right_mem_Icc.2 zero_le_one) (h0.trans h2)).2
    exact zero_ne_one h3

end TangleB
