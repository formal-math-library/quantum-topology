/-
Curves around two vertical strands that the twist of space carries to the parts of the loop of a
parallel of a twisted strand.
-/
import Canon.Lemmas.Tangle.RectAnnulus
import Canon.Lemmas.Tangle.TwoHelixTwist

/-!
# Curves around two vertical strands

The twist `TangleB.helixTwist` carries the complement of two vertical strands to the complement
of the full twist `TangleB.twoHelix`.  Here are the curves between the vertical strands that
correspond to the parts of the loop of a parallel of a twisted strand: `TangleB.windCurve`, which
winds around one strand and becomes the strand moved towards the front, and
`TangleB.spiralCurve`, which turns around the axis in the bottom face and becomes a segment.
Both lie between rectangles around a strand or around the axis, where homotopy classes of paths
are read off from winding numbers (`Canon.Lemmas.Tangle.RectAnnulus`), and their winding numbers
are computed.
-/

open Set unitInterval
open scoped Real

noncomputable section

namespace TangleB

variable {h : ℝ} {hh : 0 < h}

/-- The two strands of `TangleB.twoHelix` lie at the distance `1 / 4` on either side of the
axis. -/
theorem twoHelixRadius_eq (j : Fin 2) :
    twoHelixRadius j = -(1 / 4) ∨ twoHelixRadius j = 1 / 4 := by
  unfold twoHelixRadius
  split_ifs <;> simp

/-- A point of the box that does not lie on one of the two vertical lines over the points
`1 / 4` and `3 / 4` lies in the complement of the two vertical strands. -/
theorem mem_complement_twoHelix_zero {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) h))
    (hne : ∀ i : Fin 2, q.1 = 1 / 2 + twoHelixRadius i → q.2.1 ≠ 0) :
    q ∈ (twoHelix h hh 0 Real.sin_zero).complement := by
  refine ⟨hq, ?_⟩
  rintro (hm | hm)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    obtain ⟨t, -, rfl⟩ := hi
    rw [twoHelix_arc] at hne
    exact hne i (by simp) (by simp)
  · obtain ⟨i, -⟩ := mem_iUnion.1 hm
    exact i.elim0

/-- The region between two rectangles around one of the two vertical strands, the outer one
reaching as far as the plane halfway between the strands, lies in the complement of the
strands. -/
theorem rectAnnulus_strand_subset (j : Fin 2) {g : ℝ} (hg : 0 < g) :
    rectAnnulus (1 / 2 + twoHelixRadius j) g g (1 / 4) 1 (Icc 0 h) ⊆
      (twoHelix h hh 0 Real.sin_zero).complement := by
  rintro q ⟨hx, hy, hor, hz⟩
  rw [abs_le] at hx hy
  have hr := twoHelixRadius_eq j
  refine mem_complement_twoHelix_zero ⟨⟨?_, ?_⟩, ⟨hy.1, hy.2⟩, hz⟩ fun i hi h0 => ?_
  · rcases hr with hr | hr <;> rw [hr] at hx <;> linarith [hx.1]
  · rcases hr with hr | hr <;> rw [hr] at hx <;> linarith [hx.2]
  · rw [hi] at hx hor
    rw [h0, abs_zero] at hor
    rcases twoHelixRadius_eq i with hri | hri <;> rcases hr with hr | hr <;>
      rw [hri, hr] at hx hor
    · norm_num at hor
      linarith
    · linarith [hx.1]
    · linarith [hx.2]
    · norm_num at hor
      linarith

/-- The region between the box and a rectangle around the segment that joins the two vertical
strands lies in the complement of the strands. -/
theorem rectAnnulus_axis_subset :
    rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) ⊆
      (twoHelix h hh 0 Real.sin_zero).complement := by
  rintro q ⟨hx, hy, hor, hz⟩
  rw [abs_le] at hx hy
  refine mem_complement_twoHelix_zero ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨hy.1, hy.2⟩, hz⟩
    fun i hi h0 => ?_
  rw [hi, h0, abs_zero, add_sub_cancel_left, abs_twoHelixRadius] at hor
  rcases hor with hor | hor
  · exact lt_irrefl _ hor
  · norm_num at hor

/-- A curve that descends around the `j`-th vertical strand at the distance `1 / 8`, starting
in front of the strand and turning by the angle `a`, clockwise seen from above. -/
def windCurve (h a : ℝ) (j : Fin 2) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + twoHelixRadius j - 1 / 8 * Real.sin (a * t), -(1 / 8) * Real.cos (a * t), h * (1 - t))

/-- The twist carries the curve around the vertical strand to the string of `TangleB.twoHelix`
moved towards the front by `1 / 8`. -/
theorem helixTwist_windCurve (hh : h ≠ 0) (a : ℝ) (j : Fin 2) (t : ℝ) :
    helixTwist h a (windCurve h a j t) =
      (1 / 2 + twoHelixRadius j * Real.cos (a * t), twoHelixRadius j * Real.sin (a * t) - 1 / 8,
        h * (1 - t)) := by
  have hr : twoHelixRadius j ^ 2 = 1 / 16 := by
    rw [← sq_abs, abs_twoHelixRadius]
    norm_num
  have hcs := Real.cos_sq_add_sin_sq (a * t)
  have hang : helixTwistAngle h a (windCurve h a j t) = a * t := by
    rw [helixTwistAngle_of_le]
    · simp only [windCurve]
      field_simp
      ring
    · simp only [windCurve]
      nlinarith [sq_nonneg (twoHelixRadius j + Real.sin (a * t) / 4), sq_nonneg (Real.cos (a * t)),
        sq_nonneg (Real.sin (a * t))]
  simp only [helixTwist, hang]
  simp only [windCurve]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only
    ring
  · simp only
    linear_combination (-(1 / 8 : ℝ)) * hcs

/-- The curve around the `j`-th vertical strand lies between two rectangles around the
strand. -/
theorem windCurve_mem (hh : 0 < h) (a : ℝ) (j : Fin 2) {g : ℝ} (hg : g ≤ 1 / 16) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    windCurve h a j t ∈ rectAnnulus (1 / 2 + twoHelixRadius j) g g (1 / 4) 1 (Icc 0 h) := by
  have hcs := Real.cos_sq_add_sin_sq (a * t)
  have hs := abs_le.1 (Real.abs_sin_le_one (a * t))
  have hc := abs_le.1 (Real.abs_cos_le_one (a * t))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show |1 / 2 + twoHelixRadius j - 1 / 8 * Real.sin (a * t) - (1 / 2 + twoHelixRadius j)| ≤ 1 / 4
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · show |-(1 / 8) * Real.cos (a * t)| ≤ 1
    rw [abs_le]
    constructor <;> linarith [hc.1, hc.2]
  · show g < |1 / 2 + twoHelixRadius j - 1 / 8 * Real.sin (a * t) - (1 / 2 + twoHelixRadius j)| ∨
      g < |-(1 / 8) * Real.cos (a * t)|
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    obtain ⟨h1, h2⟩ := hcon
    rw [abs_le] at h1 h2
    have hg0 : 0 ≤ g := by linarith [h2.1, h2.2]
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  · show (0 : ℝ) ≤ h * (1 - t)
    exact mul_nonneg hh.le (by linarith [ht.2])
  · show h * (1 - t) ≤ h
    nlinarith [ht.1]

/-- The curve in the bottom face that the inverse twist makes of the segment from the point in
front of the `j`-th strand to the midpoint of the front edge: it turns once around the axis. -/
def spiralCurve (h a : ℝ) (j : Fin 2) (s : ℝ) : ℝ × ℝ × ℝ :=
  helixTwist h (-a) (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s)

/-- The twist carries the curve in the bottom face back to the segment. -/
theorem helixTwist_spiralCurve (h a : ℝ) (j : Fin 2) (s : ℝ) :
    helixTwist h a (spiralCurve h a j s) =
      segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s := by
  unfold spiralCurve
  rw [helixTwist_helixTwist, neg_add_cancel, helixTwist_zero]

/-- The curve in the bottom face lies between the box and the rectangle around the segment that
joins the two strands. -/
theorem spiralCurve_mem (hh : 0 < h) {a : ℝ} (ha : Real.sin a = 0) (hcos : Real.cos a = 1)
    (j : Fin 2) (s : I) :
    spiralCurve h a j s ∈ rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) := by
  have hs0 := s.2.1
  have hs1 := s.2.2
  have hr := abs_le.1 (abs_twoHelixRadius j).le
  have hr2 : twoHelixRadius j ^ 2 = 1 / 16 := by
    rw [← sq_abs, abs_twoHelixRadius]
    norm_num
  -- the point of the segment
  have hq1 : (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s).1 =
      1 / 2 + (1 - (s : ℝ)) * twoHelixRadius j := by
    show (1 - (s : ℝ)) * (1 / 2 + twoHelixRadius j) + s * (1 / 2) = _
    ring
  have hq2 : (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s).2.1 =
      -(1 / 8) - 7 / 8 * (s : ℝ) := by
    show (1 - (s : ℝ)) * (-(1 / 8)) + s * (-1) = _
    ring
  have hq3 : (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s).2.2 = 0 := by
    show (1 - (s : ℝ)) * 0 + s * 0 = _
    ring
  have hmemq : segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s ∈
      rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) := by
    refine ⟨?_, ?_, Or.inr ?_, ?_⟩
    · rw [hq1, abs_le]
      constructor <;> nlinarith [hr.1, hr.2]
    · rw [hq2, abs_le]
      constructor <;> linarith
    · rw [hq2, lt_abs]
      right
      linarith
    · rw [hq3]
      exact ⟨le_refl _, hh.le⟩
  have hrad := helixTwist_radius h (-a)
    (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s)
  have hz : (spiralCurve h a j s).2.2 = 0 := hq3
  rcases le_or_gt ((((segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s).1 -
      1 / 2) ^ 2 + (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s).2.1 ^ 2))
      (9 / 64) with hρ | hρ
  · unfold spiralCurve
    rw [helixTwist_of_le_of_bottom h ha hcos hρ hq3]
    exact hmemq
  · rcases le_or_gt (1 / 4) ((((segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0)
        (1 / 2, -1, 0) s).1 - 1 / 2) ^ 2 +
        (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s).2.1 ^ 2)) with hρ' | hρ'
    · unfold spiralCurve
      rw [helixTwist_of_le h (-a) hρ']
      exact hmemq
    · have e : spiralCurve h a j s = helixTwist h (-a)
          (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s) := rfl
      rw [← e] at hrad
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [abs_le]
        constructor <;> nlinarith [sq_nonneg ((spiralCurve h a j s).2.1)]
      · rw [abs_le]
        constructor <;> nlinarith [sq_nonneg ((spiralCurve h a j s).1 - 1 / 2)]
      · by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        obtain ⟨h1, h2⟩ := hcon
        rw [abs_le] at h1 h2
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      · rw [hz]
        exact ⟨le_refl _, hh.le⟩

/-- Along the curve around the `j`-th vertical strand, the horizontal position relative to the
strand turns by the angle `a` in the negative sense. -/
theorem logChange_windCurve (h a : ℝ) (j : Fin 2) :
    Complex.logChange (fun t : I => planePhase (1 / 2 + twoHelixRadius j) (windCurve h a j t)) =
      -((a : ℂ) * Complex.I) := by
  have e : (fun t : I => planePhase (1 / 2 + twoHelixRadius j) (windCurve h a j t)) =
      fun t : I => ((-(1 / 8) : ℝ) : ℂ) *
        (Complex.I * Complex.exp (((-(a * (t : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
    funext t
    apply Complex.ext
    · rw [planePhase_re, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg]
      simp only [windCurve]
      ring
    · rw [planePhase_im, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg]
      simp only [windCurve]
  have hc : Continuous fun t : I => Complex.exp (((-(a * (t : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have hc' : Continuous fun t : I =>
      Complex.I * Complex.exp (((-(a * (t : ℝ)) : ℝ) : ℂ) * Complex.I) := continuous_const.mul hc
  rw [e, Complex.logChange_const_mul (by norm_num) hc'
      (fun s => mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)),
    Complex.logChange_const_mul Complex.I_ne_zero hc (fun s => Complex.exp_ne_zero _),
    Complex.logChange_exp (f := fun t : I => ((-(a * (t : ℝ)) : ℝ) : ℂ) * Complex.I)
      (by fun_prop)]
  simp

/-- Along the curve in the bottom face, the horizontal position relative to the axis turns by
the angle `a` more than along the segment of which it is the image. -/
theorem logChange_spiralCurve (h a : ℝ) (j : Fin 2) :
    Complex.logChange (fun s : I => planePhase (1 / 2) (spiralCurve h a j s)) =
      (a : ℂ) * Complex.I + Complex.logChange (fun s : I => planePhase (1 / 2)
        (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s)) := by
  have hr2 : twoHelixRadius j ^ 2 = 1 / 16 := by
    rw [← sq_abs, abs_twoHelixRadius]
    norm_num
  have hseg : Continuous fun s : I =>
      segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s := by
    unfold segPoint
    fun_prop
  have e : (fun s : I => planePhase (1 / 2) (spiralCurve h a j s)) = fun s : I =>
      Complex.exp ((helixTwistAngle h (-a)
        (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s) : ℂ) * Complex.I) *
      planePhase (1 / 2) (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s) := by
    funext s
    exact planePhase_helixTwist h (-a) _
  have hcont1 : Continuous fun s : I => ((helixTwistAngle h (-a)
      (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s) : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp ((continuous_helixTwistAngle h (-a)).comp hseg)).mul
      continuous_const
  have hne : ∀ s : I, planePhase (1 / 2)
      (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s) ≠ 0 := by
    intro s h0
    have him := congrArg Complex.im h0
    rw [planePhase_im, Complex.zero_im] at him
    have : (1 - (s : ℝ)) * (-(1 / 8)) + s * (-1) = 0 := him
    nlinarith [s.2.1, s.2.2]
  have hcont2 : Continuous fun s : I => Complex.exp (((helixTwistAngle h (-a)
      (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s) : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp hcont1
  have hcont3 : Continuous fun s : I => planePhase (1 / 2)
      (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s) :=
    (continuous_planePhase _).comp hseg
  rw [e, Complex.logChange_mul hcont2 (fun s => Complex.exp_ne_zero _) hcont3 hne,
    Complex.logChange_exp hcont1]
  congr 1
  have h1 : helixTwistAngle h (-a)
      (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) ((1 : I) : ℝ)) = 0 := by
    unfold helixTwistAngle
    rw [helixTaper_of_ge, mul_zero]
    rw [Real.le_sqrt' (by norm_num)]
    simp [segPoint]
    norm_num
  have h0 : helixTwistAngle h (-a)
      (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) ((0 : I) : ℝ)) = -a := by
    rw [helixTwistAngle_of_le]
    · simp [segPoint]
    · simp [segPoint]
      nlinarith
  rw [h1, h0]
  push_cast
  ring

/-- The changes of the logarithm of the horizontal position relative to the axis along the
segment in the top face from the midpoint of the front edge to the point in front of the `j`-th
strand, and along the segment back in the bottom face, cancel. -/
theorem logChange_top_add_bottom (h : ℝ) (j : Fin 2) :
    Complex.logChange (fun s : I => planePhase (1 / 2)
        (segPoint (1 / 2, -1, h) (1 / 2 + twoHelixRadius j, -(1 / 8), h) s)) +
      Complex.logChange (fun s : I => planePhase (1 / 2)
        (segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2, -1, 0) s)) = 0 := by
  rw [logChange_segPoint_level (φ := planePhase (1 / 2)) (b := 1 / 2) (z₀ := h) (fun _ _ => rfl)
      (x := (1 / 2, -1, h)) (y := (1 / 2 + twoHelixRadius j, -(1 / 8), h)) rfl rfl
      (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [Complex.I_mul_re, planePhase_im]; norm_num),
    logChange_segPoint_level (φ := planePhase (1 / 2)) (b := 1 / 2) (z₀ := 0) (fun _ _ => rfl)
      (x := (1 / 2 + twoHelixRadius j, -(1 / 8), 0)) (y := (1 / 2, -1, 0)) rfl rfl
      (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)]
  have e1 : planePhase (1 / 2) (1 / 2 + twoHelixRadius j, -(1 / 8), h) =
      planePhase (1 / 2) (1 / 2 + twoHelixRadius j, -(1 / 8), 0) := rfl
  have e2 : planePhase (1 / 2) ((1 / 2 : ℝ), (-1 : ℝ), h) =
      planePhase (1 / 2) ((1 / 2 : ℝ), (-1 : ℝ), (0 : ℝ)) := rfl
  rw [e1, e2]
  ring

/-- The segment in the top face from the midpoint of the front edge to the point in front of a
vertical strand lies between the box and the rectangle around the segment that joins the
strands. -/
theorem segPoint_top_mem_rectAnnulus (hh : 0 < h) (j : Fin 2) (t : I) :
    segPoint (1 / 2, -1, h) (1 / 2 + twoHelixRadius j, -(1 / 8), h) t ∈
      rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) := by
  have hr := abs_le.1 (abs_twoHelixRadius j).le
  have hhh : h ∈ Icc (0 : ℝ) h := ⟨hh.le, le_refl _⟩
  refine segPoint_mem_rectAnnulus (convex_Icc 0 h) ⟨?_, ?_, hhh⟩ ⟨?_, ?_, hhh⟩
    (Or.inl ⟨?_, ?_⟩) t
  · show |(1 : ℝ) / 2 - 1 / 2| ≤ 1 / 2
    norm_num
  · show |(-1 : ℝ)| ≤ 1
    norm_num
  · show |1 / 2 + twoHelixRadius j - 1 / 2| ≤ 1 / 2
    rw [abs_le]
    constructor <;> linarith [hr.1, hr.2]
  · show |(-(1 / 8) : ℝ)| ≤ 1
    norm_num
  · show (-1 : ℝ) < -(1 / 16)
    norm_num
  · show (-(1 / 8) : ℝ) < -(1 / 16)
    norm_num

/-- The vertical segment in the front face over the midpoint of the front edge lies between the
box and the rectangle around the segment that joins the strands. -/
theorem segPoint_front_mem_rectAnnulus (hh : 0 < h) (t : I) :
    segPoint (1 / 2, -1, 0) (1 / 2, -1, h) t ∈
      rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) := by
  refine segPoint_mem_rectAnnulus (convex_Icc 0 h) ⟨?_, ?_, ⟨le_refl _, hh.le⟩⟩
    ⟨?_, ?_, ⟨hh.le, le_refl _⟩⟩ (Or.inl ⟨?_, ?_⟩) t
  · show |(1 : ℝ) / 2 - 1 / 2| ≤ 1 / 2
    norm_num
  · show |(-1 : ℝ)| ≤ 1
    norm_num
  · show |(1 : ℝ) / 2 - 1 / 2| ≤ 1 / 2
    norm_num
  · show |(-1 : ℝ)| ≤ 1
    norm_num
  · show (-1 : ℝ) < -(1 / 16)
    norm_num
  · show (-1 : ℝ) < -(1 / 16)
    norm_num

/-- The vertical segment in front of a vertical strand, at the distance `1 / 8`, lies between the
box and the rectangle around the segment that joins the strands. -/
theorem segPoint_drop_mem_rectAnnulus (hh : 0 < h) (j : Fin 2) (t : I) :
    segPoint (1 / 2 + twoHelixRadius j, -(1 / 8), 0) (1 / 2 + twoHelixRadius j, -(1 / 8), h) t ∈
      rectAnnulus (1 / 2) (1 / 4) (1 / 16) (1 / 2) 1 (Icc 0 h) := by
  have hr := abs_le.1 (abs_twoHelixRadius j).le
  have hx : |1 / 2 + twoHelixRadius j - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [hr.1, hr.2]
  have hy : |(-(1 / 8) : ℝ)| ≤ 1 := by norm_num
  exact segPoint_mem_rectAnnulus (convex_Icc 0 h) ⟨hx, hy, ⟨le_refl _, hh.le⟩⟩
    ⟨hx, hy, ⟨hh.le, le_refl _⟩⟩
    (Or.inl ⟨by show (-(1 / 8) : ℝ) < -(1 / 16); norm_num,
      by show (-(1 / 8) : ℝ) < -(1 / 16); norm_num⟩) t

end TangleB
