/-
Curves in the punctured plane and in the closed half-plane.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.UnitInterval

/-!
# Planar curves between marked points

The unit circle and segments of the real axis in the plane with marked points, a shear of the
plane fixing the integers, and a segment of the boundary line of the closed half-plane.
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace MarkedSurface.PlanarCurves

/-- The marked points of the plane: `-2`, `0`, `1` and `2`. -/
def marks : Finset ℂ := {-2, 0, 1, 2}

/-- The marked points `-2`, `0` and `1`. -/
def threeMarks : Finset ℂ := {-2, 0, 1}

/-- The only marked point `1`. -/
def oneMark : Finset ℂ := {1}

/-- The unit circle, as a loop at `1`. -/
def circlePath (t : unitInterval) : ℂ :=
  ⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩

/-- The loop around the unit circle is continuous. -/
theorem continuous_circlePath : Continuous circlePath := by
  have h : circlePath = fun t : unitInterval =>
      Complex.equivRealProdCLM.symm (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)) :=
    funext fun t => by simp [circlePath, Complex.ext_iff]
  rw [h]; fun_prop

/-- The loop runs once around the unit circle. -/
theorem range_circlePath : range circlePath = sphere (0 : ℂ) 1 := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨t, rfl⟩
    simp [circlePath, Complex.norm_eq_sqrt_sq_add_sq, Real.cos_sq_add_sin_sq]
  · intro hz
    have hne : z ≠ 0 := fun h => by simp [h] at hz
    have hc : Real.cos (Complex.arg z) = z.re := by rw [Complex.cos_arg hne, hz, div_one]
    have hs : Real.sin (Complex.arg z) = z.im := by rw [Complex.sin_arg, hz, div_one]
    have hpi := Real.pi_pos
    obtain ⟨hlo, hhi⟩ := Complex.arg_mem_Ioc z
    obtain ⟨k, hk0, hk1⟩ : ∃ k : ℤ, 0 ≤ (Complex.arg z + k * (2 * Real.pi)) / (2 * Real.pi) ∧
        (Complex.arg z + k * (2 * Real.pi)) / (2 * Real.pi) ≤ 1 := by
      rcases le_or_gt 0 (Complex.arg z) with h | h
      · refine ⟨0, ?_, ?_⟩
        · simp; positivity
        · rw [div_le_one (by positivity)]; simp; linarith
      · refine ⟨1, ?_, ?_⟩
        · exact div_nonneg (by simp; linarith) (by positivity)
        · rw [div_le_one (by positivity)]; simp; linarith
    refine ⟨⟨_, hk0, hk1⟩, Complex.ext ?_ ?_⟩
    · show Real.cos (2 * Real.pi * _) = z.re
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), Real.cos_add_int_mul_two_pi, hc]
    · show Real.sin (2 * Real.pi * _) = z.im
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), Real.sin_add_int_mul_two_pi, hs]

/-- The loop takes no value twice except at its two ends. -/
theorem circlePath_inj {s t : unitInterval} (h : circlePath s = circlePath t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have hc := congrArg Complex.re h
  have hs := congrArg Complex.im h
  simp [circlePath] at hc hs
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have hm' : (s : ℝ) - t = m := by
    have hpi := Real.pi_pos
    field_simp at hm
    nlinarith
  obtain ⟨s0, s1⟩ := s.2
  obtain ⟨t0, t1⟩ := t.2
  have hlo : (-1 : ℤ) ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith)
  have hhi : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
  interval_cases m <;> norm_num at hm'
  · exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith),
      Subtype.ext (show (t : ℝ) = 1 by linarith)⟩)
  · exact Or.inl (Subtype.ext (by linarith))
  · exact Or.inr (Or.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith),
      Subtype.ext (show (t : ℝ) = 0 by linarith)⟩)

/-- The loop starts and ends at `1`. -/
theorem circlePath_ends : circlePath 0 = 1 ∧ circlePath 1 = 1 := by
  constructor <;> simp [circlePath, Complex.ext_iff]

/-- A continuous real function on the closed disc that takes values on both sides of `c` on the
circle takes the value `c` at two points of the circle. -/
theorem exists_ne_eq_on_circle {f : closedBall (0 : ℂ) 1 → ℝ} (hf : Continuous f) {c : ℝ}
    {a b : closedBall (0 : ℂ) 1} (ha : (a : ℂ) ∈ sphere (0 : ℂ) 1)
    (hb : (b : ℂ) ∈ sphere (0 : ℂ) 1) (hac : f a < c) (hcb : c < f b) :
    ∃ z w : closedBall (0 : ℂ) 1, (z : ℂ) ∈ sphere (0 : ℂ) 1 ∧ (w : ℂ) ∈ sphere (0 : ℂ) 1 ∧
      z ≠ w ∧ f z = c ∧ f w = c := by
  have hn : ∀ t, ‖(a : ℂ) * circlePath t‖ = 1 := fun t => by
    rw [norm_mul, mem_sphere_zero_iff_norm.1 ha, one_mul, ← mem_sphere_zero_iff_norm,
      ← range_circlePath]
    exact mem_range_self t
  let g : unitInterval → closedBall (0 : ℂ) 1 := fun t =>
    ⟨(a : ℂ) * circlePath t, mem_closedBall_zero_iff.2 (hn t).le⟩
  have hg : Continuous (f ∘ g) :=
    hf.comp ((continuous_const.mul continuous_circlePath).subtype_mk _)
  have ha0 : (a : ℂ) ≠ 0 := ne_zero_of_mem_unit_sphere ⟨_, ha⟩
  have hg0 : g 0 = a := Subtype.ext (by simp [g, circlePath_ends.1])
  have hg1 : g 1 = a := Subtype.ext (by simp [g, circlePath_ends.2])
  obtain ⟨u, hu⟩ : (b : ℂ) / a ∈ range circlePath := by
    rw [range_circlePath, mem_sphere_zero_iff_norm, norm_div, mem_sphere_zero_iff_norm.1 ha,
      mem_sphere_zero_iff_norm.1 hb, div_one]
  have hgu : g u = b := Subtype.ext (by simp [g, hu, mul_div_cancel₀ _ ha0])
  obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ u from u.2.1)
    hg.continuousOn (show c ∈ Icc ((f ∘ g) 0) ((f ∘ g) u) from
      ⟨by simp [hg0, hac.le], by simp [hgu, hcb.le]⟩)
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc' (show u ≤ (1 : unitInterval) from u.2.2)
    hg.continuousOn (show c ∈ Icc ((f ∘ g) 1) ((f ∘ g) u) from
      ⟨by simp [hg1, hac.le], by simp [hgu, hcb.le]⟩)
  refine ⟨g s, g t, mem_sphere_zero_iff_norm.2 (hn s), mem_sphere_zero_iff_norm.2 (hn t),
    fun e => ?_, hsc, htc⟩
  rcases circlePath_inj (mul_left_cancel₀ ha0 (congrArg Subtype.val e)) with
    rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · have : s = u := le_antisymm hs.2 ht.1
    subst this
    simp [hgu] at hsc
    linarith
  · simp [hg0] at hsc
    linarith
  · simp [hg1] at hsc
    linarith

/-- The segment of the real axis from `a` to `b`, parametrised. -/
def segmentPath (a b : ℝ) (t : unitInterval) : ℂ := ((a + t * (b - a) : ℝ) : ℂ)

/-- The segment of the real axis from `a` to `b`. -/
def realSegment (a b : ℝ) : Set ℂ := range (segmentPath a b)

/-- A parametrised segment is continuous. -/
theorem continuous_segmentPath (a b : ℝ) : Continuous (segmentPath a b) := by
  unfold segmentPath; fun_prop

/-- A segment of the real axis as the set of its points. -/
theorem mem_realSegment_iff {a b : ℝ} (h : a < b) (z : ℂ) :
    z ∈ realSegment a b ↔ z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ b := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨t0, t1⟩ := t.2
    refine ⟨by simp [segmentPath], ?_, ?_⟩ <;> simp [segmentPath] <;> nlinarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨(z.re - a) / (b - a), div_nonneg (by linarith) (by linarith), ?_⟩, Complex.ext ?_ ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · simp [segmentPath, (sub_pos.2 h).ne']
    · exact (Complex.ofReal_im _).trans h0.symm

/-- The shear of the plane along the imaginary direction by `t · sin (π x)`, which fixes the
integers of the real axis. -/
def shear (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, z.im + t * Real.sin (Real.pi * z.re)⟩
  invFun z := ⟨z.re, z.im - t * Real.sin (Real.pi * z.re)⟩
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (show Continuous fun z : ℂ =>
        z.im + t * Real.sin (Real.pi * z.re) by fun_prop))).congr fun z => by simp [Complex.ext_iff]
  continuous_invFun :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (show Continuous fun z : ℂ =>
        z.im - t * Real.sin (Real.pi * z.re) by fun_prop))).congr fun z => by simp [Complex.ext_iff]

/-- The shear fixes the marked points. -/
theorem shear_marks (t : ℝ) {z : ℂ} (hz : z ∈ marks) : shear t z = z := by
  simp [marks] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp [shear, Complex.ext_iff, mul_comm Real.pi]

/-- The shear is jointly continuous. -/
theorem continuous_shear : Continuous fun x : unitInterval × ℂ => shear (x.1 : ℝ) x.2 := by
  refine (Complex.equivRealProdCLM.symm.continuous.comp
    ((show Continuous fun x : unitInterval × ℂ => x.2.re by fun_prop).prodMk
      (show Continuous fun x : unitInterval × ℂ =>
        x.2.im + (x.1 : ℝ) * Real.sin (Real.pi * x.2.re) by fun_prop))).congr fun z => ?_
  simp [shear, Complex.ext_iff]

/-- The sheared segment is another curve. -/
theorem shear_segment_ne : shear 1 '' realSegment (-2) 0 ≠ realSegment (-2) 0 := by
  intro h
  have h1 : shear 1 (⟨-1 / 2, 0⟩ : ℂ) ∈ realSegment (-2) 0 := h ▸ mem_image_of_mem _
    ((mem_realSegment_iff (by norm_num) _).2 ⟨rfl, by norm_num, by norm_num⟩)
  rw [mem_realSegment_iff (by norm_num)] at h1
  have h2 : Real.sin (Real.pi * (-1 / 2)) = -1 := by
    rw [show Real.pi * (-1 / 2) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  have h3 : (0 : ℝ) + 1 * Real.sin (Real.pi * (-1 / 2)) = 0 := h1.1
  rw [h2] at h3
  norm_num at h3

/-- The point `(0, a)` of the boundary line of the closed half-plane. -/
def edgePoint (a : ℝ) : EuclideanHalfSpace 2 := ⟨!₂[0, a], by simp⟩

open Classical in
/-- The two marked points `(0, 0)` and `(0, 1)` of the closed half-plane. -/
def edgeMarks : Finset (EuclideanHalfSpace 2) := {edgePoint 0, edgePoint 1}

/-- The segment of the boundary line between the two marked points. -/
def edgePath (t : unitInterval) : EuclideanHalfSpace 2 := edgePoint t

/-- The boundary segment is continuous. -/
theorem continuous_edgePath : Continuous edgePath := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- Points of the boundary line are boundary points. -/
theorem edgePoint_mem_boundary (a : ℝ) :
    edgePoint a ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  show (𝓡∂ 2).IsBoundaryPoint (edgePoint a)
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [edgePoint, extChartAt, modelWithCornersEuclideanHalfSpace, chartAt_self_eq]

/-- The marked points `-2` and `2`. -/
def crossMarks : Finset ℂ := {-2, 2}

/-- The height of the excursion of the crossed path: it runs once up and down the imaginary
segment in the middle third of the time. -/
def excursion (t : unitInterval) : ℝ := min (max (6 * (t : ℝ) - 2) 0) 2

/-- A path from `-2` to `2` along the real axis which makes an excursion along the imaginary axis
at `0`, so that it passes through `0` three times. -/
def crossPath (t : unitInterval) : ℂ :=
  ((min 0 (6 * (t : ℝ) - 2) + max 0 (6 * (t : ℝ) - 4) : ℝ) : ℂ) +
    (Real.sin (Real.pi * excursion t) : ℝ) * Complex.I

/-- The crossed path is continuous. -/
theorem continuous_crossPath : Continuous crossPath := by
  unfold crossPath excursion; fun_prop

/-- The coordinates of the crossed path. -/
theorem crossPath_coords (t : unitInterval) :
    (crossPath t).re = min 0 (6 * (t : ℝ) - 2) + max 0 (6 * (t : ℝ) - 4) ∧
      (crossPath t).im = Real.sin (Real.pi * excursion t) := by
  simp only [crossPath]
  constructor <;> simp [-Complex.ofReal_sin, -Complex.ofReal_mul]

/-- The crossed path starts at `-2` and ends at `2`. -/
theorem crossPath_ends : crossPath 0 = -2 ∧ crossPath 1 = 2 := by
  constructor <;> apply Complex.ext <;> norm_num [crossPath_coords, excursion, mul_comm Real.pi]

/-- The crossed path stays on the axes. -/
theorem crossPath_axes (t : unitInterval) : (crossPath t).re = 0 ∨ (crossPath t).im = 0 := by
  obtain ⟨h1, h2⟩ := crossPath_coords t
  rcases lt_or_ge (6 * (t : ℝ)) 2 with h | h
  · right
    rw [h2, excursion, max_eq_right (by linarith), min_eq_left (by norm_num)]
    simp
  rcases le_or_gt (6 * (t : ℝ)) 4 with h' | h'
  · left
    rw [h1, min_eq_left (by linarith), max_eq_left (by linarith), add_zero]
  · right
    rw [h2, excursion, max_eq_left (by linarith), min_eq_right (by linarith)]
    simp [mul_comm Real.pi]

/-- Between its ends the crossed path meets neither `-2` nor `2`. -/
theorem crossPath_notMem {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    crossPath t ∉ crossMarks := by
  have t0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm)
  have t1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)
  intro h
  simp [crossMarks] at h
  rcases h with h | h <;> have h' := congrArg Complex.re h <;>
    rw [(crossPath_coords t).1] at h' <;> norm_num at h' <;>
    rcases min_cases 0 (6 * (t : ℝ) - 2) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
    rcases max_cases 0 (6 * (t : ℝ) - 4) with ⟨b, b'⟩ | ⟨b, b'⟩ <;> linarith

end MarkedSurface.PlanarCurves
