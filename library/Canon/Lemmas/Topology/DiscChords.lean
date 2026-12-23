/-
Chords and crossing paths of the closed unit disc.
-/
import Canon.Lemmas.Skein.Punctured.Planar
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected

/-!
# Chords and crossing paths of the closed unit disc

Auxiliary facts on straight paths between points of the closed unit disc of the complex plane, and
on paths joining the four points `1, i, -1, -i` of its boundary circle.

## Main results

* `Circle.fourPoints`: the four points `1, i, -1, -i` of the circle, in this order.
* `Circle.sixPoints`: six points of the circle with rational coordinates, in counterclockwise
  order.
* `Circle.chord_spec`: the chords joining the points `p i` and `p (σ i)`, for a pairing `σ` of
  points of the circle, are injective paths in the closed unit disc, and the chord of `σ i` is the
  chord of `i` run backwards.
* `Complex.disjoint_segment_of_lt_of_lt`: two segments separated by a level line of a real linear
  form are disjoint.
* `Complex.exists_eq_of_crossing_closedBall`: a path from `-1` to `1` and a path from `-i` to `i`
  in the closed unit disc have a common point.
* `Circle.outerArc`: an arc from `i` to `-i` that leaves the disc and misses the diameter from
  `-1` to `1`.
-/

open Set Metric

noncomputable section

namespace Complex

/-- Two segments of the plane are disjoint if a real linear form takes values above a level `r` at
the end points of the first one and values below `r` at the end points of the second one. -/
theorem disjoint_segment_of_lt_of_lt (f : ℂ →ₗ[ℝ] ℝ) (r : ℝ) {a b c d : ℂ} (ha : r < f a)
    (hb : r < f b) (hc : f c < r) (hd : f d < r) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have h1 : r < f z := (convex_halfSpace_gt f.isLinear r).segment_subset ha hb hz
  have h2 : f z < r := (convex_halfSpace_lt f.isLinear r).segment_subset hc hd hz'
  exact lt_asymm h1 h2

/-- The straight path between two points of the closed unit disc stays in the disc. -/
theorem range_segment_subset_closedBall {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    range (Path.segment a b) ⊆ closedBall 0 1 := by
  rw [Path.range_segment]
  exact (convex_closedBall (0 : ℂ) 1).segment_subset (mem_closedBall_zero_iff.2 ha)
    (mem_closedBall_zero_iff.2 hb)

/-- The straight path from `b` to `a` is the straight path from `a` to `b` run backwards. -/
theorem segment_apply_symm (a b : ℂ) (t : unitInterval) :
    Path.segment b a t = Path.segment a b (unitInterval.symm t) := by
  rw [← Path.segment_symm a b]
  rfl

/-- **Crossing paths in the disc.**  A path from `-1` to `1` and a path from `-i` to `i`, both
in the closed unit disc, have a common point. -/
theorem exists_eq_of_crossing_closedBall {γ δ : unitInterval → ℂ} (hγ : Continuous γ)
    (hδ : Continuous δ) (hγ0 : γ 0 = -1) (hγ1 : γ 1 = 1) (hδ0 : δ 0 = -I) (hδ1 : δ 1 = I)
    (hγd : ∀ t, ‖γ t‖ ≤ 1) (hδd : ∀ t, ‖δ t‖ ≤ 1) : ∃ s t, γ s = δ t := by
  set P : ℝ → ℝ × ℝ := fun t => ((γ (projIcc 0 1 zero_le_one t)).re,
    (γ (projIcc 0 1 zero_le_one t)).im) with hP
  set Q : ℝ → ℝ × ℝ := fun t => ((δ (projIcc 0 1 zero_le_one t)).re,
    (δ (projIcc 0 1 zero_le_one t)).im) with hQ
  have hPc : Continuous P :=
    (continuous_re.comp (hγ.comp continuous_projIcc)).prodMk
      (continuous_im.comp (hγ.comp continuous_projIcc))
  have hQc : Continuous Q :=
    (continuous_re.comp (hδ.comp continuous_projIcc)).prodMk
      (continuous_im.comp (hδ.comp continuous_projIcc))
  have e0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  have e1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  obtain ⟨s, -, t, -, hst⟩ := Skein.Punctured.exists_eq_of_crossing (p := P) (q := Q)
    hPc.continuousOn hQc.continuousOn
    (fun t _ => by
      have h := abs_le.1 ((abs_re_le_norm _).trans (hδd (projIcc 0 1 zero_le_one t)))
      simp only [hP, hQ, e0, e1, hγ0, hγ1, neg_re, one_re]
      exact h)
    (fun s _ => by
      have h := abs_le.1 ((abs_im_le_norm _).trans (hγd (projIcc 0 1 zero_le_one s)))
      simp only [hP, hQ, e0, e1, hδ0, hδ1, neg_im, I_im]
      exact h)
  refine ⟨projIcc 0 1 zero_le_one s, projIcc 0 1 zero_le_one t, Complex.ext ?_ ?_⟩
  · exact congrArg Prod.fst hst
  · exact congrArg Prod.snd hst

end Complex

namespace Circle

open Complex

/-- The point `i` of the unit circle. -/
def imagUnit : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

/-- The complex number underlying the point `imagUnit` of the unit circle is `i`. -/
@[simp] theorem coe_imagUnit : (imagUnit : ℂ) = Complex.I := rfl

/-- The four points `1, i, -1, -i` of the unit circle, in this (counterclockwise) order. -/
def fourPoints : Fin (2 * 2) ↪ Circle where
  toFun := ![1, imagUnit, -1, -imagUnit]
  inj' := by
    intro a b h
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    fin_cases a <;> fin_cases b <;>
      first
      | rfl
      | (exfalso; simp [Complex.ext_iff] at h'; done)
      | (exfalso; simp [Complex.ext_iff] at h'; norm_num at h')

/-- The complex numbers `1, i, -1, -i` underlying `Circle.fourPoints`. -/
theorem coe_fourPoints (k : Fin (2 * 2)) :
    (fourPoints k : ℂ) = ![1, Complex.I, -1, -Complex.I] k := by
  fin_cases k <;> rfl

/-- The chords joining paired points of the circle: for a pairing `σ` without fixed points of
distinct points `p i` of the unit circle, the straight path from `p i` to `p (σ i)` is injective
and lies in the closed unit disc, and the straight path of `σ i` is that of `i` run backwards. -/
theorem chord_spec {ι : Type*} (p : ι ↪ Circle) (σ : ι → ι) (hσ : ∀ i, σ (σ i) = i)
    (hne : ∀ i, σ i ≠ i) (i : ι) :
    Function.Injective (Path.segment (p i : ℂ) (p (σ i))) ∧
      range (Path.segment (p i : ℂ) (p (σ i))) ⊆ closedBall 0 1 ∧
      ∀ t, Path.segment (p (σ i) : ℂ) (p (σ (σ i))) t =
        Path.segment (p i : ℂ) (p (σ i)) (unitInterval.symm t) := by
  refine ⟨Path.segment_injective_of_ne fun h => hne i (p.injective (Circle.coe_injective h)).symm,
    range_segment_subset_closedBall (Circle.norm_coe _).le (Circle.norm_coe _).le, fun t => ?_⟩
  rw [hσ i]
  exact segment_apply_symm _ _ t

/-- An arc from `i` to `-i` through the point `2`: it leaves the closed unit disc. -/
def outerArc : Path (Complex.I : ℂ) (-Complex.I) where
  toFun t := ((8 * (t : ℝ) * (1 - t) : ℝ) : ℂ) + ((1 - 2 * (t : ℝ) : ℝ) : ℂ) * Complex.I
  continuous_toFun := by fun_prop
  source' := by
    apply Complex.ext <;> simp
  target' := by
    apply Complex.ext
    · simp
    · simp
      norm_num

/-- The real part of the outer arc at the time `t` is `8 * t * (1 - t)`. -/
theorem outerArc_re (t : unitInterval) : (outerArc t).re = 8 * (t : ℝ) * (1 - t) := by
  simp [outerArc]

/-- The imaginary part of the outer arc at the time `t` is `1 - 2 * t`. -/
theorem outerArc_im (t : unitInterval) : (outerArc t).im = 1 - 2 * (t : ℝ) := by
  simp [outerArc]

/-- The outer arc has no double point: its imaginary part is strictly decreasing. -/
theorem outerArc_injective : Function.Injective outerArc := by
  intro s t h
  have h' := congrArg Complex.im h
  rw [outerArc_im, outerArc_im] at h'
  exact Subtype.ext (by linarith)

/-- The outer arc misses the diameter from `1` to `-1`: it meets the real axis at `2` only. -/
theorem disjoint_range_segment_outerArc :
    Disjoint (range (Path.segment (1 : ℂ) (-1))) (range outerArc) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, rfl⟩ ⟨t, ht⟩
  have him := congrArg Complex.im ht
  have hre := congrArg Complex.re ht
  rw [outerArc_im] at him
  rw [outerArc_re] at hre
  simp only [Path.segment_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im] at him hre
  have ht2 : (t : ℝ) = 1 / 2 := by linarith
  have hs := s.2.1
  rw [ht2] at hre
  linarith

/-- The point `x + y i` of the unit circle, for real numbers with `x² + y² = 1`. -/
def ofSqAddSq (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : Circle :=
  ⟨⟨x, y⟩, mem_sphere_zero_iff_norm.2 <|
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith⟩

/-- The complex number underlying the point `ofSqAddSq x y h` of the unit circle is `x + y * i`. -/
@[simp] theorem coe_ofSqAddSq (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    (ofSqAddSq x y h : ℂ) = ⟨x, y⟩ := rfl

/-- Six points of the unit circle in counterclockwise order: `1`, `(3 + 4i)/5`, `(-3 + 4i)/5`,
`-1`, `(-3 - 4i)/5`, `(3 - 4i)/5`. -/
def sixPoints : Fin (2 * 3) ↪ Circle where
  toFun := ![ofSqAddSq 1 0 (by norm_num), ofSqAddSq (3 / 5) (4 / 5) (by norm_num),
    ofSqAddSq (-3 / 5) (4 / 5) (by norm_num), ofSqAddSq (-1) 0 (by norm_num),
    ofSqAddSq (-3 / 5) (-4 / 5) (by norm_num), ofSqAddSq (3 / 5) (-4 / 5) (by norm_num)]
  inj' := by
    intro a b h
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    fin_cases a <;> fin_cases b <;>
      first
      | rfl
      | (exfalso; simp [Complex.ext_iff] at h'; done)
      | (exfalso; simp [Complex.ext_iff] at h'; norm_num at h')

/-- The complex numbers underlying `Circle.sixPoints`. -/
theorem coe_sixPoints (k : Fin (2 * 3)) :
    (sixPoints k : ℂ) = ![⟨1, 0⟩, ⟨3 / 5, 4 / 5⟩, ⟨-3 / 5, 4 / 5⟩, ⟨-1, 0⟩, ⟨-3 / 5, -4 / 5⟩,
      ⟨3 / 5, -4 / 5⟩] k := by
  fin_cases k <;> rfl

end Circle
