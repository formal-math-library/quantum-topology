/-
Orientation-preserving charts of the closed annulus `[0, 1] × Circle` at a boundary circle, and
an arc with both ends on this circle.
-/
import Canon.Lemmas.Skein.AnnulusArc
import Canon.Lemmas.Skein.BigonCharts
import Canon.Lemmas.Surface.TorusOrientation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Oriented charts of the annulus at a boundary circle

The closed annulus `[0, 1] × Circle` carries the product of the orientation of the segment by
increasing parameter and of the counterclockwise orientation of the circle.  It is covered by
the strip `[0, 1] × ℝ` through the map `(t, θ) ↦ (t, exp (i θ))`, which preserves orientation,
so the oriented charts of the strip at its left edge give oriented charts of the annulus at its
boundary circle `{0} × Circle` (`Skein.IsOrientedHalfDisc`).  Such a chart covers an arc of the
circle of any length smaller than `2 π`, run through clockwise; so of two different points of
this circle each one comes before the other one in the direction of the boundary.

The file also gives an arc of the annulus with both ends on the circle `{0} × Circle`, and the
stated tangle over it.

## Main definitions and statements

* `Skein.AnnulusArc.circleChart a b`: the map
  `(x₀, x₁) ↦ (x₀ / (1 + x₀), exp (i (a x₁ + b)))` from the half-plane to the annulus.
* `Skein.AnnulusArc.isOrientedHalfDisc_circleChart`: for `0 < a < π / 3` it is an
  orientation-preserving chart of the annulus at its boundary.
* `Skein.AnnulusArc.exists_isOrientedHalfDisc_of_lt`: two points of the circle `{0} × Circle`
  whose angles differ by less than `2 π` lie in such a chart, the one with the larger angle
  first.
* `Skein.AnnulusArc.turnPath`, `Skein.AnnulusArc.turnTangle`: the arc
  `t ↦ (t (1 - t), exp (i t))` from the point `(0, 1)` to the point `(0, exp i)`, and the stated
  tangle over it.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.AnnulusArc

open Skein.HalfPlaneBoundary

/-! ### The charts -/

/-- The map `(x₀, x₁) ↦ (x₀ / (1 + x₀), exp (i (a x₁ + b)))` from the half-plane to the annulus
`[0, 1] × Circle`: the chart of the strip at its left edge followed by the covering
`(t, θ) ↦ (t, exp (i θ))` of the annulus by the strip. -/
def circleChart (a b : ℝ) (x : EuclideanHalfSpace 2) : Icc (0 : ℝ) 1 × Circle :=
  Prod.map id Circle.exp (Bigon.leftChart a b x)

/-- The first coordinate of the image of a point under the chart of the annulus. -/
theorem circleChart_fst_coe (a b : ℝ) (x : EuclideanHalfSpace 2) :
    ((circleChart a b x).1 : ℝ) = x.1 0 / (1 + x.1 0) :=
  Bigon.leftChart_fst_coe a b x

/-- The second coordinate of the image of a point under the chart of the annulus. -/
theorem circleChart_snd (a b : ℝ) (x : EuclideanHalfSpace 2) :
    (circleChart a b x).2 = Circle.exp (a * x.1 1 + b) :=
  rfl

/-- The chart of the annulus sends the boundary point `(0, u)` of the half-plane to the point
`(0, exp (i (a u + b)))` of the circle `{0} × Circle`. -/
theorem circleChart_bpt (a b u : ℝ) :
    circleChart a b (bpt u) = ((⊥ : Icc (0 : ℝ) 1), Circle.exp (a * u + b)) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [circleChart_fst_coe, bpt_val_zero]
    simp
  · rw [circleChart_snd, bpt_val_one]

/-- For `0 < a < π / 3` the map `(x₀, x₁) ↦ (x₀ / (1 + x₀), exp (i (a x₁ + b)))` is an
orientation-preserving chart of the closed annulus at its boundary circle `{0} × Circle`: on the
standard half-disc, where `|x₁| ≤ 3`, the angle `a x₁ + b` runs over an interval shorter than
`2 π`. -/
theorem isOrientedHalfDisc_circleChart {a : ℝ} (ha : 0 < a) (ha' : 6 * a < 2 * Real.pi)
    (b : ℝ) :
    IsOrientedHalfDisc ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation)
      (circleChart a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := Bigon.isOrientedHalfDisc_leftChart ha b
  have hexp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  have hmap : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) Circle.exp) :=
    contMDiff_id.prodMap hexp
  refine ⟨hmap.comp h1, fun x => ?_, ?_, fun x => ?_⟩
  · have hg : ((Manifold.Orientation.icc 0 1).prod Manifold3.realLine).PreservesAt
        ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation)
        (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) Circle.exp) (Bigon.leftChart a b x) :=
      Manifold.Orientation.PreservesAt.prodMap
        ((Manifold.Orientation.icc 0 1).preservesAt_id _) (Surface.preserves_circleExp _)
        mdifferentiableAt_id ((hexp.mdifferentiable (by simp)) _)
    exact Manifold.Orientation.PreservesAt.comp hg (h2 x) ((hmap.mdifferentiable (by simp)) _)
      ((h1.mdifferentiable (by simp)) _)
  · intro x hx y hy h
    have h0 : x.1 0 / (1 + x.1 0) = y.1 0 / (1 + y.1 0) := by
      rw [← circleChart_fst_coe a b x, ← circleChart_fst_coe a b y, h]
    have hposx : 0 < 1 + x.1 0 := by have := x.2; linarith
    have hposy : 0 < 1 + y.1 0 := by have := y.2; linarith
    have h0' : x.1 0 = y.1 0 := by
      rw [div_eq_div_iff hposx.ne' hposy.ne'] at h0
      linarith
    have he : Circle.exp (a * x.1 1 + b) = Circle.exp (a * y.1 1 + b) := congrArg Prod.snd h
    have hx1 := abs_le.1 (hx 1)
    have hy1 := abs_le.1 (hy 1)
    have hinj := Circle.exp_injOn_Icc (a := b - 3 * a) (b := b + 3 * a) (by linarith)
    have h1' : a * x.1 1 + b = a * y.1 1 + b :=
      hinj ⟨by nlinarith [hx1.1], by nlinarith [hx1.2]⟩ ⟨by nlinarith [hy1.1], by nlinarith [hy1.2]⟩
        he
    have h1'' : x.1 1 = y.1 1 := mul_left_cancel₀ ha.ne' (add_right_cancel h1')
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0'
    · exact h1''
  · have hpos : 0 < 1 + x.1 0 := by have := x.2; linarith
    rw [mem_boundary_iff, circleChart_fst_coe]
    constructor
    · rintro (h | h)
      · rcases div_eq_zero_iff.1 h with h | h
        · exact h
        · exact absurd h hpos.ne'
      · rw [div_eq_one_iff_eq hpos.ne'] at h
        linarith
    · intro h
      left
      rw [h]
      simp

/-- Two points of the boundary circle `{0} × Circle` of the closed annulus whose angles `t < s`
differ by less than `2 π` lie in one orientation-preserving chart of the annulus at its
boundary: the chart sends the boundary point `(0, 3)` of the standard half-disc to the point of
the angle `s`, and the boundary point `(0, -3)` to the point of the angle `t`. -/
theorem exists_isOrientedHalfDisc_of_lt {s t : ℝ} (h1 : t < s) (h2 : s < t + 2 * Real.pi) :
    ∃ ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × Circle,
      IsOrientedHalfDisc ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) ψ ∧
        ψ (bpt 3) = ((⊥ : Icc (0 : ℝ) 1), Circle.exp s) ∧
        ψ (bpt (-3)) = ((⊥ : Icc (0 : ℝ) 1), Circle.exp t) := by
  refine ⟨circleChart ((s - t) / 6) ((s + t) / 2),
    isOrientedHalfDisc_circleChart (by linarith) (by linarith) _, ?_, ?_⟩
  · rw [circleChart_bpt]
    congr 2
    ring
  · rw [circleChart_bpt]
    congr 2
    ring

/-- Of two different points of the unit circle, the first one has an angle `s` and the second
one an angle `t` with `t < s < t + 2 π`. -/
theorem exists_angles_of_ne {v w : Circle} (h : v ≠ w) :
    ∃ s t : ℝ, t < s ∧ s < t + 2 * Real.pi ∧ Circle.exp s = v ∧ Circle.exp t = w := by
  have hv := Complex.arg_mem_Ioc (v : ℂ)
  have hw := Complex.arg_mem_Ioc (w : ℂ)
  rcases lt_trichotomy (Complex.arg (w : ℂ)) (Complex.arg (v : ℂ)) with hlt | heq | hgt
  · exact ⟨Complex.arg (v : ℂ), Complex.arg (w : ℂ), hlt, by linarith [hv.2, hw.1],
      Circle.exp_arg v, Circle.exp_arg w⟩
  · exact absurd ((Circle.exp_arg v).symm.trans ((congrArg Circle.exp heq.symm).trans
      (Circle.exp_arg w))) h
  · refine ⟨Complex.arg (v : ℂ) + 2 * Real.pi, Complex.arg (w : ℂ), by linarith [hv.1, hw.2],
      by linarith, ?_, Circle.exp_arg w⟩
    rw [Circle.exp_add_two_pi]
    exact Circle.exp_arg v

/-! ### An arc with both ends on the circle `{0} × Circle` -/

/-- The arc `t ↦ (t (1 - t), exp (i t))` of the annulus `[0, 1] × Circle`, which for
`t ∈ [0, 1]` runs from the point `(0, 1)` of the boundary circle `{0} × Circle` through the
interior of the annulus to the point `(0, exp i)` of the same circle.  Outside `[0, 1]` the
first coordinate is projected to `[0, 1]`. -/
def turnPath (t : ℝ) : Icc (0 : ℝ) 1 × Circle :=
  (projIcc 0 1 zero_le_one (t * (1 - t)), Circle.exp t)

/-- For `t ∈ [0, 1]` the number `t (1 - t)` lies in `[0, 1]`. -/
theorem mul_one_sub_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t * (1 - t) ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ht.1 (by linarith [ht.2]), by nlinarith [ht.1, ht.2]⟩

/-- The first coordinate of the arc at time `t ∈ [0, 1]` is `t (1 - t)`. -/
theorem turnPath_fst_coe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((turnPath t).1 : ℝ) = t * (1 - t) :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (mul_one_sub_mem_Icc ht))

/-- The arc starts at the point `(0, 1)` of the circle `{0} × Circle`. -/
theorem turnPath_zero : turnPath 0 = ((⊥ : Icc (0 : ℝ) 1), (1 : Circle)) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [turnPath_fst_coe (left_mem_Icc.2 zero_le_one)]
    simp
  · exact Circle.exp_zero

/-- The arc ends at the point `(0, exp i)` of the circle `{0} × Circle`. -/
theorem turnPath_one : turnPath 1 = ((⊥ : Icc (0 : ℝ) 1), Circle.exp 1) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [turnPath_fst_coe (right_mem_Icc.2 zero_le_one)]
  simp

/-- The arc is smooth on `[0, 1]`. -/
theorem contMDiffOn_turnPath :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞ turnPath (Icc 0 1) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => t * (1 - t)) (Icc 0 1) :=
    (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => t * (1 - t)).contMDiff.contMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞
      (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (t * (1 - t))) (Icc 0 1) :=
    contMDiffOn_projIcc.comp h1 fun t ht => mul_one_sub_mem_Icc ht
  have h3 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  exact h2.prodMk h3.contMDiffOn

/-- The arc has nonzero velocity on `[0, 1]`: the imaginary part of its second coordinate is
`sin t`, whose derivative `cos t` is positive there. -/
theorem mfderivWithin_turnPath_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) turnPath (Icc 0 1) t ≠ 0 := by
  have hπ : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Icc (0 : ℝ) 1 × Circle => (p.2 : ℂ).im) :=
    Complex.imCLM.contDiff.contMDiff.comp (Manifold.contMDiff_circle_coe.comp contMDiff_snd)
  have hpi := Real.pi_gt_three
  refine Manifold.mfderivWithin_ne_zero_of_comp (c := Real.cos t)
    ((hπ.mdifferentiable (by simp)) _)
    ((contMDiffOn_turnPath.mdifferentiableOn (by simp)) t ht)
    (uniqueDiffOn_Icc zero_lt_one t ht) ?_
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have hfun : (fun p : Icc (0 : ℝ) 1 × Circle => (p.2 : ℂ).im) ∘ turnPath = Real.sin := by
    funext s
    change ((Circle.exp s : Circle) : ℂ).im = Real.sin s
    rw [Circle.coe_exp]
    exact Complex.exp_ofReal_mul_I_im s
  rw [hfun]
  exact (Real.hasDerivAt_sin t).hasDerivWithinAt

/-- The arc is injective on `[0, 1]`, an interval shorter than `2 π`. -/
theorem injOn_turnPath : InjOn turnPath (Icc 0 1) := fun _ ht _ ht' h =>
  Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.pi_gt_three]) ht ht'
    (congrArg Prod.snd h)

/-- The two end points `(0, 1)` and `(0, exp i)` of the arc are different: `exp i ≠ 1`. -/
theorem one_ne_exp_one : (1 : Circle) ≠ Circle.exp 1 := fun h =>
  zero_ne_one (Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.pi_gt_three])
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (Circle.exp_zero.trans h))

/-- The arc meets the boundary of the annulus exactly at its two end points. -/
theorem turnPath_mem_boundary_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    turnPath t ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle) ↔ t = 0 ∨ t = 1 := by
  rw [mem_boundary_iff, turnPath_fst_coe ht]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · nlinarith [ht.1, ht.2]
  · rintro (rfl | rfl)
    · left; ring
    · left; ring

/-- The vertical band over the arc `t ↦ (t (1 - t), exp (i t))` of the annulus, with heights
going linearly from `h₀` to `h₁` and half-width `1 / 2`, is a boundary tangle with ends anywhere
on the boundary, as soon as the two heights differ by more than `1`: its two ends lie over the
same boundary circle. -/
theorem isTangleParam_turnPath {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × Circle) × ℝ) :
    IsTangleParam ((𝓡∂ 1).prod (𝓡 1))
      (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle)) c
      (fun _ : Fin 1 => verticalBand turnPath (fun t => h₀ + (h₁ - h₀) * t) (1 / 2)) := by
  refine isTangleParam_verticalArc c contMDiffOn_turnPath
    (fun t ht => mfderivWithin_turnPath_ne_zero ht) (by fun_prop) (by norm_num) injOn_turnPath
    (fun t ht => turnPath_mem_boundary_iff ht) ?_ ?_ ?_
  · exact (turnPath_mem_boundary_iff (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)
  · exact (turnPath_mem_boundary_iff (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)
  · intro _
    have h : h₀ + (h₁ - h₀) * 0 - (h₀ + (h₁ - h₀) * 1) = h₀ - h₁ := by ring
    rw [h]
    linarith

/-- The stated tangle over the arc `t ↦ (t (1 - t), exp (i t))` of the annulus, of half-width
`1 / 2`: it goes from the boundary point `(0, 1)` at the height `h₀`, with the label `ε₀`, to
the boundary point `(0, exp i)` of the same boundary circle at the height `h₁`, with the label
`ε₁`. -/
def turnTangle {L : Type*} (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L) :
    StatedTangle ((𝓡∂ 1).prod (𝓡 1))
      (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle)) L :=
  arcTangle (isTangleParam_turnPath hh _) ε₀ ε₁

section TurnTangle

variable {L : Type*} {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L)

/-- The points of the tangle over the arc: those over a point of the arc, at the time
`t ∈ [0, 1]`, whose height differs from `h₀ + (h₁ - h₀) t` by at most `1 / 2`. -/
theorem mem_turnTangle_bands (q : (Icc (0 : ℝ) 1 × Circle) × ℝ) :
    q ∈ (turnTangle h₀ h₁ hh ε₀ ε₁).1.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, q.1 = turnPath t ∧ |q.2 - (h₀ + (h₁ - h₀) * t)| ≤ 1 / 2 := by
  rw [turnTangle, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  rfl

/-- The tangle over the arc has a point over `(0, 1)` at the height `h₀`. -/
theorem left_mem_turnTangle :
    ((((⊥ : Icc (0 : ℝ) 1), (1 : Circle)), h₀) : (Icc (0 : ℝ) 1 × Circle) × ℝ) ∈
      (turnTangle h₀ h₁ hh ε₀ ε₁).1.1 :=
  (mem_turnTangle_bands hh ε₀ ε₁ _).2
    ⟨0, left_mem_Icc.2 zero_le_one, turnPath_zero.symm, by norm_num⟩

/-- The tangle over the arc has a point over `(0, exp i)` at the height `h₁`. -/
theorem right_mem_turnTangle :
    ((((⊥ : Icc (0 : ℝ) 1), Circle.exp 1), h₁) : (Icc (0 : ℝ) 1 × Circle) × ℝ) ∈
      (turnTangle h₀ h₁ hh ε₀ ε₁).1.1 :=
  (mem_turnTangle_bands hh ε₀ ε₁ _).2
    ⟨1, right_mem_Icc.2 zero_le_one, turnPath_one.symm, by norm_num⟩

end TurnTangle

end Skein.AnnulusArc
