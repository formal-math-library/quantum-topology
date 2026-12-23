/-
A lens in the closed unit disc: two arcs between the same two marked points of the boundary.
-/
import Canon.Lemmas.MarkedSurface.CircleDiagram
import Canon.Lemmas.MarkedSurface.PlanarLocal

/-!
# A lens in the closed unit disc

In the closed unit disc with the marked points `1` and `-1` on its boundary circle, the real
diameter and the circular arc through `1`, `i / 3` and `-1` are two arcs between the two marked
points that meet only there.  Their union, a lens, is a curve diagram with two strands at each of
the two marked points.

In the half-plane chart `x ↦ i (p - x) / (p + x)` of the disc at `p = 1` or `p = -1` the diameter
is the ray from `0` through `i` and the circular arc is the ray from `0` through
`3 p / 5 + 4 i / 5`.

* `MarkedSurface.isCurveDiagram_disc_circleArc`, `MarkedSurface.isIrreducible_disc_circleArc`:
  the circular arc is a curve diagram, and irreducible.
* `MarkedSurface.isCurveDiagram_disc_lens`, `MarkedSurface.isIrreducible_disc_lens`: the lens is
  a curve diagram, and irreducible: its only loop passes through the two marked points.
* `MarkedSurface.transverse_disc_lens`: the diameter and the circular arc are in transverse
  position.
-/

open Topology Metric Complex

namespace MarkedSurface

/-- The real part of `i (p - x) / (p + x)` is `2 (im x re p - re x im p) / |p + x|²`. -/
theorem re_I_mul_sub_div_add (p x : ℂ) :
    (I * (p - x) / (p + x)).re = 2 * (x.im * p.re - x.re * p.im) / normSq (p + x) := by
  rw [mul_div_assoc, I_mul_re, div_im, ← sub_div, ← neg_div]
  congr 1
  simp only [sub_re, add_re, sub_im, add_im]
  ring

section lens

variable {σ : ℝ}

/-- For a real sign `σ` and `x ≠ -σ`, the point `i (σ - x) / (σ + x)` lies on the line through
`0` and `3 σ + 4 i` exactly if `x` lies on the circle `3 |x|² + 8 im x = 3`, the circle through
`1`, `i / 3` and `-1`. -/
theorem four_mul_re_I_mul_sub_div_add_eq_iff (hσ : σ ^ 2 = 1) {x : ℂ} (hx : x ≠ -(σ : ℂ)) :
    4 * (I * ((σ : ℂ) - x) / ((σ : ℂ) + x)).re = 3 * σ * (I * ((σ : ℂ) - x) / ((σ : ℂ) + x)).im ↔
      3 * (x.re ^ 2 + x.im ^ 2) + 8 * x.im = 3 := by
  have hN : normSq ((σ : ℂ) + x) ≠ 0 := fun h =>
    hx (by linear_combination normSq_eq_zero.1 h)
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    norm_num at hσ
  rw [re_I_mul_sub_div_add, im_I_mul_sub_div_add, ← mul_div_assoc, ← mul_div_assoc,
    div_left_inj' hN]
  simp only [ofReal_re, ofReal_im, normSq_ofReal, normSq_apply (z := x)]
  constructor
  · intro h
    have h1 : σ * (3 * (x.re ^ 2 + x.im ^ 2) + 8 * x.im - 3) = 0 := by
      linear_combination h + 3 * σ * hσ
    have h2 := (mul_eq_zero.1 h1).resolve_left hσ0
    linarith
  · intro h
    linear_combination σ * h - 3 * σ * hσ

/-- For a real sign `σ` and `x ≠ -σ` in the closed unit disc, the point `i (σ - x) / (σ + x)`
lies on the ray from `0` through `3 σ / 5 + 4 i / 5` exactly if `x` lies on the circle
`3 |x|² + 8 im x = 3`. -/
theorem I_mul_sub_div_add_mem_ray_three_four_iff (hσ : σ ^ 2 = 1) {x : ℂ} (hxn : ‖x‖ ≤ 1)
    (hx : x ≠ -(σ : ℂ)) :
    (∃ t : ℝ, 0 ≤ t ∧ I * ((σ : ℂ) - x) / ((σ : ℂ) + x) = t * ((σ : ℂ) * 3 / 5 + 4 / 5 * I)) ↔
      3 * (x.re ^ 2 + x.im ^ 2) + 8 * x.im = 3 := by
  have hnσ : ‖(σ : ℂ)‖ = 1 := by
    rw [norm_real, Real.norm_eq_abs]
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp
  rw [← four_mul_re_I_mul_sub_div_add_eq_iff hσ hx]
  have him := im_I_mul_sub_div_add_nonneg hnσ hxn
  constructor
  · rintro ⟨t, -, h⟩
    rw [h]
    simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im, div_ofNat_re,
      div_ofNat_im, re_ofNat, im_ofNat]
    ring
  · intro h
    refine ⟨5 / 4 * (I * ((σ : ℂ) - x) / ((σ : ℂ) + x)).im, by positivity, ?_⟩
    apply Complex.ext
    · simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im, div_ofNat_re,
        div_ofNat_im, re_ofNat, im_ofNat]
      linear_combination (1 / 4 : ℝ) * h
    · simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im, div_ofNat_re,
        div_ofNat_im, re_ofNat, im_ofNat]
      ring

/-- A point of the unit circle on the circle `3 |x|² + 8 im x = 3` is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_mem_circleArc {x : ℂ}
    (hx : 3 * (x.re ^ 2 + x.im ^ 2) + 8 * x.im = 3) (hn : ‖x‖ = 1) : x = 1 ∨ x = -1 := by
  have h1 : x.re ^ 2 + x.im ^ 2 = 1 := by
    have h := Complex.sq_norm x
    rw [hn, normSq_apply] at h
    linarith
  have him : x.im = 0 := by linarith
  have hre : (x.re - 1) * (x.re + 1) = 0 := by
    rw [him] at h1
    linear_combination h1
  rcases mul_eq_zero.1 hre with h | h
  · exact Or.inl (Complex.ext (by simpa using sub_eq_zero.1 h) (by simpa using him))
  · exact Or.inr (Complex.ext (by simpa using eq_neg_of_add_eq_zero_left h) (by simpa using him))

/-- The circle `3 |z|² + 8 im z = 3` of the plane is a line in a planar chart at each of its
points other than `-1`: the chart `z ↦ i (1 - z) / (1 + z)` carries it to the line through `0`
and `3 + 4 i`. -/
theorem planarAt_circleArc {x : ℂ} (hx : 3 * (x.re ^ 2 + x.im ^ 2) + 8 * x.im = 3)
    (hx1 : x ≠ -1) :
    PlanarAt {z : ℂ | 3 * (z.re ^ 2 + z.im ^ 2) + 8 * z.im = 3} x {z | z.im = 0} := by
  have key : ∀ z : ℂ, z ≠ -1 → (3 * (z.re ^ 2 + z.im ^ 2) + 8 * z.im = 3 ↔
      4 * (I * (1 - z) / (1 + z)).re = 3 * (I * (1 - z) / (1 + z)).im) := fun z hz => by
    have h := four_mul_re_I_mul_sub_div_add_eq_iff (σ := 1) (by norm_num) (x := z)
      (by rwa [ofReal_one])
    rw [ofReal_one, mul_one] at h
    exact h.symm
  have hne : (3 / 5 - 4 / 5 * I : ℂ) ≠ 0 := fun h => by
    have h1 := congrArg Complex.re h
    norm_num at h1
  have hxs : x ∈ (moebiusChart 1 one_ne_zero).source :=
    (mem_moebiusChart_source 1 one_ne_zero).2 hx1
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_of_forall (moebiusChart 1 one_ne_zero) hxs isOpen_univ
    (Set.mem_univ _)
    ((Homeomorph.addRight (-(I * (1 - x) / (1 + x)))).trans (Homeomorph.mulLeft₀ _ hne))
    (K := {z : ℂ | 3 * (z.re ^ 2 + z.im ^ 2) + 8 * z.im = 3}) (A := {z : ℂ | z.im = 0})
    fun z hz _ => by
      have hz1 : z ≠ -1 := (mem_moebiusChart_source 1 one_ne_zero).1 hz
      have hx0 := (key x hx1).1 hx
      change 3 * (z.re ^ 2 + z.im ^ 2) + 8 * z.im = 3 ↔
        ((3 / 5 - 4 / 5 * I) * (moebiusChart 1 one_ne_zero z + -(I * (1 - x) / (1 + x)))).im = 0
      rw [key z hz1, moebiusChart_apply]
      simp only [mul_im, sub_re, sub_im, add_re, add_im, neg_re, neg_im, div_ofNat_re,
        div_ofNat_im, re_ofNat, im_ofNat, mul_re, I_re, I_im]
      constructor
      · intro h
        linarith
      · intro h
        linarith
  refine ⟨e, h1, ?_, h3⟩
  rw [h2, moebiusChart_apply]
  change (3 / 5 - 4 / 5 * I) * (I * (1 - x) / (1 + x) + -(I * (1 - x) / (1 + x))) = 0
  rw [add_neg_cancel, mul_zero]

/-- The circular arc of the closed unit disc through `1`, `i / 3` and `-1` is a line in a planar
chart at each of its points off the unit circle. -/
theorem planarAt_disc_circleArc {x : closedBall (0 : ℂ) 1}
    (hx : 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3) (hn : ‖(x : ℂ)‖ < 1) :
    PlanarAt {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3} x {z | z.im = 0} := by
  have hx1 : (x : ℂ) ≠ -1 := fun h => by
    rw [h, norm_neg, norm_one] at hn
    exact lt_irrefl 1 hn
  obtain ⟨e₁, h1, h2, h3⟩ := planarAt_circleArc hx hx1
  rw [image_inter_source_eq_iff] at h3
  obtain ⟨e, he1, he2, he3⟩ := exists_chart_subtype_trans isOpen_ball ball_subset_closedBall
    (p := x) (mem_ball_zero_iff.2 hn) e₁ h1
    (K := {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3}) (A := {z : ℂ | z.im = 0})
    fun y _ hy => h3 y hy
  exact ⟨e, he1, he2.trans h2, he3⟩

/-- At its end point `σ`, for a real sign `σ`, the circular arc of the closed unit disc through
`1`, `i / 3` and `-1` is a ray in a half-plane chart: the ray from `0` through
`3 σ / 5 + 4 i / 5`. -/
theorem halfPlanarAt_disc_circleArc (hσ : σ ^ 2 = 1) {x : closedBall (0 : ℂ) 1}
    (hx : (x : ℂ) = σ) :
    HalfPlanarAt {y : closedBall (0 : ℂ) 1 |
        3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3} x
      (star {(σ : ℂ) * 3 / 5 + 4 / 5 * I}) := by
  have hxn : ‖(x : ℂ)‖ = 1 := by
    rw [hx, norm_real, Real.norm_eq_abs]
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp
  refine exists_halfPlane_chart_disk hxn isOpen_univ (Set.mem_univ _) fun y hy _ => ?_
  rw [hx] at hy ⊢
  change 3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3 ↔
    ∃ u ∈ ({(σ : ℂ) * 3 / 5 + 4 / 5 * I} : Finset ℂ), ∃ t : ℝ, 0 ≤ t ∧ _ = t * u
  simp only [Finset.mem_singleton, exists_eq_left]
  exact (I_mul_sub_div_add_mem_ray_three_four_iff hσ (mem_closedBall_zero_iff.1 y.2) hy).symm

/-- At the point `σ`, for a real sign `σ`, the lens of the closed unit disc between the real
diameter and the circular arc through `1`, `i / 3` and `-1` is a pair of rays in a half-plane
chart: the rays from `0` through `i` and through `3 σ / 5 + 4 i / 5`. -/
theorem halfPlanarAt_disc_lens (hσ : σ ^ 2 = 1) {x : closedBall (0 : ℂ) 1} (hx : (x : ℂ) = σ) :
    HalfPlanarAt ({y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∪ {y : closedBall (0 : ℂ) 1 |
        3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3}) x
      (star {I, (σ : ℂ) * 3 / 5 + 4 / 5 * I}) := by
  have hnσ : ‖(σ : ℂ)‖ = 1 := by
    rw [norm_real, Real.norm_eq_abs]
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp
  have hxn : ‖(x : ℂ)‖ = 1 := by rw [hx, hnσ]
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    norm_num at hσ
  refine exists_halfPlane_chart_disk hxn isOpen_univ (Set.mem_univ _) fun y hy _ => ?_
  rw [hx] at hy ⊢
  change ((y : ℂ).im = 0 ∨ 3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3) ↔
    ∃ u ∈ ({I, (σ : ℂ) * 3 / 5 + 4 / 5 * I} : Finset ℂ), ∃ t : ℝ, 0 ≤ t ∧ _ = t * u
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  rw [I_mul_sub_div_add_mem_ray_iff hnσ (mem_closedBall_zero_iff.1 y.2) hy,
    I_mul_sub_div_add_mem_ray_three_four_iff hσ (mem_closedBall_zero_iff.1 y.2) hy]
  refine or_congr_left ⟨fun h => ⟨(y : ℂ).re / σ, ?_⟩, ?_⟩
  · apply Complex.ext
    · simp [hσ0]
    · simp [h]
  · rintro ⟨s, hs⟩
    rw [hs]
    simp

/-- For a real sign `σ` the point `3 σ / 5 + 4 i / 5` lies on the unit circle. -/
theorem norm_mul_three_div_five_add_four_div_five_mul_I (hσ : σ ^ 2 = 1) :
    ‖(σ : ℂ) * 3 / 5 + 4 / 5 * I‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, normSq_apply]
  simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im, div_ofNat_re,
    div_ofNat_im, re_ofNat, im_ofNat]
  linear_combination (9 / 25 : ℝ) * hσ

variable {M : Set (closedBall (0 : ℂ) 1)}

/-- A real point of the unit circle is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_im_eq_zero_of_norm_eq_one {x : ℂ} (him : x.im = 0) (hn : ‖x‖ = 1) :
    x = 1 ∨ x = -1 := by
  have h1 : x.re ^ 2 + x.im ^ 2 = 1 := by
    have h := Complex.sq_norm x
    rw [hn, normSq_apply] at h
    linarith
  have hre : (x.re - 1) * (x.re + 1) = 0 := by
    rw [him] at h1
    linear_combination h1
  rcases mul_eq_zero.1 hre with h | h
  · exact Or.inl (Complex.ext (by simpa using sub_eq_zero.1 h) (by simpa using him))
  · exact Or.inr (Complex.ext (by simpa using eq_neg_of_add_eq_zero_left h) (by simpa using him))

/-- The circular arc of the closed unit disc through `1`, `i / 3` and `-1` is a curve diagram, if
all marked points lie on the unit circle and `1` and `-1` are marked: an arc between two marked
points of the boundary. -/
theorem isCurveDiagram_disc_circleArc (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    IsCurveDiagram M {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3} := by
  have hcpt : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).isCompact, fun x hx hxM => ?_,
    fun x hx hxM => ?_,
    ((Set.toFinite ({1, -1} : Set ℂ)).preimage Subtype.val_injective.injOn).subset
      fun x hx => eq_one_or_eq_neg_one_of_mem_circleArc hx.1 (hM x hx.2)⟩
  · refine Or.inl (planarAt_disc_circleArc hx
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun hn => hxM ?_))
    exact h1 x (eq_one_or_eq_neg_one_of_mem_circleArc hx hn)
  · rcases eq_one_or_eq_neg_one_of_mem_circleArc hx (hM x hxM) with h | h
    · refine ⟨{((1 : ℝ) : ℂ) * 3 / 5 + 4 / 5 * I}, Finset.singleton_nonempty _, ?_,
        Or.inr ⟨?_, halfPlanarAt_disc_circleArc (σ := 1) (by norm_num) (by rw [h, ofReal_one])⟩⟩
      · intro u hu
        rw [Finset.mem_singleton.1 hu]
        exact norm_mul_three_div_five_add_four_div_five_mul_I (by norm_num)
      · intro u hu
        rw [Finset.mem_singleton.1 hu]
        norm_num
    · refine ⟨{((-1 : ℝ) : ℂ) * 3 / 5 + 4 / 5 * I}, Finset.singleton_nonempty _, ?_,
        Or.inr ⟨?_, halfPlanarAt_disc_circleArc (σ := -1) (by norm_num)
          (by rw [h, ofReal_neg, ofReal_one])⟩⟩
      · intro u hu
        rw [Finset.mem_singleton.1 hu]
        exact norm_mul_three_div_five_add_four_div_five_mul_I (by norm_num)
      · intro u hu
        rw [Finset.mem_singleton.1 hu]
        norm_num

/-- The circular arc of the closed unit disc through `1`, `i / 3` and `-1` is an irreducible
diagram, if all marked points lie on the unit circle and `1` and `-1` are marked: a simple arc,
on which the real part is injective. -/
theorem isIrreducible_disc_circleArc (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    IsIrreducible M {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3} := by
  have hK := isCurveDiagram_disc_circleArc hM h1
  refine isIrreducible_of_disjoint_of_injOn hK (Set.union_empty _).symm
    (isClosed_eq (by fun_prop) continuous_const) isClosed_empty (Set.disjoint_empty _)
    (fun x hx hxM => ?_) (φ := fun y => (y : ℂ).re) (Continuous.continuousOn (by fun_prop))
    fun x hx y hy hxy => ?_
  · refine planarAt_disc_circleArc hx
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun hn => hxM ?_)
    exact h1 x (eq_one_or_eq_neg_one_of_mem_circleArc hx hn)
  · have hx' : 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3 := hx
    have hy' : 3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3 := hy
    have hre : (x : ℂ).re = (y : ℂ).re := hxy
    have him : ∀ z : closedBall (0 : ℂ) 1, -1 ≤ (z : ℂ).im := fun z =>
      (abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 z.2))).1
    have hprod : ((x : ℂ).im - (y : ℂ).im) * (3 * ((x : ℂ).im + (y : ℂ).im) + 8) = 0 := by
      rw [hre] at hx'
      linear_combination hx' - hy'
    have h2 : 3 * ((x : ℂ).im + (y : ℂ).im) + 8 ≠ 0 := by
      have := him x
      have := him y
      linarith
    exact Subtype.ext (Complex.ext hre (sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_right h2)))

/-- A common point of the real diameter and the circle `3 |x|² + 8 im x = 3` lies on the unit
circle. -/
theorem norm_eq_one_of_im_eq_zero_of_mem_circleArc {x : ℂ} (h : x.im = 0)
    (h' : 3 * (x.re ^ 2 + x.im ^ 2) + 8 * x.im = 3) : ‖x‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, normSq_apply]
  rw [h] at h' ⊢
  linarith

/-- The lens of the closed unit disc between the real diameter and the circular arc through `1`,
`i / 3` and `-1` is a line in a planar chart at each of its points off the unit circle: such a
point lies on only one of the two arcs. -/
theorem planarAt_disc_lens {x : closedBall (0 : ℂ) 1}
    (hx : x ∈ {y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∪ {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3}) (hn : ‖(x : ℂ)‖ < 1) :
    PlanarAt ({y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∪ {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3}) x {z | z.im = 0} := by
  have hc₁ : IsClosed {y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hc₂ : IsClosed {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3} :=
    isClosed_eq (by fun_prop) continuous_const
  rcases hx with hx | hx
  · have hx₂ : x ∉ {y : closedBall (0 : ℂ) 1 |
        3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3} :=
      fun h => hn.ne (norm_eq_one_of_im_eq_zero_of_mem_circleArc hx h)
    have hline : PlanarAt {y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} x {z | z.im = 0} := by
      rw [← diameter_one]
      exact planarAt_diameter (by simp) ((Set.ext_iff.1 diameter_one x).2 hx) hn
    refine hline.of_inter_eq hc₂.isOpen_compl hx₂ ?_
    rw [Set.union_inter_distrib_right, Set.inter_compl_self, Set.union_empty]
  · have hx₁ : x ∉ {y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} :=
      fun h => hn.ne (norm_eq_one_of_im_eq_zero_of_mem_circleArc h hx)
    refine (planarAt_disc_circleArc hx hn).of_inter_eq hc₁.isOpen_compl hx₁ ?_
    rw [Set.union_inter_distrib_right, Set.inter_compl_self, Set.empty_union]

/-- A point of the lens on the unit circle is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_mem_disc_lens {x : closedBall (0 : ℂ) 1}
    (hx : x ∈ {y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∪ {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3}) (hn : ‖(x : ℂ)‖ = 1) :
    (x : ℂ) = 1 ∨ (x : ℂ) = -1 := by
  rcases hx with hx | hx
  · exact eq_one_or_eq_neg_one_of_im_eq_zero_of_norm_eq_one hx hn
  · exact eq_one_or_eq_neg_one_of_mem_circleArc hx hn

/-- The lens of the closed unit disc between the real diameter and the circular arc through `1`,
`i / 3` and `-1` is a curve diagram, if all marked points lie on the unit circle and `1` and `-1`
are marked: two strands of it end at each of these two marked points. -/
theorem isCurveDiagram_disc_lens (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    IsCurveDiagram M ({y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∪ {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3}) := by
  have hcpt : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hc₁ : IsClosed {y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hc₂ : IsClosed {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3} :=
    isClosed_eq (by fun_prop) continuous_const
  refine ⟨hc₁.isCompact.union hc₂.isCompact, fun x hx hxM => ?_, fun x hx hxM => ?_,
    ((Set.toFinite ({1, -1} : Set ℂ)).preimage Subtype.val_injective.injOn).subset
      fun x hx => eq_one_or_eq_neg_one_of_mem_disc_lens hx.1 (hM x hx.2)⟩
  · exact Or.inl (planarAt_disc_lens hx (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2)
      fun hn => hxM (h1 x (eq_one_or_eq_neg_one_of_mem_disc_lens hx hn))))
  · rcases eq_one_or_eq_neg_one_of_mem_disc_lens hx (hM x hxM) with h | h
    · refine ⟨{I, ((1 : ℝ) : ℂ) * 3 / 5 + 4 / 5 * I}, Finset.insert_nonempty _ _, ?_,
        Or.inr ⟨?_, halfPlanarAt_disc_lens (σ := 1) (by norm_num) (by rw [h, ofReal_one])⟩⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact norm_I
        · rw [Finset.mem_singleton.1 hu]
          exact norm_mul_three_div_five_add_four_div_five_mul_I (by norm_num)
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · simp
        · rw [Finset.mem_singleton.1 hu]
          norm_num
    · refine ⟨{I, ((-1 : ℝ) : ℂ) * 3 / 5 + 4 / 5 * I}, Finset.insert_nonempty _ _, ?_,
        Or.inr ⟨?_, halfPlanarAt_disc_lens (σ := -1) (by norm_num)
          (by rw [h, ofReal_neg, ofReal_one])⟩⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact norm_I
        · rw [Finset.mem_singleton.1 hu]
          exact norm_mul_three_div_five_add_four_div_five_mul_I (by norm_num)
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · simp
        · rw [Finset.mem_singleton.1 hu]
          norm_num

/-- The real diameter of the closed unit disc and the circular arc through `1`, `i / 3` and `-1`
are in transverse position if all marked points lie on the unit circle and `1` and `-1` are
marked: they meet only in these two marked points. -/
theorem transverse_disc_lens (h1 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    Transverse M {y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3} := by
  have hcommon : ∀ x ∈ {y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∩ {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3},
      (x : ℂ).im = 0 ∧ ((x : ℂ).re = 1 ∨ (x : ℂ).re = -1) := by
    rintro x ⟨h, h'⟩
    have h0 : (x : ℂ).im = 0 := h
    have h2 : 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3 := h'
    rw [h0] at h2
    have hre : ((x : ℂ).re - 1) * ((x : ℂ).re + 1) = 0 := by linear_combination (1 / 3 : ℝ) * h2
    refine ⟨h0, ?_⟩
    rcases mul_eq_zero.1 hre with h3 | h3
    · exact Or.inl (sub_eq_zero.1 h3)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h3)
  refine ⟨fun x hx hxM => ?_, fun x hx _ => ?_⟩
  · obtain ⟨him, hre⟩ := hcommon x hx
    refine absurd (h1 x ?_) hxM
    rcases hre with h | h
    · exact Or.inl (Complex.ext (by simpa using h) (by simpa using him))
    · exact Or.inr (Complex.ext (by simpa using h) (by simpa using him))
  · obtain ⟨him, hre⟩ := hcommon x hx
    refine ⟨{y : closedBall (0 : ℂ) 1 | 0 < (x : ℂ).re * (y : ℂ).re}, ?_, ?_⟩
    · refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
      change 0 < (x : ℂ).re * (x : ℂ).re
      rcases hre with h | h <;> rw [h] <;> norm_num
    · refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hx, ?_⟩, fun y hy => ?_⟩
      · change 0 < (x : ℂ).re * (x : ℂ).re
        rcases hre with h | h <;> rw [h] <;> norm_num
      · obtain ⟨him', hre'⟩ := hcommon y hy.1
        have hpos : 0 < (x : ℂ).re * (y : ℂ).re := hy.2
        apply Subtype.ext
        apply Complex.ext
        · rcases hre with h | h <;> rcases hre' with h' | h' <;> rw [h, h'] at hpos ⊢ <;>
            norm_num at hpos
        · rw [him, him']

/-- For a real sign `σ`, a continuous real function on the lens without the point `-σ` that is
injective there: in the half-plane chart `w = i (σ - x) / (σ + x)` the lens is a pair of rays
from `0`, and `3 σ re w - im w` is `-t` at the point `t i` of the first ray and `t` at the point
`t (3 σ / 5 + 4 i / 5)` of the second. -/
theorem exists_continuousOn_injOn_disc_lens (hσ : σ ^ 2 = 1) :
    ∃ φ : closedBall (0 : ℂ) 1 → ℝ,
      ContinuousOn φ (({y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∪ {y : closedBall (0 : ℂ) 1 |
        3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3}) \
          {y : closedBall (0 : ℂ) 1 | (y : ℂ) = -(σ : ℂ)}) ∧
      Set.InjOn φ (({y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∪ {y : closedBall (0 : ℂ) 1 |
        3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3}) \
          {y : closedBall (0 : ℂ) 1 | (y : ℂ) = -(σ : ℂ)}) := by
  have hnσ : ‖(σ : ℂ)‖ = 1 := by
    rw [norm_real, Real.norm_eq_abs]
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    norm_num at hσ
  have hc : ContinuousOn (fun x : closedBall (0 : ℂ) 1 => I * ((σ : ℂ) - x) / ((σ : ℂ) + x))
      {y : closedBall (0 : ℂ) 1 | (y : ℂ) ≠ -(σ : ℂ)} :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx h => hx (by linear_combination h)
  -- the value of the function on each of the two arcs
  have hval : ∀ x ∈ ({y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∪ {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3}) \
        {y : closedBall (0 : ℂ) 1 | (y : ℂ) = -(σ : ℂ)},
      ∃ t : ℝ, 0 ≤ t ∧
        ((I * ((σ : ℂ) - x) / ((σ : ℂ) + x) = t * I ∧
          3 * σ * (I * ((σ : ℂ) - x) / ((σ : ℂ) + x)).re -
            (I * ((σ : ℂ) - x) / ((σ : ℂ) + x)).im = -t) ∨
        (I * ((σ : ℂ) - x) / ((σ : ℂ) + x) = t * ((σ : ℂ) * 3 / 5 + 4 / 5 * I) ∧
          3 * σ * (I * ((σ : ℂ) - x) / ((σ : ℂ) + x)).re -
            (I * ((σ : ℂ) - x) / ((σ : ℂ) + x)).im = t)) := by
    rintro x ⟨hx | hx, hxσ⟩
    · have hs : ∃ s : ℝ, (x : ℂ) = s * (σ : ℂ) := by
        refine ⟨(x : ℂ).re / σ, ?_⟩
        have him : (x : ℂ).im = 0 := hx
        apply Complex.ext
        · simp [hσ0]
        · simp [him]
      obtain ⟨t, ht, h⟩ := (I_mul_sub_div_add_mem_ray_iff hnσ (mem_closedBall_zero_iff.1 x.2)
        hxσ).2 hs
      refine ⟨t, ht, Or.inl ⟨h, ?_⟩⟩
      rw [h]
      simp
    · obtain ⟨t, ht, h⟩ := (I_mul_sub_div_add_mem_ray_three_four_iff hσ
        (mem_closedBall_zero_iff.1 x.2) hxσ).2 hx
      refine ⟨t, ht, Or.inr ⟨h, ?_⟩⟩
      rw [h]
      simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im, div_ofNat_re,
        div_ofNat_im, re_ofNat, im_ofNat]
      linear_combination (9 / 5 * t : ℝ) * hσ
  refine ⟨fun x => 3 * σ * (I * ((σ : ℂ) - x) / ((σ : ℂ) + x)).re -
    (I * ((σ : ℂ) - x) / ((σ : ℂ) + x)).im, ?_, ?_⟩
  · exact (((continuous_const.mul continuous_re).comp_continuousOn hc).sub
      (continuous_im.comp_continuousOn hc)).mono fun x hx => hx.2
  · intro x hx y hy hxy
    have hxy' : 3 * σ * (I * ((σ : ℂ) - x) / ((σ : ℂ) + x)).re -
        (I * ((σ : ℂ) - x) / ((σ : ℂ) + x)).im =
      3 * σ * (I * ((σ : ℂ) - y) / ((σ : ℂ) + y)).re -
        (I * ((σ : ℂ) - y) / ((σ : ℂ) + y)).im := hxy
    have hw : I * ((σ : ℂ) - x) / ((σ : ℂ) + x) = I * ((σ : ℂ) - y) / ((σ : ℂ) + y) := by
      obtain ⟨t, ht, h | h⟩ := hval x hx <;> obtain ⟨t', ht', h' | h'⟩ := hval y hy
      · have : t = t' := by linarith [h.2, h'.2]
        rw [h.1, h'.1, this]
      · have h0 : t = 0 := by linarith [h.2, h'.2]
        have h0' : t' = 0 := by linarith [h.2, h'.2]
        rw [h.1, h'.1, h0, h0']
        simp
      · have h0 : t = 0 := by linarith [h.2, h'.2]
        have h0' : t' = 0 := by linarith [h.2, h'.2]
        rw [h.1, h'.1, h0, h0']
        simp
      · have : t = t' := by linarith [h.2, h'.2]
        rw [h.1, h'.1, this]
    exact (diskHalfChart (σ : ℂ) hnσ).injOn hx.2 hy.2 (Subtype.ext hw)

/-- The boundary circle of a closed disc that lies on the lens passes through both marked points
`1` and `-1`: the lens without one of these points carries an injective continuous real
function, and a circle carries none. -/
theorem IsDisk.mem_of_subset_disc_lens (hσ : σ ^ 2 = 1) {B C : Set (closedBall (0 : ℂ) 1)}
    (h : IsDisk B C)
    (hC : C ⊆ {y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∪ {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3})
    {x : closedBall (0 : ℂ) 1} (hx : (x : ℂ) = σ) : x ∈ C := by
  by_contra hxC
  obtain ⟨f, hf, -, rfl⟩ := h
  obtain ⟨φ, hφ, hinj⟩ := exists_continuousOn_injOn_disc_lens (σ := -σ) (by rw [neg_sq]; exact hσ)
  refine not_image_unit_circle_subset_of_injOn hf.continuous hf.injective hφ hinj fun y hy =>
    ⟨hC hy, fun hy' => hxC ?_⟩
  have hyx : y = x := by
    apply Subtype.ext
    have hy'' : (y : ℂ) = -((-σ : ℝ) : ℂ) := hy'
    rw [hy'', hx]
    push_cast
    ring
  rw [← hyx]
  exact hy

/-- The lens of the closed unit disc between the real diameter and the circular arc through `1`,
`i / 3` and `-1` is an irreducible diagram, if all marked points lie on the unit circle and `1`
and `-1` are marked: it has no crossing, and its only loop passes through the two marked
points, so that none of the relations (U), (P), (M) applies. -/
theorem isIrreducible_disc_lens (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    IsIrreducible M ({y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∪ {y : closedBall (0 : ℂ) 1 |
      3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3}) := by
  have hone : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hneg : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hne : (⟨1, hone⟩ : closedBall (0 : ℂ) 1) ≠ ⟨-1, hneg⟩ := fun h => by
    have h2 : (1 : ℂ) = -1 := congrArg Subtype.val h
    norm_num at h2
  have hM₁ : (⟨1, hone⟩ : closedBall (0 : ℂ) 1) ∈ M := h1 _ (Or.inl rfl)
  have hM₂ : (⟨-1, hneg⟩ : closedBall (0 : ℂ) 1) ∈ M := h1 _ (Or.inr rfl)
  -- a loop of the lens passes through `1` and `-1`
  have key : ∀ B C K' : Set (closedBall (0 : ℂ) 1), IsDisk B C →
      ({y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∪ {y : closedBall (0 : ℂ) 1 |
        3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3}) = K' ∪ C →
      (⟨1, hone⟩ : closedBall (0 : ℂ) 1) ∈ C ∧ (⟨-1, hneg⟩ : closedBall (0 : ℂ) 1) ∈ C := by
    intro B C K' hD hK
    have hC : C ⊆ {y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} ∪ {y : closedBall (0 : ℂ) 1 |
        3 * ((y : ℂ).re ^ 2 + (y : ℂ).im ^ 2) + 8 * (y : ℂ).im = 3} :=
      hK ▸ Set.subset_union_right
    exact ⟨hD.mem_of_subset_disc_lens (σ := 1) (by norm_num) hC (by rw [ofReal_one]),
      hD.mem_of_subset_disc_lens (σ := -1) (by norm_num) hC (by rw [ofReal_neg, ofReal_one])⟩
  have hCB : ∀ B C : Set (closedBall (0 : ℂ) 1), IsDisk B C → C ⊆ B := by
    rintro B C ⟨f, -, rfl, rfl⟩
    exact Set.image_subset_range _ _
  refine ⟨isCurveDiagram_disc_lens hM h1, fun x hx hxM => ?_, ?_, ?_, ?_⟩
  · exact planarAt_disc_lens hx (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2)
      fun hn => hxM (h1 x (eq_one_or_eq_neg_one_of_mem_disc_lens hx hn)))
  · rintro K' ⟨B, C, hD, hK, -, hBM, -⟩
    have h := (key B C K' hD hK).1
    exact Set.eq_empty_iff_forall_notMem.1 hBM _ ⟨hCB B C hD h, hM₁⟩
  · rintro K' p ⟨B, C, hD, hK, -, hBM, hpC⟩
    have h := (key B C K' hD hK).1
    have hp : (⟨1, hone⟩ : closedBall (0 : ℂ) 1) ∈ ({p} : Set (closedBall (0 : ℂ) 1)) :=
      hBM ▸ ⟨hCB B C hD h, hM₁⟩
    exact Set.eq_empty_iff_forall_notMem.1 hpC _ ⟨hp, h⟩
  · rintro ⟨B, C, K', p, hD, -, hK, -, hBM, -⟩
    obtain ⟨h, h'⟩ := key B C K' hD hK
    have hp : (⟨1, hone⟩ : closedBall (0 : ℂ) 1) ∈ ({p} : Set (closedBall (0 : ℂ) 1)) :=
      hBM ▸ ⟨hCB B C hD h, hM₁⟩
    have hp' : (⟨-1, hneg⟩ : closedBall (0 : ℂ) 1) ∈ ({p} : Set (closedBall (0 : ℂ) 1)) :=
      hBM ▸ ⟨hCB B C hD h', hM₂⟩
    exact hne ((Set.mem_singleton_iff.1 hp).trans (Set.mem_singleton_iff.1 hp').symm)

end lens

end MarkedSurface
