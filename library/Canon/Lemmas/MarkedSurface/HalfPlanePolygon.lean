/-
Regular polygons of the plane and their images in the closed half-plane.
-/
import Canon.Lemmas.MarkedSurface.HalfPlanePLink
import Canon.Skein.GeneralizedMarkedSurfacePLink
import Canon.Skein.RegularPolygon
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regular polygons and the closed half-plane

Facts about the vertices and the edges of the regular polygons `Skein.regularPolygon n`, and the
map `Manifold.HalfPlane.expPlane : x + i y ↦ (exp x, y)` of the plane onto the open half-plane,
for tests about polygons in generalized marked surfaces.
-/

open Set
open scoped Manifold ContDiff Real

namespace Skein

/-- The vertices of the regular polygons are the points `exp (i θ)` with `θ = 2 π k / n`. -/
theorem regularPolygonVertex_eq (n k : ℕ) :
    regularPolygonVertex n k = Complex.exp ((2 * π * k / n : ℝ) * Complex.I) := by
  unfold regularPolygonVertex
  congr 1
  push_cast
  ring

/-- The vertices of the regular polygons lie on the unit circle. -/
theorem norm_regularPolygonVertex (n k : ℕ) : ‖regularPolygonVertex n k‖ = 1 := by
  rw [regularPolygonVertex_eq, Complex.norm_exp_ofReal_mul_I]

/-- Two consecutive vertices of a regular polygon with at least two vertices are different. -/
theorem regularPolygonVertex_ne_succ {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    regularPolygonVertex n k ≠ regularPolygonVertex n (k + 1) := by
  intro h
  unfold regularPolygonVertex at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpi : (2 * (π : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h1 : (k : ℂ) = (k + 1 : ℂ) + m * n := by
    have h2 : 2 * (π : ℂ) * Complex.I * k / n =
        2 * (π : ℂ) * Complex.I * ((k + 1 : ℂ) + m * n) / n := by
      rw [hm]
      push_cast
      field_simp
    have h3 := mul_left_cancel₀ hpi (by
      have := congrArg (· * (n : ℂ)) h2
      simp only [div_mul_cancel₀ _ hn0] at this
      simpa [mul_assoc] using this : 2 * (π : ℂ) * Complex.I * (k : ℂ) =
        2 * (π : ℂ) * Complex.I * ((k + 1 : ℂ) + m * n))
    exact h3
  have h4 : (m : ℤ) * n = -1 := by
    have h5 : ((m * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
      push_cast
      linear_combination -h1
    exact_mod_cast h5
  have h6 : (n : ℤ) ∣ 1 := ⟨-m, by linarith⟩
  have h7 := Int.le_of_dvd one_pos h6
  omega

/-- The edge of number `k` starts at the vertex of number `k`. -/
theorem regularPolygonEdge_bot (n k : ℕ) :
    regularPolygonEdge n k ⊥ = regularPolygonVertex n k := by
  simp [regularPolygonEdge]

/-- The points of an edge other than its two ends lie inside the unit circle, so they are not
vertices. -/
theorem norm_regularPolygonEdge_lt {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {t : Icc (0 : ℝ) 1}
    (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) : ‖regularPolygonEdge n k t‖ < 1 := by
  unfold regularPolygonEdge
  rw [AffineMap.lineMap_apply_module]
  exact norm_combo_lt_of_ne (norm_regularPolygonVertex n k).le
    (norm_regularPolygonVertex n (k + 1)).le (regularPolygonVertex_ne_succ hn k)
    (by linarith) h0 (by ring)

/-- A point of an edge other than its two ends is not a vertex. -/
theorem regularPolygonEdge_ne_vertex {n : ℕ} (hn : 2 ≤ n) (k j : ℕ) {t : Icc (0 : ℝ) 1}
    (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    regularPolygonEdge n k t ≠ regularPolygonVertex n j := fun h => by
  have h2 := norm_regularPolygonEdge_lt hn k h0 h1
  rw [h, norm_regularPolygonVertex] at h2
  exact lt_irrefl _ h2

/-- An edge of a regular polygon with at least two vertices is run through injectively. -/
theorem injective_regularPolygonEdge {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Function.Injective (regularPolygonEdge n k) := fun s t h => by
  unfold regularPolygonEdge at h
  rw [AffineMap.lineMap_eq_lineMap_iff] at h
  exact Subtype.ext (h.resolve_left (regularPolygonVertex_ne_succ hn k))

/-- The vertex of number `n` of the regular `n`-gon is its vertex of number `0`. -/
theorem regularPolygonVertex_self {n : ℕ} (hn : n ≠ 0) :
    regularPolygonVertex n n = regularPolygonVertex n 0 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold regularPolygonVertex
  rw [mul_div_assoc, div_self hn0, mul_one, Complex.exp_two_pi_mul_I]
  simp

/-- The two ends of the edge of number `k < n` are vertices of the regular `n`-gon, and the edge
lies in the polygon. -/
theorem regularPolygonEdge_mem {n k : ℕ} (hk : k < n) (t : Icc (0 : ℝ) 1) :
    regularPolygonEdge n k t ∈ regularPolygon n := by
  have h0 : regularPolygonVertex n k ∈ regularPolygon n :=
    subset_convexHull ℝ _ ⟨⟨k, hk⟩, rfl⟩
  have h1 : regularPolygonVertex n (k + 1) ∈ regularPolygon n := by
    rcases Nat.lt_or_ge (k + 1) n with h | h
    · exact subset_convexHull ℝ _ ⟨⟨k + 1, h⟩, rfl⟩
    · have hkn : k + 1 = n := by omega
      rw [hkn, regularPolygonVertex_self (by omega)]
      exact subset_convexHull ℝ _ ⟨⟨0, by omega⟩, rfl⟩
  exact (convex_convexHull ℝ _).lineMap_mem h0 h1 t.2

/-- Two consecutive vertices of a regular polygon with at least three vertices are not opposite
points of the unit circle. -/
theorem regularPolygonVertex_succ_ne_neg {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    regularPolygonVertex n (k + 1) ≠ -regularPolygonVertex n k := by
  intro h
  have hneg : -regularPolygonVertex n k =
      Complex.exp (2 * π * Complex.I * k / n + π * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    unfold regularPolygonVertex
    ring
  rw [hneg] at h
  unfold regularPolygonVertex at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpi : (π : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
  have h1 : (π : ℂ) * Complex.I * (2 : ℂ) = (π : ℂ) * Complex.I * (n * (1 + 2 * m)) := by
    have h2 := congrArg (· * (n : ℂ)) hm
    simp only [add_mul, div_mul_cancel₀ _ hn0] at h2
    push_cast at h2
    linear_combination h2
  have h3 : ((2 : ℤ) : ℂ) = ((n * (1 + 2 * m) : ℤ) : ℂ) := by
    push_cast
    exact mul_left_cancel₀ hpi h1
  have h4 : (2 : ℤ) = n * (1 + 2 * m) := by exact_mod_cast h3
  have h5 : (n : ℤ) ∣ 2 := ⟨1 + 2 * m, h4⟩
  have h6 := Int.le_of_dvd two_pos h5
  omega

/-- The vertices of numbers `k` and `k + n` of the regular `n`-gon are the same point. -/
theorem regularPolygonVertex_add_self {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    regularPolygonVertex n (k + n) = regularPolygonVertex n k := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold regularPolygonVertex
  have h : 2 * (π : ℂ) * Complex.I * ((k + n : ℕ) : ℂ) / n =
      2 * π * Complex.I * k / n + 2 * π * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The vertex of number `k` of the regular `n`-gon is its vertex of number `k % n`. -/
theorem regularPolygonVertex_mod {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    regularPolygonVertex n (k % n) = regularPolygonVertex n k := by
  have h : ∀ m j : ℕ, regularPolygonVertex n (j + n * m) = regularPolygonVertex n j := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      rw [Nat.mul_succ, ← Nat.add_assoc, regularPolygonVertex_add_self hn, ih]
  rw [← h (k / n) (k % n), Nat.mod_add_div]

/-- The square of the vertex of number `k` is the vertex of number `2 k`. -/
theorem regularPolygonVertex_sq (n k : ℕ) :
    regularPolygonVertex n k ^ 2 = regularPolygonVertex n (2 * k) := by
  unfold regularPolygonVertex
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- On the line through two points `a`, `b` of the unit circle, the scalar product with `a + b`
is constant. -/
theorem lineMap_inner_eq {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (s : ℝ) :
    (a + b).re * (AffineMap.lineMap a b s : ℂ).re + (a + b).im * (AffineMap.lineMap a b s : ℂ).im =
      1 + (a.re * b.re + a.im * b.im) := by
  have ha' : a.re * a.re + a.im * a.im = 1 := by
    have h := Complex.sq_norm a
    rw [ha, Complex.normSq_apply] at h
    linarith
  have hb' : b.re * b.re + b.im * b.im = 1 := by
    have h := Complex.sq_norm b
    rw [hb, Complex.normSq_apply] at h
    linarith
  rw [AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (1 - s) * ha' + s * hb'

/-- For two points of the unit circle which are not opposite, that constant is positive. -/
theorem one_add_inner_pos {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : b ≠ -a) :
    0 < 1 + (a.re * b.re + a.im * b.im) := by
  have ha' : a.re * a.re + a.im * a.im = 1 := by
    have h := Complex.sq_norm a
    rw [ha, Complex.normSq_apply] at h
    linarith
  have hb' : b.re * b.re + b.im * b.im = 1 := by
    have h := Complex.sq_norm b
    rw [hb, Complex.normSq_apply] at h
    linarith
  have hne : a + b ≠ 0 := fun h => hab (eq_neg_of_add_eq_zero_right h)
  have hpos := Complex.normSq_pos.2 hne
  rw [Complex.normSq_apply] at hpos
  simp only [Complex.add_re, Complex.add_im] at hpos
  nlinarith

/-- The line through two points of the unit circle which are not opposite does not pass through
the origin. -/
theorem lineMap_ne_zero_of_ne_neg {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : b ≠ -a)
    (s : ℝ) : (AffineMap.lineMap a b s : ℂ) ≠ 0 := fun h => by
  have h1 := lineMap_inner_eq ha hb s
  rw [h] at h1
  simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero] at h1
  linarith [one_add_inner_pos ha hb hab]

/-- No two points of the line through two points of the unit circle which are not opposite are
opposite to each other. -/
theorem lineMap_ne_neg_lineMap_of_ne_neg {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : b ≠ -a) (s t : ℝ) :
    (AffineMap.lineMap a b s : ℂ) ≠ -AffineMap.lineMap a b t := fun h => by
  have h1 := lineMap_inner_eq ha hb s
  have h2 := lineMap_inner_eq ha hb t
  rw [h] at h1
  simp only [Complex.neg_re, Complex.neg_im, mul_neg] at h1
  linarith [one_add_inner_pos ha hb hab]

/-- The vertex of number `0` of the regular square is the point `1`. -/
theorem regularPolygonVertex_four_zero : regularPolygonVertex 4 0 = 1 := by
  simp [regularPolygonVertex]

/-- The vertex of number `2` of the regular square is the point `-1`. -/
theorem regularPolygonVertex_four_two : regularPolygonVertex 4 2 = -1 := by
  have h : 2 * (π : ℂ) * Complex.I * ((2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) = π * Complex.I := by
    push_cast
    ring
  rw [regularPolygonVertex, h, Complex.exp_pi_mul_I]

/-- The vertex of number `0` of the regular triangle is the point `1`. -/
theorem regularPolygonVertex_three_zero : regularPolygonVertex 3 0 = 1 := by
  simp [regularPolygonVertex]

/-- The vertex of number `1` of the regular triangle is the point `-1/2 + i √3/2`. -/
theorem regularPolygonVertex_three_one :
    regularPolygonVertex 3 1 = ⟨-1 / 2, √3 / 2⟩ := by
  have h : (2 * π * (1 : ℕ) / (3 : ℕ) : ℝ) = π - π / 3 := by
    push_cast
    ring
  rw [regularPolygonVertex_eq, h]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- The vertex of number `2` of the regular triangle is the point `-1/2 - i √3/2`. -/
theorem regularPolygonVertex_three_two :
    regularPolygonVertex 3 2 = ⟨-1 / 2, -√3 / 2⟩ := by
  have h : (2 * π * (2 : ℕ) / (3 : ℕ) : ℝ) = π / 3 + π := by
    push_cast
    ring
  rw [regularPolygonVertex_eq, h]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_add_pi, Real.sin_pi_div_three]
    ring

/-- The regular triangle contains the square of the points `x + i y` with `|x| ≤ 1/4` and
`|y| ≤ 1/4`. -/
theorem mem_regularPolygon_three {z : ℂ} (hx : |z.re| ≤ 1 / 4) (hy : |z.im| ≤ 1 / 4) :
    z ∈ regularPolygon 3 := by
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have h3' : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h32 : √3 ≤ 2 := by nlinarith
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have hy3 : -(1 / 2) ≤ z.im * √3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ z.im + 1 / 4) h3]
  have hy4 : z.im * √3 ≤ 1 / 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 4 - z.im) h3]
  let w : Fin 3 → ℝ := ![1 / 3 + 2 * z.re / 3, 1 / 3 - z.re / 3 + z.im * √3 / 3,
    1 / 3 - z.re / 3 - z.im * √3 / 3]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · show 0 ≤ 1 / 3 + 2 * z.re / 3
      linarith
    · show 0 ≤ 1 / 3 - z.re / 3 + z.im * √3 / 3
      linarith
    · show 0 ≤ 1 / 3 - z.re / 3 - z.im * √3 / 3
      linarith
  have hw1 : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_three]
    show 1 / 3 + 2 * z.re / 3 + (1 / 3 - z.re / 3 + z.im * √3 / 3) +
      (1 / 3 - z.re / 3 - z.im * √3 / 3) = 1
    ring
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      regularPolygonVertex 3 i ∈ regularPolygon 3 := fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  have h := (convex_convexHull ℝ (Set.range fun k : Fin 3 => regularPolygonVertex 3 k)).sum_mem
    hw0 hw1 hmem
  have hz : ∑ i, w i • regularPolygonVertex 3 i = z := by
    rw [Fin.sum_univ_three]
    show (1 / 3 + 2 * z.re / 3) • regularPolygonVertex 3 ((0 : Fin 3) : ℕ) +
      (1 / 3 - z.re / 3 + z.im * √3 / 3) • regularPolygonVertex 3 ((1 : Fin 3) : ℕ) +
      (1 / 3 - z.re / 3 - z.im * √3 / 3) • regularPolygonVertex 3 ((2 : Fin 3) : ℕ) = z
    rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl,
      show ((2 : Fin 3) : ℕ) = 2 from rfl, regularPolygonVertex_three_zero,
      regularPolygonVertex_three_one, regularPolygonVertex_three_two]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im]
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im]
      linear_combination (z.im / 3) * h3'
  rw [hz] at h
  exact h

/-- The points `1/8` and `-1/8` are interior points of the regular triangle. -/
theorem eighth_mem_interior_regularPolygon_three :
    (1 / 8 : ℂ) ∈ interior (regularPolygon 3) ∧ (-(1 / 8) : ℂ) ∈ interior (regularPolygon 3) := by
  have hopen : IsOpen {z : ℂ | |z.re| < 1 / 4 ∧ |z.im| < 1 / 4} :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hsub : {z : ℂ | |z.re| < 1 / 4 ∧ |z.im| < 1 / 4} ⊆ regularPolygon 3 := fun z hz =>
    mem_regularPolygon_three hz.1.le hz.2.le
  have hint := interior_maximal hsub hopen
  refine ⟨hint ⟨?_, ?_⟩, hint ⟨?_, ?_⟩⟩
  · rw [show ((1 / 8 : ℂ)).re = 1 / 8 by norm_num, abs_of_pos (by norm_num)]
    norm_num
  · rw [show ((1 / 8 : ℂ)).im = 0 by norm_num, abs_zero]
    norm_num
  · rw [show ((-(1 / 8) : ℂ)).re = -(1 / 8) by norm_num, abs_neg, abs_of_pos (by norm_num)]
    norm_num
  · rw [show ((-(1 / 8) : ℂ)).im = 0 by norm_num, abs_zero]
    norm_num

/-- The centre is an interior point of the regular triangle. -/
theorem zero_mem_interior_regularPolygon_three : (0 : ℂ) ∈ interior (regularPolygon 3) := by
  have hopen : IsOpen {z : ℂ | |z.re| < 1 / 4 ∧ |z.im| < 1 / 4} :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hsub : {z : ℂ | |z.re| < 1 / 4 ∧ |z.im| < 1 / 4} ⊆ regularPolygon 3 := fun z hz =>
    mem_regularPolygon_three hz.1.le hz.2.le
  exact interior_maximal hsub hopen ⟨by norm_num, by norm_num⟩

end Skein

namespace Manifold.HalfPlane

/-- The plane path `(exp x, y)` under the point `x + i y`. -/
noncomputable def expPath (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp z.re • EuclideanSpace.single 0 1 + z.im • EuclideanSpace.single 1 1

theorem expPath_apply_zero (z : ℂ) : expPath z 0 = Real.exp z.re := by
  simp [expPath]

theorem expPath_apply_one (z : ℂ) : expPath z 1 = z.im := by
  simp [expPath]

theorem contDiff_expPath : ContDiff ℝ ∞ expPath :=
  ((Real.contDiff_exp.comp Complex.reCLM.contDiff).smul contDiff_const).add
    (Complex.imCLM.contDiff.smul contDiff_const)

/-- The map `x + i y ↦ (exp x, y)` of the plane into the closed half-plane. Its image is the
open half-plane. -/
noncomputable def expPlane (z : ℂ) : EuclideanHalfSpace 2 :=
  ⟨expPath z, by rw [expPath_apply_zero]; exact (Real.exp_pos _).le⟩

theorem val_expPlane (z : ℂ) : (expPlane z).val = expPath z :=
  rfl

/-- No point of the image of `expPlane` is on the boundary line. -/
theorem val_expPlane_zero_pos (z : ℂ) : 0 < (expPlane z).val 0 := by
  rw [val_expPlane, expPath_apply_zero]
  exact Real.exp_pos _

theorem injective_expPlane : Function.Injective expPlane := fun z w h => by
  have h0 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 0) h
  have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h
  simp only [val_expPlane, expPath_apply_zero, expPath_apply_one] at h0 h1
  exact Complex.ext (Real.exp_injective h0) h1

/-- The map `expPlane` is smooth. -/
theorem contMDiff_expPlane : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ expPlane := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_of_model_comp contDiff_expPath.contMDiff.contMDiffOn

/-- The map `(u, y) ↦ log u + i y` of the half-plane into the plane, which undoes `expPlane`. -/
noncomputable def logPlane (p : EuclideanHalfSpace 2) : ℂ :=
  ⟨Real.log (p.val 0), p.val 1⟩

theorem logPlane_expPlane (z : ℂ) : logPlane (expPlane z) = z := by
  apply Complex.ext
  · simp [logPlane, val_expPlane, expPath_apply_zero]
  · simp [logPlane, val_expPlane, expPath_apply_one]

/-- The map `logPlane` is smooth on the open half-plane. -/
theorem contMDiffOn_logPlane :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ logPlane {p | 0 < p.val 0} := by
  have h1 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) =>
      (Real.log (x 0) : ℂ) + (x 1 : ℂ) * Complex.I) {x | 0 < x 0} := by
    have hp0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 0) := contDiff_piLp_apply 2
    have hp1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 1) := contDiff_piLp_apply 2
    refine ContDiffOn.add ?_ ?_
    · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hp0.contDiffOn.log fun x hx => ne_of_gt hx)
    · exact ((Complex.ofRealCLM.contDiff.comp hp1).mul contDiff_const).contDiffOn
  have h2 : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
      ((fun x : EuclideanSpace ℝ (Fin 2) => (Real.log (x 0) : ℂ) + (x 1 : ℂ) * Complex.I) ∘
        (𝓡∂ 2)) {p | 0 < p.val 0} :=
    h1.contMDiffOn.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2)).contMDiffOn fun p hp => hp
  refine h2.congr fun p _ => ?_
  apply Complex.ext <;> simp [logPlane]

/-- The velocity of the image under `expPath` of a curve of the plane. -/
theorem hasDerivAt_expPath_comp {c : ℝ → ℂ} {c' : ℂ} {t : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => expPath (c s))
      ((Real.exp (c t).re * c'.re) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        c'.im • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
  have hre : HasDerivAt (fun s => (c s).re) c'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have him : HasDerivAt (fun s => (c s).im) c'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
  exact (hre.exp.smul_const _).add (him.smul_const _)

/-- The image under `expPath` of a curve of the plane has nonzero velocity wherever the curve
has. -/
theorem deriv_expPath_comp_ne_zero {c : ℝ → ℂ} {c' : ℂ} {t : ℝ} (hc : HasDerivAt c c' t)
    (h0 : c' ≠ 0) : deriv (fun s => expPath (c s)) t ≠ 0 := fun h => by
  rw [(hasDerivAt_expPath_comp hc).deriv] at h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [(Real.exp_pos _).ne'] at h1 h2
  exact h0 (Complex.ext h1 h2)

/-- The image under `expPlane` of a smooth curve of the plane, on the interval `[0, 1]`, is a
smooth map of the interval into the half-plane. -/
theorem contMDiff_expPlane_comp {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ (fun t : Icc (0 : ℝ) 1 => expPlane (c t)) :=
  contMDiff_arc (γ := fun s => expPath (c s)) (fun t _ => (val_expPlane_zero_pos (c t)).le)
    (contDiff_expPath.comp hc)

/-- The image under `expPlane` of a smooth curve of the plane has injective differential at the
points where the velocity of the curve is not zero. -/
theorem injective_mfderiv_expPlane_comp {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (t : Icc (0 : ℝ) 1)
    {c' : ℂ} (h : HasDerivAt c c' t) (h0 : c' ≠ 0) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (fun t : Icc (0 : ℝ) 1 => expPlane (c t)) t) :=
  injective_mfderiv_arc (γ := fun s => expPath (c s)) (fun t _ => (val_expPlane_zero_pos (c t)).le)
    (contDiff_expPath.comp hc) t (deriv_expPath_comp_ne_zero h h0)

/-- The map `z ↦ |z|² z` of the plane is smooth. -/
theorem contDiff_normSq_smul : ContDiff ℝ ∞ fun z : ℂ => (‖z‖ ^ 2) • z :=
  (contDiff_norm_sq ℝ).smul contDiff_id

/-- The map `z ↦ |z|² z` of the plane is injective. -/
theorem injective_normSq_smul : Function.Injective fun z : ℂ => (‖z‖ ^ 2) • z := fun z w h => by
  have h1 : ‖z‖ ^ 3 = ‖w‖ ^ 3 := by
    have := congrArg norm h
    simp only [norm_smul, norm_pow, norm_norm] at this
    linarith [this]
  have h2 : ‖z‖ = ‖w‖ := (pow_left_inj₀ (norm_nonneg z) (norm_nonneg w) (by norm_num)).1 h1
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero] at h2
    exact (norm_eq_zero.1 h2.symm).symm
  · have h' : (‖z‖ ^ 2) • z = (‖w‖ ^ 2) • w := h
    rw [← h2] at h'
    exact smul_right_injective ℂ (pow_ne_zero 2 (norm_ne_zero_iff.2 hz)) h'

/-- The differential of the map `z ↦ |z|² z` of the plane vanishes at the origin. -/
theorem hasFDerivAt_normSq_smul_zero :
    HasFDerivAt (fun z : ℂ => (‖z‖ ^ 2) • z) (0 : ℂ →L[ℝ] ℂ) 0 := by
  have h := (hasStrictFDerivAt_norm_sq (0 : ℂ)).hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))
  refine h.congr_fderiv ?_
  ext v
  simp

/-- The differential of the map `z ↦ expPlane (|z|² z)` vanishes at the origin. -/
theorem mfderiv_expPlane_normSq_smul_zero :
    mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun z : ℂ => expPlane ((‖z‖ ^ 2) • z)) 0 = 0 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => (‖z‖ ^ 2) • z) 0 :=
    hasFDerivAt_normSq_smul_zero.differentiableAt.mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) expPlane ((fun z : ℂ => (‖z‖ ^ 2) • z) 0) :=
    contMDiff_expPlane.contMDiffAt.mdifferentiableAt (by simp)
  have h3 := mfderiv_comp (f := fun z : ℂ => (‖z‖ ^ 2) • z) (g := expPlane) (0 : ℂ) h2 h1
  rw [mfderiv_eq_fderiv, hasFDerivAt_normSq_smul_zero.fderiv] at h3
  rw [show (fun z : ℂ => expPlane ((‖z‖ ^ 2) • z)) = expPlane ∘ fun z : ℂ => (‖z‖ ^ 2) • z from rfl,
    h3]
  exact ContinuousLinearMap.comp_zero _

end Manifold.HalfPlane

namespace Skein.PointedSurface

open Manifold Manifold.HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- The image under `expPlane` of a smooth curve of the plane, on the interval `[0, 1]`, is a
`P`-arc of the half-plane when the curve has nonzero velocity, is injective on the open interval,
sends the open interval off the marked points and its two ends to marked points. -/
theorem isPLink_expPlane_comp {B : Set (EuclideanHalfSpace 2)} (hfin : B.Finite) {c : ℝ → ℂ}
    (hc : ContDiff ℝ ∞ c) {c' : ℝ → ℂ} (hd : ∀ t : Icc (0 : ℝ) 1, HasDerivAt c (c' t) t)
    (hd0 : ∀ t : Icc (0 : ℝ) 1, c' t ≠ 0)
    (hinj : ∀ s t : Icc (0 : ℝ) 1, (0 : ℝ) < s → (s : ℝ) < 1 → (0 : ℝ) < t → (t : ℝ) < 1 →
      c s = c t → s = t)
    (hint : ∀ t : Icc (0 : ℝ) 1, (0 : ℝ) < t → (t : ℝ) < 1 → expPlane (c t) ∉ B)
    (h0 : expPlane (c 0) ∈ B) (h1 : expPlane (c 1) ∈ B) :
    (halfPlane hfin).IsPLink (𝓡∂ 1) fun t : Icc (0 : ℝ) 1 => expPlane (c t) := by
  have hends : ∀ t : Icc (0 : ℝ) 1, t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) →
      expPlane (c t) ∈ B := fun t ht => by
    rw [boundary_Icc] at ht
    rcases ht with rfl | rfl
    · exact h0
    · exact h1
  refine ⟨by simp, contMDiff_expPlane_comp hc,
    fun t => injective_mfderiv_expPlane_comp hc t (hd t) (hd0 t), ?_, fun t ht hm => ?_,
    fun t ht => (mem_marked_halfPlane hfin _).2 (hends t ht)⟩
  · refine Topology.isEmbedding_restrict_of_injOn (contMDiff_expPlane_comp hc).continuous
      (fun s hs t ht hst => ?_) fun x hx u hu hxu => ?_
    · obtain ⟨hs0, hs1⟩ := (mem_interior_Icc_iff s).1 hs
      obtain ⟨ht0, ht1⟩ := (mem_interior_Icc_iff t).1 ht
      exact hinj s t hs0 hs1 ht0 ht1 (injective_expPlane hst)
    · have hx' : x ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by rwa [← (𝓡∂ 1).compl_interior]
      obtain ⟨hu0, hu1⟩ := (mem_interior_Icc_iff u).1 hu
      exact hint u hu0 hu1 (hxu ▸ hends x hx')
  · obtain ⟨ht0, ht1⟩ := (mem_interior_Icc_iff t).1 ht
    exact hint t ht0 ht1 ((mem_marked_halfPlane hfin _).1 hm)

/-- The images under `expPlane` of the vertices of the regular `n`-gon. -/
def polygonMarks (n : ℕ) : Set (EuclideanHalfSpace 2) :=
  (fun k : ℕ => expPlane (regularPolygonVertex n k)) '' Iic n

theorem finite_polygonMarks (n : ℕ) : (polygonMarks n).Finite :=
  (finite_Iic n).image _

/-- The image under `expPlane` of an edge of the regular `n`-gon is a `P`-arc of the half-plane
for a finite set of marked points which contains the images of the two ends of the edge and no
other point of the image of the edge. -/
theorem isPLink_expPlane_regularPolygonEdge_of {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    {B : Set (EuclideanHalfSpace 2)} (hfin : B.Finite)
    (h0 : expPlane (regularPolygonVertex n k) ∈ B)
    (h1 : expPlane (regularPolygonVertex n (k + 1)) ∈ B)
    (hint : ∀ t : Icc (0 : ℝ) 1, (0 : ℝ) < t → (t : ℝ) < 1 →
      expPlane (regularPolygonEdge n k t) ∉ B) :
    (halfPlane hfin).IsPLink (𝓡∂ 1) fun t => expPlane (regularPolygonEdge n k t) := by
  have hc : ContDiff ℝ ∞ fun s : ℝ =>
      (AffineMap.lineMap (regularPolygonVertex n k) (regularPolygonVertex n (k + 1)) s : ℂ) := by
    have : (fun s : ℝ => (AffineMap.lineMap (regularPolygonVertex n k)
        (regularPolygonVertex n (k + 1)) s : ℂ)) = fun s : ℝ =>
        s • (regularPolygonVertex n (k + 1) - regularPolygonVertex n k) +
          regularPolygonVertex n k := funext fun s => AffineMap.lineMap_apply_module' _ _ _
    rw [this]
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  refine isPLink_expPlane_comp hfin hc
    (c' := fun _ => regularPolygonVertex n (k + 1) - regularPolygonVertex n k)
    (fun t => AffineMap.hasDerivAt_lineMap)
    (fun _ => sub_ne_zero.2 (regularPolygonVertex_ne_succ hn k).symm)
    (fun s t _ _ _ _ h => injective_regularPolygonEdge hn k h) hint ?_ ?_
  · simpa using h0
  · simpa using h1

/-- The image under `expPlane` of an edge of the regular `n`-gon is a `P`-arc of the half-plane
whose marked points are the images of the vertices. -/
theorem isPLink_expPlane_regularPolygonEdge {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k < n) :
    (halfPlane (finite_polygonMarks n)).IsPLink (𝓡∂ 1)
      fun t => expPlane (regularPolygonEdge n k t) :=
  isPLink_expPlane_regularPolygonEdge_of hn k (finite_polygonMarks n) ⟨k, hk.le, rfl⟩
    ⟨k + 1, hk, rfl⟩ fun t h0 h1 hm => by
      obtain ⟨j, -, hj⟩ := hm
      exact regularPolygonEdge_ne_vertex hn k j h0 h1 (injective_expPlane hj).symm

/-- The image under `expPlane` of an edge of the regular `n`-gon, `n ≥ 3`, is still a `P`-arc
of the half-plane when the image of the centre of the polygon is marked as well: the edges do
not pass through the centre. -/
theorem isPLink_expPlane_regularPolygonEdge_insert {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : k < n) :
    (halfPlane ((finite_polygonMarks n).insert (expPlane 0))).IsPLink (𝓡∂ 1)
      fun t => expPlane (regularPolygonEdge n k t) :=
  isPLink_expPlane_regularPolygonEdge_of (by omega) k _ (mem_insert_of_mem _ ⟨k, hk.le, rfl⟩)
    (mem_insert_of_mem _ ⟨k + 1, hk, rfl⟩) fun t h0 h1 hm => by
      rcases hm with hm | ⟨j, -, hj⟩
      · exact lineMap_ne_zero_of_ne_neg (norm_regularPolygonVertex n k)
          (norm_regularPolygonVertex n (k + 1)) (regularPolygonVertex_succ_ne_neg hn k) t
          (injective_expPlane hm)
      · exact regularPolygonEdge_ne_vertex (by omega) k j h0 h1 (injective_expPlane hj).symm

/-- The image under `z ↦ expPlane (z ^ 2)` of an edge of the regular `n`-gon, `n ≥ 3`, is a
`P`-arc of the half-plane whose marked points are the images of the vertices: the squares of the
vertices are vertices, and the square is injective on each edge. -/
theorem isPLink_expPlane_sq_regularPolygonEdge {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (halfPlane (finite_polygonMarks n)).IsPLink (𝓡∂ 1)
      fun t => expPlane (regularPolygonEdge n k t ^ 2) := by
  have hn0 : n ≠ 0 := by omega
  have hnorm := norm_regularPolygonVertex n
  have hneg := regularPolygonVertex_succ_ne_neg hn k
  have hlin : ContDiff ℝ ∞ fun s : ℝ =>
      (AffineMap.lineMap (regularPolygonVertex n k) (regularPolygonVertex n (k + 1)) s : ℂ) := by
    have : (fun s : ℝ => (AffineMap.lineMap (regularPolygonVertex n k)
        (regularPolygonVertex n (k + 1)) s : ℂ)) = fun s : ℝ =>
        s • (regularPolygonVertex n (k + 1) - regularPolygonVertex n k) +
          regularPolygonVertex n k := funext fun s => AffineMap.lineMap_apply_module' _ _ _
    rw [this]
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  have hmark : ∀ j : ℕ, expPlane (regularPolygonVertex n j ^ 2) ∈ polygonMarks n := fun j =>
    ⟨(2 * j) % n, (Nat.mod_lt _ (by omega)).le, by
      simp only [regularPolygonVertex_mod hn0, regularPolygonVertex_sq]⟩
  refine isPLink_expPlane_comp (finite_polygonMarks n) (hlin.pow 2)
    (c' := fun t => (2 : ℕ) * (AffineMap.lineMap (regularPolygonVertex n k)
      (regularPolygonVertex n (k + 1)) t : ℂ) ^ (2 - 1) *
      (regularPolygonVertex n (k + 1) - regularPolygonVertex n k))
    (fun t => AffineMap.hasDerivAt_lineMap.pow 2) (fun t => ?_) (fun s t _ _ _ _ h => ?_)
    (fun t h0 h1 hm => ?_) ?_ ?_
  · refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ?_))
      (sub_ne_zero.2 (regularPolygonVertex_ne_succ (by omega) k).symm)
    exact lineMap_ne_zero_of_ne_neg (hnorm k) (hnorm (k + 1)) hneg t
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h2 | h2
    · rw [AffineMap.lineMap_eq_lineMap_iff] at h2
      exact Subtype.ext (h2.resolve_left (regularPolygonVertex_ne_succ (by omega) k))
    · exact absurd h2 (lineMap_ne_neg_lineMap_of_ne_neg (hnorm k) (hnorm (k + 1)) hneg s t)
  · obtain ⟨j, -, hj⟩ := hm
    have h2 : regularPolygonEdge n k t ^ 2 = regularPolygonVertex n j :=
      (injective_expPlane hj).symm
    have h3 := norm_regularPolygonEdge_lt (by omega : 2 ≤ n) k h0 h1
    have h4 : ‖regularPolygonEdge n k t‖ ^ 2 = 1 := by
      rw [← norm_pow, h2, hnorm]
    nlinarith [norm_nonneg (regularPolygonEdge n k t)]
  · simpa using hmark k
  · simpa using hmark (k + 1)

/-- The image under `z ↦ expPlane (|z|² z)` of an edge of the regular `n`-gon, `n ≥ 3`, is a
`P`-arc of the half-plane whose marked points are the images of the vertices: the map fixes the
vertices, it is injective, and it has nonzero velocity along the edges, which avoid the
origin. -/
theorem isPLink_expPlane_normSq_smul_regularPolygonEdge {n : ℕ} (hn : 3 ≤ n) {k : ℕ}
    (hk : k < n) :
    (halfPlane (finite_polygonMarks n)).IsPLink (𝓡∂ 1)
      fun t => expPlane ((‖regularPolygonEdge n k t‖ ^ 2) • regularPolygonEdge n k t) := by
  have hnorm := norm_regularPolygonVertex n
  have hneg := regularPolygonVertex_succ_ne_neg hn k
  have hne := regularPolygonVertex_ne_succ (by omega : 2 ≤ n) k
  have hlin : ContDiff ℝ ∞ fun s : ℝ =>
      (AffineMap.lineMap (regularPolygonVertex n k) (regularPolygonVertex n (k + 1)) s : ℂ) := by
    have : (fun s : ℝ => (AffineMap.lineMap (regularPolygonVertex n k)
        (regularPolygonVertex n (k + 1)) s : ℂ)) = fun s : ℝ =>
        s • (regularPolygonVertex n (k + 1) - regularPolygonVertex n k) +
          regularPolygonVertex n k := funext fun s => AffineMap.lineMap_apply_module' _ _ _
    rw [this]
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  have hmark : ∀ j : ℕ, j ≤ n → expPlane ((‖regularPolygonVertex n j‖ ^ 2) •
      regularPolygonVertex n j) ∈ polygonMarks n := fun j hj =>
    ⟨j, hj, by rw [hnorm, one_pow, one_smul]⟩
  refine isPLink_expPlane_comp (finite_polygonMarks n)
    (c := fun s : ℝ => (‖(AffineMap.lineMap (regularPolygonVertex n k)
      (regularPolygonVertex n (k + 1)) s : ℂ)‖ ^ 2) • (AffineMap.lineMap (regularPolygonVertex n k)
      (regularPolygonVertex n (k + 1)) s : ℂ))
    ((hlin.norm_sq ℝ).smul hlin)
    (c' := fun t => (‖(AffineMap.lineMap (regularPolygonVertex n k)
      (regularPolygonVertex n (k + 1)) t : ℂ)‖ ^ 2) •
        (regularPolygonVertex n (k + 1) - regularPolygonVertex n k) +
      (2 * inner ℝ (AffineMap.lineMap (regularPolygonVertex n k)
        (regularPolygonVertex n (k + 1)) t : ℂ)
        (regularPolygonVertex n (k + 1) - regularPolygonVertex n k)) •
        (AffineMap.lineMap (regularPolygonVertex n k) (regularPolygonVertex n (k + 1)) t : ℂ))
    (fun t => AffineMap.hasDerivAt_lineMap.norm_sq.smul AffineMap.hasDerivAt_lineMap)
    (fun t h0 => ?_) (fun s t _ _ _ _ h => ?_) (fun t h0 h1 hm => ?_) ?_ ?_
  · set l : ℂ := AffineMap.lineMap (regularPolygonVertex n k) (regularPolygonVertex n (k + 1))
      (t : ℝ) with hl
    set d : ℂ := regularPolygonVertex n (k + 1) - regularPolygonVertex n k with hd
    have hl0 : l ≠ 0 := lineMap_ne_zero_of_ne_neg (hnorm k) (hnorm (k + 1)) hneg t
    have h1 := congrArg (fun v => inner ℝ l v) h0
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      inner_zero_right] at h1
    have h2 : inner ℝ l d = 0 := by
      have hpos : 0 < ‖l‖ ^ 2 := pow_pos (norm_pos_iff.2 hl0) 2
      nlinarith
    rw [h2, mul_zero, zero_smul, add_zero] at h0
    exact sub_ne_zero.2 hne.symm
      ((smul_eq_zero.1 h0).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.2 hl0)))
  · have h2 := injective_normSq_smul h
    rw [AffineMap.lineMap_eq_lineMap_iff] at h2
    exact Subtype.ext (h2.resolve_left hne)
  · obtain ⟨j, -, hj⟩ := hm
    have h2 := congrArg norm (injective_expPlane hj)
    rw [hnorm, norm_smul, norm_pow, norm_norm] at h2
    have h3 := norm_regularPolygonEdge_lt (by omega : 2 ≤ n) k h0 h1
    have h4 : ‖regularPolygonEdge n k t‖ ^ 2 * ‖regularPolygonEdge n k t‖ < 1 := by
      nlinarith [norm_nonneg (regularPolygonEdge n k t)]
    exact h4.ne h2.symm
  · simpa using hmark k (by omega)
  · simpa using hmark (k + 1) (by omega)

end Skein.PointedSurface
