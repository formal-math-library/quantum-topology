/-
Arc systems in the square `|re z| + |im z| ≤ 1` and the pictures of a resolved crossing.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Lemmas.Jordan.ArcChain

/-!
# Arc systems and the pictures of a resolved crossing

The local model of a resolved crossing is described inside the closed square
`|re z| + |im z| ≤ 1` of the plane.  An *arc system* marks a point on each of the four half-axes
and joins consecutive points by arcs through the four quadrants; its two *pictures* keep the
half-axes beyond the marked points and one of the two pairs of opposite arcs.  The smoothings of
the cross that define the resolutions of a crossing, scaled by `c < 1`, are the pictures of the
arc system formed by the sides of the square of size `c`.

## Main definitions and statements

* `MarkedSurface.diamond`: the closed square `|re z| + |im z| ≤ r`.
* `MarkedSurface.sector`, `MarkedSurface.openSector`, `MarkedSurface.sectorBoundary`: the
  triangle with corners `0`, `1`, `i`, a quarter of the square.
* `MarkedSurface.IsArcSystem`, `MarkedSurface.picture`: arc systems and their pictures.
* `MarkedSurface.stdArc`, `MarkedSurface.isArcSystem_stdArc`: the sides of a smaller square.
* `MarkedSurface.picture_stdArc_zero`, `MarkedSurface.picture_stdArc_one`: the scaled smoothings
  of the cross are the two pictures of the sides of a smaller square.
* `MarkedSurface.implantPicture`: the subset of a space that agrees with a given one outside a
  chart and is a given picture in the chart.
* `MarkedSurface.convex_diamond`, `MarkedSurface.ofReal_mul_I_pow_mem_diamond`,
  `MarkedSurface.segment_ofReal_mul`: the elementary facts on the square, its corners
  `r * i ^ n` and the segments of its half-axes that the files on the local move share.
-/

open Set Topology Complex

namespace MarkedSurface

/-! ### Definitions -/

/-- The closed square `|re z| + |im z| ≤ r` of the plane. -/
def diamond (r : ℝ) : Set ℂ := {z | |z.re| + |z.im| ≤ r}

/-- The closed triangle with corners `0`, `1` and `i`. -/
def sector : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

/-- The open triangle with corners `0`, `1` and `i`. -/
def openSector : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}

/-- The boundary of the triangle with corners `0`, `1` and `i`. -/
def sectorBoundary : Set ℂ := segment ℝ 0 1 ∪ segment ℝ 1 I ∪ segment ℝ 0 I

/-- An *arc system* in the square `|re z| + |im z| ≤ 1`: on each of the four half-axes a point
`t j * i ^ j` with `0 < t j < 1`, and for each of the four quadrants an arc `β j` from the point
on the half-axis `j` to the point on the half-axis `j + 1`, which apart from its end points lies
in the open triangle with corners `0`, `i ^ j`, `i ^ (j + 1)`. -/
structure IsArcSystem (t : Fin 4 → ℝ) (β : Fin 4 → Set ℂ) : Prop where
  pos : ∀ j, 0 < t j
  lt_one : ∀ j, t j < 1
  isArc : ∀ j, Jordan.IsArc (β j) ((t j : ℂ) * I ^ (j : ℕ))
    ((t (j + 1) : ℂ) * I ^ ((j + 1 : Fin 4) : ℕ))
  subset : ∀ j, β j ⊆ (fun z => I ^ (j : ℕ) * z) '' openSector ∪
    {(t j : ℂ) * I ^ (j : ℕ), (t (j + 1) : ℂ) * I ^ ((j + 1 : Fin 4) : ℕ)}

/-- The picture of a resolved crossing given by an arc system: the four half-axes from the points
`t j * i ^ j` to the corners `i ^ j` of the square, and the two opposite arcs `β s`,
`β (s + 2)`. -/
def picture (t : Fin 4 → ℝ) (β : Fin 4 → Set ℂ) (s : Fin 4) : Set ℂ :=
  (⋃ j : Fin 4, segment ℝ ((t j : ℂ) * I ^ (j : ℕ)) (I ^ (j : ℕ))) ∪ β s ∪ β (s + 2)

/-- The side of the square `|re z| + |im z| ≤ c` in the quadrant `j`: the segment from
`c * i ^ j` to `c * i ^ (j + 1)`. -/
def stdArc (c : ℝ) (j : Fin 4) : Set ℂ :=
  segment ℝ ((c : ℂ) * I ^ (j : ℕ)) ((c : ℂ) * I ^ ((j + 1 : Fin 4) : ℕ))

variable {S : Type*} [TopologicalSpace S]

/-- The subset of `S` which agrees with `K` outside the part of the chart `f` over the square
`|re z| + |im z| ≤ 1` and is `P` in that square. -/
def implantPicture (f : OpenPartialHomeomorph S ℂ) (K : Set S) (P : Set ℂ) : Set S :=
  (K \ f.symm '' diamond 1) ∪ f.symm '' P

/-! ### The square, its corners and its segments -/

/-- The power of `i` at the next index of `Fin 4`. -/
theorem I_pow_fin_add_one (k : Fin 4) : I ^ ((k + 1 : Fin 4) : ℕ) = I ^ (k : ℕ) * I := by
  rw [Fin.val_add, ← Complex.I_pow_eq_pow_mod, Fin.val_one, pow_succ]

/-- Multiplication by a power of `i` does not change `|re z| + |im z|`. -/
theorem abs_re_add_abs_im_I_pow_mul (n : ℕ) (z : ℂ) :
    |(I ^ n * z).re| + |(I ^ n * z).im| = |z.re| + |z.im| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ← ih, I_mul_re, I_mul_im, abs_neg, add_comm]

/-- The point `t * i ^ n` has `|re z| + |im z| = |t|`. -/
theorem abs_re_add_abs_im_ofReal_mul_I_pow (t : ℝ) (n : ℕ) :
    |((t : ℂ) * I ^ n).re| + |((t : ℂ) * I ^ n).im| = |t| := by
  rw [mul_comm, abs_re_add_abs_im_I_pow_mul, ofReal_re, ofReal_im, abs_zero, add_zero]

/-- A real multiple `r * i ^ n` lies in the square `|re z| + |im z| ≤ ρ` when `|r| ≤ ρ`. -/
theorem ofReal_mul_I_pow_mem_diamond {r ρ : ℝ} (h : |r| ≤ ρ) (n : ℕ) :
    (r : ℂ) * I ^ n ∈ diamond ρ :=
  (abs_re_add_abs_im_ofReal_mul_I_pow r n).trans_le h

/-- The size `|re z| + |im z|` of a point of the plane scaled by `c ≥ 0`. -/
theorem abs_re_add_abs_im_smul {c : ℝ} (hc : 0 ≤ c) (z : ℂ) :
    |(c • z).re| + |(c • z).im| = c * (|z.re| + |z.im|) := by
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hc, mul_add]

/-- The cross is invariant under the scalings of the plane. -/
theorem smul_mem_cross_iff {c : ℝ} (hc : c ≠ 0) {z : ℂ} : c • z ∈ cross ↔ z ∈ cross := by
  simp only [cross, mem_ofPred_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_eq_zero,
    hc, false_or]

/-- The square `|re z| + |im z| ≤ r` is convex. -/
theorem convex_diamond (r : ℝ) : Convex ℝ (diamond r) := by
  intro x hx y hy a b ha hb hab
  change |x.re| + |x.im| ≤ r at hx
  change |y.re| + |y.im| ≤ r at hy
  change |(a • x + b • y).re| + |(a • x + b • y).im| ≤ r
  have h1 : |(a • x + b • y).re| ≤ a * |x.re| + b * |y.re| := by
    simp only [add_re, smul_re, smul_eq_mul]
    calc |a * x.re + b * y.re| ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
      _ = a * |x.re| + b * |y.re| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : |(a • x + b • y).im| ≤ a * |x.im| + b * |y.im| := by
    simp only [add_im, smul_im, smul_eq_mul]
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h3 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- The segment from `a * w` to `b * w`, `a ≤ b`, is the set of the `r * w` with `a ≤ r ≤ b`. -/
theorem segment_ofReal_mul {a b : ℝ} (hab : a ≤ b) (w : ℂ) :
    segment ℝ ((a : ℂ) * w) ((b : ℂ) * w) = (fun r : ℝ => (r : ℂ) * w) '' Icc a b := by
  have h := image_segment ℝ (LinearMap.toSpanSingleton ℝ ℂ w).toAffineMap a b
  simp only [LinearMap.coe_toAffineMap, LinearMap.toSpanSingleton_apply, Complex.real_smul] at h
  rw [← h, segment_eq_Icc hab]

/-- The segment from `0` to `c * w`, `0 ≤ c`, is the set of the `r * w` with `0 ≤ r ≤ c`. -/
theorem segment_zero_ofReal_mul {c : ℝ} (hc : 0 ≤ c) (w : ℂ) :
    segment ℝ (0 : ℂ) ((c : ℂ) * w) = (fun r : ℝ => (r : ℂ) * w) '' Icc 0 c := by
  simpa using segment_ofReal_mul hc w

/-- The segment from `a * w` to `w`, `a ≤ 1`, is the set of the `r * w` with `a ≤ r ≤ 1`. -/
theorem segment_ofReal_mul_self {a : ℝ} (ha : a ≤ 1) (w : ℂ) :
    segment ℝ ((a : ℂ) * w) w = (fun r : ℝ => (r : ℂ) * w) '' Icc a 1 := by
  simpa using segment_ofReal_mul ha w

/-- The segment from `c` to `c * i` is the part `re z + im z = c` of the closed quadrant. -/
theorem mem_segment_ofReal_mul_I_iff {c : ℝ} (hc : 0 < c) (w : ℂ) :
    w ∈ segment ℝ (c : ℂ) ((c : ℂ) * I) ↔ 0 ≤ w.re ∧ 0 ≤ w.im ∧ w.re + w.im = c := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : (a • (c : ℂ) + b • ((c : ℂ) * I)).re = a * c := by simp
    have h2 : (a • (c : ℂ) + b • ((c : ℂ) * I)).im = b * c := by simp
    rw [h1, h2]
    exact ⟨by positivity, by positivity, by rw [← add_mul, hab, one_mul]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨w.re / c, w.im / c, by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, h3, div_self hc.ne']
    · apply Complex.ext
      · simp [div_mul_cancel₀ _ hc.ne']
      · simp [div_mul_cancel₀ _ hc.ne']

/-! ### The standard pictures -/

/-- A point of a segment of the plane, in coordinates. -/
theorem mem_segment_iff_exists_re_im {a b z : ℂ} :
    z ∈ segment ℝ a b ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z.re = (1 - s) * a.re + s * b.re ∧
      z.im = (1 - s) * a.im + s * b.im := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact ⟨s, hs0, hs1, by simp, by simp⟩
  · rintro ⟨s, hs0, hs1, hre, him⟩
    exact ⟨s, ⟨hs0, hs1⟩, Complex.ext (by simp [hre]) (by simp [him])⟩

/-- A number `y` between `c` and `1` is a convex combination of `c` and `1`. -/
theorem exists_param_of_mem_Icc {c y : ℝ} (hc1 : c < 1) (h1 : c ≤ y) (h2 : y ≤ 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ y = (1 - s) * c + s := by
  have h : 0 < 1 - c := by linarith
  refine ⟨(y - c) / (1 - c), div_nonneg (by linarith) h.le, (div_le_one h).2 (by linarith), ?_⟩
  field_simp
  ring

/-- The parameter of the point `(x, y)` on the side `x + y = c` of the first quadrant. -/
theorem exists_param_of_add_eq {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x + y = c) : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) * c ∧ y = s * c := by
  refine ⟨y / c, div_nonneg hy hc.le, (div_le_one hc).2 (by linarith), ?_, ?_⟩
  · field_simp
    linarith
  · field_simp

/-- The segments from `c * i ^ j` to `i ^ j` are the cross between the squares of sizes `c`, `1`. -/
theorem mem_iUnion_segment_axis_iff {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {z : ℂ} :
    z ∈ ⋃ j : Fin 4, segment ℝ ((c : ℂ) * I ^ (j : ℕ)) (I ^ (j : ℕ)) ↔
      z ∈ cross ∧ c ≤ |z.re| + |z.im| ∧ |z.re| + |z.im| ≤ 1 := by
  simp only [mem_iUnion, mem_segment_iff_exists_re_im, cross, mem_ofPred_eq]
  constructor
  · rintro ⟨j, s, hs0, hs1, hre, him⟩
    have hv : 0 ≤ (1 - s) * c + s := add_nonneg (mul_nonneg (by linarith) hc.le) hs0
    have h1 : c ≤ (1 - s) * c + s := by nlinarith
    have h2 : (1 - s) * c + s ≤ 1 := by nlinarith
    fin_cases j <;> simp [pow_succ] at hre him
    · rw [hre, him, abs_zero, add_zero, abs_of_nonneg hv]
      exact ⟨Or.inr rfl, h1, h2⟩
    · rw [hre, him, abs_zero, zero_add, abs_of_nonneg hv]
      exact ⟨Or.inl rfl, h1, h2⟩
    · rw [hre, him, abs_zero, add_zero, ← neg_add, abs_neg, abs_of_nonneg hv]
      exact ⟨Or.inr rfl, h1, h2⟩
    · rw [hre, him, abs_zero, zero_add, ← neg_add, abs_neg, abs_of_nonneg hv]
      exact ⟨Or.inl rfl, h1, h2⟩
  · rintro ⟨hz, h1, h2⟩
    rcases hz with hx | hy
    · rw [hx, abs_zero, zero_add] at h1 h2
      rcases le_total 0 z.im with h | h
      · rw [abs_of_nonneg h] at h1 h2
        obtain ⟨s, hs0, hs1, hs⟩ := exists_param_of_mem_Icc hc1 h1 h2
        exact ⟨1, s, hs0, hs1, by simp [hx], by simpa using hs⟩
      · rw [abs_of_nonpos h] at h1 h2
        obtain ⟨s, hs0, hs1, hs⟩ := exists_param_of_mem_Icc hc1 h1 h2
        exact ⟨3, s, hs0, hs1, by simp [hx, pow_succ], by simp [pow_succ]; linarith⟩
    · rw [hy, abs_zero, add_zero] at h1 h2
      rcases le_total 0 z.re with h | h
      · rw [abs_of_nonneg h] at h1 h2
        obtain ⟨s, hs0, hs1, hs⟩ := exists_param_of_mem_Icc hc1 h1 h2
        exact ⟨0, s, hs0, hs1, by simpa using hs, by simp [hy]⟩
      · rw [abs_of_nonpos h] at h1 h2
        obtain ⟨s, hs0, hs1, hs⟩ := exists_param_of_mem_Icc hc1 h1 h2
        exact ⟨2, s, hs0, hs1, by simp [pow_succ]; linarith, by simp [hy, pow_succ]⟩

/-- The sides of the square `|re z| + |im z| ≤ c` in the first and in the third quadrant. -/
theorem mem_stdArc_zero_union_two_iff {c : ℝ} (hc : 0 < c) {z : ℂ} :
    z ∈ stdArc c 0 ∪ stdArc c 2 ↔ |z.re| + |z.im| = c ∧ 0 ≤ z.re * z.im := by
  simp only [mem_union, stdArc, mem_segment_iff_exists_re_im]
  constructor
  · rintro (⟨s, hs0, hs1, hre, him⟩ | ⟨s, hs0, hs1, hre, him⟩) <;>
      simp [pow_succ] at hre him
    · have ha : 0 ≤ (1 - s) * c := mul_nonneg (by linarith) hc.le
      have hb : 0 ≤ s * c := mul_nonneg hs0 hc.le
      rw [hre, him, abs_of_nonneg ha, abs_of_nonneg hb]
      exact ⟨by ring, mul_nonneg ha hb⟩
    · have ha : 0 ≤ (1 - s) * c := mul_nonneg (by linarith) hc.le
      have hb : 0 ≤ s * c := mul_nonneg hs0 hc.le
      rw [hre, him, abs_neg, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb, neg_mul_neg]
      exact ⟨by ring, mul_nonneg ha hb⟩
  · rintro ⟨h1, h2⟩
    rcases mul_nonneg_iff.1 h2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h1
      obtain ⟨s, hs0, hs1, hre, him⟩ := exists_param_of_add_eq hc hx hy h1
      exact Or.inl ⟨s, hs0, hs1, by simpa [pow_succ] using hre, by simpa [pow_succ] using him⟩
    · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h1
      obtain ⟨s, hs0, hs1, hre, him⟩ :=
        exists_param_of_add_eq hc (neg_nonneg.2 hx) (neg_nonneg.2 hy) h1
      exact Or.inr ⟨s, hs0, hs1, by simp [pow_succ]; linarith, by simp [pow_succ]; linarith⟩

/-- The sides of the square `|re z| + |im z| ≤ c` in the second and in the fourth quadrant. -/
theorem mem_stdArc_one_union_three_iff {c : ℝ} (hc : 0 < c) {z : ℂ} :
    z ∈ stdArc c 1 ∪ stdArc c 3 ↔ |z.re| + |z.im| = c ∧ z.re * z.im ≤ 0 := by
  simp only [mem_union, stdArc, mem_segment_iff_exists_re_im]
  constructor
  · rintro (⟨s, hs0, hs1, hre, him⟩ | ⟨s, hs0, hs1, hre, him⟩) <;>
      simp [pow_succ] at hre him
    · have ha : 0 ≤ (1 - s) * c := mul_nonneg (by linarith) hc.le
      have hb : 0 ≤ s * c := mul_nonneg hs0 hc.le
      rw [hre, him, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb, neg_mul]
      exact ⟨by ring, neg_nonpos.2 (mul_nonneg hb ha)⟩
    · have ha : 0 ≤ (1 - s) * c := mul_nonneg (by linarith) hc.le
      have hb : 0 ≤ s * c := mul_nonneg hs0 hc.le
      rw [hre, him, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb, mul_neg]
      exact ⟨by ring, neg_nonpos.2 (mul_nonneg hb ha)⟩
  · rintro ⟨h1, h2⟩
    rcases mul_nonpos_iff.1 h2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [abs_of_nonneg hx, abs_of_nonpos hy] at h1
      obtain ⟨s, hs0, hs1, him, hre⟩ :=
        exists_param_of_add_eq hc (neg_nonneg.2 hy) hx (by linarith)
      exact Or.inr ⟨s, hs0, hs1, by simpa [pow_succ] using hre, by simp [pow_succ]; linarith⟩
    · rw [abs_of_nonpos hx, abs_of_nonneg hy] at h1
      obtain ⟨s, hs0, hs1, him, hre⟩ :=
        exists_param_of_add_eq hc hy (neg_nonneg.2 hx) (by linarith)
      exact Or.inl ⟨s, hs0, hs1, by simp [pow_succ]; linarith, by simpa [pow_succ] using him⟩

/-- The smoothing `smoothing ε` of the cross scaled by `c > 0`, in coordinates. -/
theorem inv_smul_mem_smoothing_iff {c : ℝ} (hc : 0 < c) {ε : ℝ} {z : ℂ} :
    (c⁻¹ : ℝ) • z ∈ smoothing ε ↔ (c ≤ |z.re| + |z.im| ∧ z ∈ cross) ∨
      (|z.re| + |z.im| = c ∧ 0 ≤ ε * (z.re * z.im)) := by
  have hi : 0 < c⁻¹ := inv_pos.2 hc
  have hn : |(c⁻¹ • z).re| + |(c⁻¹ • z).im| = c⁻¹ * (|z.re| + |z.im|) :=
    abs_re_add_abs_im_smul hi.le z
  have h1 : 1 ≤ c⁻¹ * (|z.re| + |z.im|) ↔ c ≤ |z.re| + |z.im| := by
    rw [le_inv_mul_iff₀ hc, mul_one]
  have h2 : c⁻¹ * (|z.re| + |z.im|) = 1 ↔ |z.re| + |z.im| = c := by
    rw [inv_mul_eq_one₀ hc.ne', eq_comm]
  have h3 : (c⁻¹ : ℝ) • z ∈ cross ↔ z ∈ cross := smul_mem_cross_iff hi.ne'
  have h4 : ε * ((c⁻¹ • z).re * (c⁻¹ • z).im) = c⁻¹ * c⁻¹ * (ε * (z.re * z.im)) := by
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have h5 : 0 ≤ c⁻¹ * c⁻¹ * (ε * (z.re * z.im)) ↔ 0 ≤ ε * (z.re * z.im) :=
    mul_nonneg_iff_of_pos_left (mul_pos hi hi)
  simp only [smoothing, mem_ofPred_eq, hn, h1, h2, h3, h4, h5]

/-- The part in the unit square of the smoothing of the cross scaled by `c < 1`, in coordinates. -/
theorem mem_inv_smul_smoothing_inter_diamond_iff {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {ε : ℝ}
    {z : ℂ} : z ∈ {z : ℂ | (c⁻¹ : ℝ) • z ∈ smoothing ε} ∩ diamond 1 ↔
      (z ∈ cross ∧ c ≤ |z.re| + |z.im| ∧ |z.re| + |z.im| ≤ 1) ∨
        (|z.re| + |z.im| = c ∧ 0 ≤ ε * (z.re * z.im)) := by
  rw [mem_inter_iff, mem_ofPred_eq, inv_smul_mem_smoothing_iff hc, diamond, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h⟩ | ⟨h1, h2⟩, h3⟩
    · exact Or.inl ⟨h, h1, h3⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h, h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl ⟨h1, h⟩, h2⟩
    · exact ⟨Or.inr ⟨h1, h2⟩, by linarith⟩

/-- The sides of the square `|re z| + |im z| ≤ c`, for `0 < c < 1`, form an arc system. -/
theorem isArcSystem_stdArc {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    IsArcSystem (fun _ => c) (stdArc c) := by
  have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  refine ⟨fun _ => hc, fun _ => hc1, fun j => ?_, fun j z hz => ?_⟩
  · have hne : (c : ℂ) * I ^ (j : ℕ) ≠ (c : ℂ) * I ^ ((j + 1 : Fin 4) : ℕ) := by
      rw [I_pow_fin_add_one, ← mul_assoc]
      intro h
      have h1 : (1 : ℂ) = I :=
        mul_left_cancel₀ (mul_ne_zero hcC (pow_ne_zero _ I_ne_zero)) (by rw [mul_one]; exact h)
      simpa using congrArg Complex.re h1
    exact Jordan.isArc_segment hne
  · rw [stdArc, I_pow_fin_add_one, segment_eq_image] at hz
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
    rcases hs0.eq_or_lt with rfl | hs0
    · exact Or.inr (Or.inl (by simp))
    rcases hs1.eq_or_lt with rfl | hs1
    · exact Or.inr (Or.inr (by simp [I_pow_fin_add_one]))
    · refine Or.inl ⟨((c * (1 - s) : ℝ) : ℂ) + ((c * s : ℝ) : ℂ) * I, ?_, ?_⟩
      · have h1 : 0 < c * (1 - s) := mul_pos hc (by linarith)
        have h2 : 0 < c * s := mul_pos hc hs0
        have h3 : c * (1 - s) + c * s < 1 := by linarith [mul_sub c 1 s]
        simpa [openSector] using ⟨h1, h2, h3⟩
      · simp only [Complex.real_smul]
        push_cast
        ring

/-- The picture of an arc system does not change when the index of the pair of opposite arcs
is increased by `2`. -/
theorem picture_add_two (t : Fin 4 → ℝ) (β : Fin 4 → Set ℂ) (s : Fin 4) :
    picture t β (s + 2) = picture t β s := by
  have h : s + 2 + 2 = s := by
    fin_cases s <;> rfl
  rw [picture, picture, h, union_right_comm]

/-- In the unit square, the smoothing `smoothing 1` of the cross scaled by `c` is the picture of
the arc system of the sides of the square `|re z| + |im z| ≤ c`, with the sides in the first
and in the third quadrant. -/
theorem picture_stdArc_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    picture (fun _ => c) (stdArc c) 0 = {z : ℂ | (c⁻¹ : ℝ) • z ∈ smoothing 1} ∩ diamond 1 := by
  ext z
  have h : (0 : Fin 4) + 2 = 2 := rfl
  rw [mem_inv_smul_smoothing_inter_diamond_iff hc hc1, picture, h, union_assoc, mem_union,
    mem_iUnion_segment_axis_iff hc hc1, mem_stdArc_zero_union_two_iff hc, one_mul]

/-- In the unit square, the smoothing `smoothing (-1)` of the cross scaled by `c` is the picture
of the arc system of the sides of the square `|re z| + |im z| ≤ c`, with the sides in the second
and in the fourth quadrant. -/
theorem picture_stdArc_one {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    picture (fun _ => c) (stdArc c) 1 =
      {z : ℂ | (c⁻¹ : ℝ) • z ∈ smoothing (-1)} ∩ diamond 1 := by
  ext z
  have h : (1 : Fin 4) + 2 = 3 := rfl
  rw [mem_inv_smul_smoothing_inter_diamond_iff hc hc1, picture, h, union_assoc, mem_union,
    mem_iUnion_segment_axis_iff hc hc1, mem_stdArc_one_union_three_iff hc, neg_one_mul,
    neg_nonneg]

end MarkedSurface
