/-
Straightening braids of three strands over a doubled triangle.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Pillow
import Mathlib.Analysis.Complex.Basic

/-!
# Straightening braids over the pillow

The points of the pillow are the forms of triangles in the plane, up to similarity: the coordinate
`k` is `1 - 2 a / u` for the length `a` of the side `k` and the perimeter `u`, and the positively
oriented triangles lie on the upper side.  A triangle is given by two of its sides, a pair of
complex numbers, so the linear maps of the pairs move the pillow, as Möbius maps move a sphere.
There is exactly one such map with given values at the three corners.  It depends continuously on
them, and for permuted corners it is the turn of the pillow.

## Main results

* `FundamentalShadowLink.Pillow.shape_eq_iff`: triangles of the same form are similar.
* `FundamentalShadowLink.Pillow.exists_isotopy_of_braid`: braids are straightened by isotopies.
-/

noncomputable section

open scoped unitInterval ComplexConjugate

namespace FundamentalShadowLink.Pillow

/-- The sides of a triangle in the plane, two of which are given. -/
def sides (ξ : ℂ × ℂ) : Fin 3 → ℂ := ![ξ.1, ξ.2, -(ξ.1 + ξ.2)]

/-- The perimeter of a triangle. -/
def perimeter (ξ : ℂ × ℂ) : ℝ := ∑ k, ‖sides ξ k‖

/-- Twice the area of a triangle, with the sign of its orientation. -/
def area (ξ : ℂ × ℂ) : ℝ := (conj ξ.1 * ξ.2).im

/-- The perimeter, written out. -/
theorem perimeter_eq (ξ : ℂ × ℂ) : perimeter ξ = ‖ξ.1‖ + ‖ξ.2‖ + ‖-(ξ.1 + ξ.2)‖ :=
  Fin.sum_univ_three _

/-- The triangle inequality. -/
theorem two_mul_norm_le (ξ : ℂ × ℂ) (k : Fin 3) : 2 * ‖sides ξ k‖ ≤ perimeter ξ := by
  have h0 := norm_add_le ξ.2 (-(ξ.1 + ξ.2))
  have h1 := norm_add_le ξ.1 (-(ξ.1 + ξ.2))
  have h2 := norm_add_le ξ.1 ξ.2
  rw [show ξ.2 + -(ξ.1 + ξ.2) = -ξ.1 by ring, norm_neg] at h0
  rw [show ξ.1 + -(ξ.1 + ξ.2) = -ξ.2 by ring, norm_neg] at h1
  rw [← norm_neg (ξ.1 + ξ.2)] at h2
  rw [perimeter_eq]
  fin_cases k
  · change 2 * ‖ξ.1‖ ≤ _
    linarith
  · change 2 * ‖ξ.2‖ ≤ _
    linarith
  · change 2 * ‖-(ξ.1 + ξ.2)‖ ≤ _
    linarith

/-- Only the zero triangle has perimeter zero. -/
theorem perimeter_pos {ξ : ℂ × ℂ} (h : ξ ≠ 0) : 0 < perimeter ξ := by
  refine (Finset.sum_nonneg fun k _ => norm_nonneg _).lt_of_ne fun h' => h ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => norm_nonneg (sides ξ k)).1 h'.symm
  exact Prod.ext (norm_eq_zero.1 (h1 0 (Finset.mem_univ _)))
    (norm_eq_zero.1 (h1 1 (Finset.mem_univ _)))

/-- The law of cosines. -/
theorem sq_norm_sides (ξ : ℂ × ℂ) :
    ‖sides ξ 2‖ ^ 2 = ‖ξ.1‖ ^ 2 + ‖ξ.2‖ ^ 2 + 2 * (conj ξ.1 * ξ.2).re := by
  simp only [sides, Matrix.cons_val, norm_neg, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The scalar product and the area. -/
theorem re_sq_add_area_sq (ξ : ℂ × ℂ) :
    (conj ξ.1 * ξ.2).re ^ 2 + area ξ ^ 2 = ‖ξ.1‖ ^ 2 * ‖ξ.2‖ ^ 2 := by
  rw [area, ← mul_pow, ← Complex.norm_conj ξ.1, ← norm_mul, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **Heron's formula.** -/
theorem heron (ξ : ℂ × ℂ) : 4 * area ξ ^ 2 =
    perimeter ξ * ∏ k, (perimeter ξ - 2 * ‖sides ξ k‖) := by
  have h1 := sq_norm_sides ξ
  have h2 := re_sq_add_area_sq ξ
  have h3 : (conj ξ.1 * ξ.2).re = (‖sides ξ 2‖ ^ 2 - ‖ξ.1‖ ^ 2 - ‖ξ.2‖ ^ 2) / 2 := by linarith
  rw [h3] at h2
  rw [perimeter, Fin.prod_univ_three, Fin.sum_univ_three, show sides ξ 0 = ξ.1 from rfl,
    show sides ξ 1 = ξ.2 from rfl]
  linear_combination 4 * h2

/-- The point of the triangle that belongs to the form of a triangle in the plane. -/
def weight (ξ : {ξ : ℂ × ℂ // ξ ≠ 0}) : stdSimplex ℝ (Fin 3) :=
  ⟨fun k => 1 - 2 * ‖sides ξ.1 k‖ / perimeter ξ.1, fun k =>
    sub_nonneg.2 (div_le_one_of_le₀ (two_mul_norm_le _ k) (perimeter_pos ξ.2).le), by
    have h := (perimeter_pos ξ.2).ne'
    rw [Fin.sum_univ_three]
    field_simp
    rw [perimeter, Fin.sum_univ_three]
    ring⟩

/-- The pillow as the sphere of the forms of triangles, the positively oriented ones on the upper
side. -/
def shape (ξ : {ξ : ℂ × ℂ // ξ ≠ 0}) : Pillow :=
  ⟨((weight ξ).1, if 0 ≤ area ξ.1 then least (weight ξ).1 else -least (weight ξ).1), by
    have h : |if 0 ≤ area ξ.1 then least (weight ξ).1 else -least (weight ξ).1| =
        least (weight ξ).1 := by
      split_ifs
      · exact abs_of_nonneg (least_nonneg _)
      · rw [abs_neg, abs_of_nonneg (least_nonneg _)]
    refine ⟨fun k => h.trans_le (least_le _ k), ?_, (weight ξ).2.2⟩
    obtain ⟨k, hk⟩ := exists_eq_least (weight ξ).1
    exact ⟨k, hk.trans h.symm⟩⟩

/-- The triangles of area zero lie over the boundary. -/
theorem least_weight_eq_zero_iff (ξ : {ξ : ℂ × ℂ // ξ ≠ 0}) :
    least (weight ξ).1 = 0 ↔ area ξ.1 = 0 := by
  have h := heron ξ.1
  have hp := (perimeter_pos ξ.2).ne'
  have h1 : ∀ k, (weight ξ).1 k = 0 ↔ perimeter ξ.1 - 2 * ‖sides ξ.1 k‖ = 0 := fun k => by
    simp only [weight, sub_eq_zero, eq_div_iff hp, one_mul]
  have h2 : area ξ.1 = 0 ↔ ∃ k, (weight ξ).1 k = 0 := by
    simp only [h1]
    rw [← sq_eq_zero_iff, ← mul_eq_zero_iff_left four_ne_zero, h, mul_eq_zero_iff_left hp,
      Finset.prod_eq_zero_iff]
    simp
  rw [h2]
  constructor
  · intro h3
    obtain ⟨k, hk⟩ := exists_eq_least (weight ξ).1
    exact ⟨k, hk.trans h3⟩
  · rintro ⟨k, hk⟩
    exact le_antisymm ((least_le _ k).trans_eq hk) (least_nonneg _)

/-- The upper side consists of the positively oriented triangles. -/
theorem area_nonneg_iff (ξ : {ξ : ℂ × ℂ // ξ ≠ 0}) : 0 ≤ area ξ.1 ↔ 0 ≤ (shape ξ).1.2 := by
  have h1 := least_nonneg (weight ξ)
  simp only [shape]
  split_ifs with h
  · exact iff_of_true h h1
  · refine iff_of_false h fun h2 => h ((least_weight_eq_zero_iff ξ).1 ?_).ge
    linarith

/-- The sides of a rotated and stretched triangle. -/
theorem sides_smul (c : ℂ) (ξ : ℂ × ℂ) (k : Fin 3) : sides (c • ξ) k = c * sides ξ k := by
  fin_cases k
  · rfl
  · rfl
  · change -(c * ξ.1 + c * ξ.2) = c * -(ξ.1 + ξ.2)
    ring

/-- Rotated and stretched triangles have the same form. -/
theorem shape_smul {c : ℂ} (ξ : {ξ : ℂ × ℂ // ξ ≠ 0}) (h : c • ξ.1 ≠ 0) :
    shape ⟨c • ξ.1, h⟩ = shape ξ := by
  have hc : 0 < ‖c‖ := norm_pos_iff.2 fun h' => h (by rw [h', zero_smul])
  have h1 : weight ⟨c • ξ.1, h⟩ = weight ξ := by
    refine Subtype.ext (funext fun k => ?_)
    simp only [weight, perimeter, sides_smul, norm_mul, ← Finset.mul_sum]
    rw [mul_left_comm, mul_div_mul_left _ _ hc.ne']
  have h2 : area (c • ξ.1) = ‖c‖ ^ 2 * area ξ.1 := by
    simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.sq_norm,
      Complex.normSq_apply, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h3 : 0 ≤ area (c • ξ.1) ↔ 0 ≤ area ξ.1 := by
    rw [h2, mul_nonneg_iff_of_pos_left (by positivity)]
  exact Subtype.ext (by simp only [shape, h1, h3])

/-- The determinant of two pairs. -/
def cross (ξ η : ℂ × ℂ) : ℂ := ξ.1 * η.2 - ξ.2 * η.1

/-- **Triangles of the same form are similar.** -/
theorem shape_eq_iff (ξ η : {ξ : ℂ × ℂ // ξ ≠ 0}) : shape ξ = shape η ↔ cross ξ.1 η.1 = 0 := by
  rw [cross, sub_eq_zero]
  constructor
  · intro h
    have hp := perimeter_pos ξ.2
    obtain ⟨c, hc⟩ : ∃ c, c = perimeter η.1 / perimeter ξ.1 := ⟨_, rfl⟩
    have h1 : ∀ k, ‖sides η.1 k‖ = c * ‖sides ξ.1 k‖ := fun k => by
      have h2 : 1 - 2 * ‖sides ξ.1 k‖ / perimeter ξ.1 = 1 - 2 * ‖sides η.1 k‖ / perimeter η.1 :=
        congrArg (fun x : Pillow => x.1.1 k) h
      have h3 := (perimeter_pos η.2).ne'
      rw [hc]
      field_simp at h2 ⊢
      linarith
    have h2 : ‖η.1.1‖ = c * ‖ξ.1.1‖ := h1 0
    have h3 : ‖η.1.2‖ = c * ‖ξ.1.2‖ := h1 1
    have h4 := sq_norm_sides ξ.1
    have h5 := sq_norm_sides η.1
    rw [h1, h2, h3] at h5
    have h6 : (conj η.1.1 * η.1.2).re = c ^ 2 * (conj ξ.1.1 * ξ.1.2).re := by
      linear_combination c ^ 2 / 2 * h4 - h5 / 2
    have h7 := re_sq_add_area_sq ξ.1
    have h8 := re_sq_add_area_sq η.1
    rw [h6, h2, h3] at h8
    have h9 : area η.1 = c ^ 2 * area ξ.1 := by
      have hs : 0 ≤ area ξ.1 ↔ 0 ≤ area η.1 := by rw [area_nonneg_iff, h, ← area_nonneg_iff]
      have ha : area η.1 ^ 2 = (c ^ 2 * area ξ.1) ^ 2 := by linear_combination h8 - c ^ 4 * h7
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 ha with ha | ha
      · exact ha
      · rcases le_or_gt 0 (area ξ.1) with h0 | h0
        · linarith [hs.1 h0, mul_nonneg (sq_nonneg c) h0]
        · have h1 := mul_nonneg (sq_nonneg c) (neg_nonneg.2 h0.le)
          exact absurd (hs.2 (by linarith)) h0.not_ge
    have h10 : ‖ξ.1.1 * η.1.2 - ξ.1.2 * η.1.1‖ ^ 2 = ‖ξ.1.1‖ ^ 2 * ‖η.1.2‖ ^ 2 +
        ‖ξ.1.2‖ ^ 2 * ‖η.1.1‖ ^ 2 - 2 * ((conj ξ.1.1 * ξ.1.2).re * (conj η.1.1 * η.1.2).re +
          area ξ.1 * area η.1) := by
      simp only [area, Complex.sq_norm, Complex.normSq_apply, Complex.mul_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [h6, h9, h2, h3] at h10
    refine sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (h10.trans ?_)))
    linear_combination -2 * c ^ 2 * h7
  · intro h
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c • ξ.1 = η.1 := by
      by_cases h0 : ξ.1.1 = 0
      · have h1 : ξ.1.2 ≠ 0 := fun h1 => ξ.2 (Prod.ext h0 h1)
        refine ⟨η.1.2 / ξ.1.2, Prod.ext ?_ (div_mul_cancel₀ _ h1)⟩
        rw [h0, zero_mul, eq_comm, mul_eq_zero, or_iff_right h1] at h
        rw [h, Prod.smul_fst, h0, smul_zero]
      · refine ⟨η.1.1 / ξ.1.1, Prod.ext (div_mul_cancel₀ _ h0) ?_⟩
        rw [Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff h0]
        linear_combination -h
    rw [← shape_smul ξ (hc ▸ η.2)]
    exact congrArg shape (Subtype.ext hc)

/-- The sides depend continuously on the triangle. -/
theorem continuous_sides (k : Fin 3) : Continuous fun ξ : ℂ × ℂ => sides ξ k := by
  fin_cases k
  · exact continuous_fst
  · exact continuous_snd
  · exact (continuous_fst.add continuous_snd).neg

/-- The form depends continuously on the triangle. -/
theorem continuous_shape : Continuous shape := by
  have hp : Continuous perimeter := continuous_finsetSum _ fun k _ => (continuous_sides k).norm
  have hw : Continuous fun ξ : {ξ : ℂ × ℂ // ξ ≠ 0} => (weight ξ).1 := continuous_pi fun k =>
    continuous_const.sub ((continuous_const.mul ((continuous_sides k).comp
      continuous_subtype_val).norm).div (hp.comp continuous_subtype_val)
        fun ξ => (perimeter_pos ξ.2).ne')
  have hl := continuous_least.comp hw
  refine Continuous.subtype_mk (hw.prodMk (Continuous.if_le hl hl.neg continuous_const ?_ ?_)) _
  · have : Continuous area := by
      unfold area
      fun_prop
    exact this.comp continuous_subtype_val
  · intro ξ h
    have h1 : least (weight ξ).1 = 0 := (least_weight_eq_zero_iff ξ).2 h.symm
    simp [h1]

/-- The sides of the triangle that belongs to a point of the upper side of the pillow. -/
def triangle (w : Fin 3 → ℝ) : ℂ × ℂ :=
  (⟨(1 - w 0) ^ 2 + 2 * √(w 0 * w 1 * w 2), w 0 * w 1 - w 2⟩,
    ⟨w 0 * w 1 - w 2, (1 - w 1) ^ 2 + 2 * √(w 0 * w 1 * w 2)⟩)

/-- The triangle depends continuously on the point. -/
theorem continuous_triangle : Continuous triangle := by
  unfold triangle
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The triangle of a point has the sides `1 - w k`, up to a common factor, and is positively
oriented. -/
theorem triangle_spec (w : stdSimplex ℝ (Fin 3)) : ∃ c : ℝ, 0 < c ∧
    (∀ k, ‖sides (triangle w.1) k‖ = (1 - w.1 k) * c) ∧ 0 ≤ area (triangle w.1) := by
  obtain ⟨w, hw, h1⟩ := w
  rw [Fin.sum_univ_three] at h1
  obtain ⟨s, hs⟩ : ∃ s, s = √(w 0 * w 1 * w 2) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs2 : s ^ 2 = w 0 * w 1 * w 2 := by
    rw [hs, Real.sq_sqrt (mul_nonneg (mul_nonneg (hw 0) (hw 1)) (hw 2))]
  have h2 : w 2 = 1 - w 0 - w 1 := by linarith
  have hd : 0 < (1 - w 0) ^ 2 + (1 - w 1) ^ 2 + 4 * s := by
    nlinarith [hw 0, hw 1, hw 2, sq_nonneg (w 0 - w 1)]
  refine ⟨√((1 - w 0) ^ 2 + (1 - w 1) ^ 2 + 4 * s), Real.sqrt_pos.2 hd, fun k => ?_, ?_⟩
  · have hk : 0 ≤ 1 - w k := by
      have h3 : ∀ j, w j ≤ w 0 + w 1 + w 2 := fun j => by
        rw [← Fin.sum_univ_three]
        exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ j)
      linarith [h3 k]
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hk (Real.sqrt_nonneg _)), mul_pow,
      Real.sq_sqrt hd.le, Complex.sq_norm, Complex.normSq_apply]
    rw [h2] at hs2
    fin_cases k <;> simp only [sides, triangle, ← hs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im] <;> rw [h2]
    · linear_combination 4 * hs2
    · linear_combination 4 * hs2
    · linear_combination 8 * hs2
  · have h3 : 0 ≤ 2 * s * ((1 - w 0) ^ 2 + (1 - w 1) ^ 2 + 4 * s) := by positivity
    refine h3.trans_eq ?_
    simp only [area, triangle, ← hs, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [h2] at hs2 ⊢
    linear_combination 4 * hs2

/-- The triangle of a point is not zero. -/
theorem triangle_ne_zero (w : stdSimplex ℝ (Fin 3)) : triangle w.1 ≠ 0 := fun h => by
  obtain ⟨c, hc, h1, -⟩ := triangle_spec w
  have h2 : ∀ k, w.1 k = 1 := fun k => by
    have h3 := h1 k
    rw [h, ← zero_smul ℂ (0 : ℂ × ℂ), sides_smul, zero_mul, norm_zero, eq_comm, mul_eq_zero,
      or_iff_left hc.ne', sub_eq_zero] at h3
    exact h3.symm
  have h4 := w.2.2
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  norm_num at h4

/-- The triangle seen from below. -/
def mirror (ξ : ℂ × ℂ) : ℂ × ℂ := (conj ξ.1, conj ξ.2)

/-- The mirror image of a triangle is not zero. -/
theorem mirror_ne_zero {ξ : ℂ × ℂ} (h : ξ ≠ 0) : mirror ξ ≠ 0 := fun h' =>
  h (Prod.ext ((map_eq_zero _).1 (congrArg Prod.fst h')) ((map_eq_zero _).1 (congrArg Prod.snd h')))

/-- A triangle is similar to its mirror image exactly if its area is zero. -/
theorem cross_mirror (ξ : ℂ × ℂ) : cross ξ (mirror ξ) = -2 * Complex.I * area ξ := by
  apply Complex.ext <;> simp [cross, mirror, area] <;> ring

/-- The mirror image has sides of the same length. -/
theorem norm_sides_mirror (ξ : ℂ × ℂ) (k : Fin 3) : ‖sides (mirror ξ) k‖ = ‖sides ξ k‖ := by
  fin_cases k
  · exact Complex.norm_conj _
  · exact Complex.norm_conj _
  · change ‖-(conj ξ.1 + conj ξ.2)‖ = ‖-(ξ.1 + ξ.2)‖
    rw [← map_add, norm_neg, norm_neg, Complex.norm_conj]

/-- The mirror image has the opposite orientation. -/
theorem area_mirror (ξ : ℂ × ℂ) : area (mirror ξ) = -area ξ := by
  simp [area, mirror]
  ring

/-- A triangle of the form that belongs to a point of the pillow. -/
def lift (x : Pillow) : {ξ : ℂ × ℂ // ξ ≠ 0} :=
  if 0 ≤ x.1.2 then ⟨triangle (base x).1, triangle_ne_zero (base x)⟩ else
    ⟨mirror (triangle (base x).1), mirror_ne_zero (triangle_ne_zero (base x))⟩

/-- The triangle of a point has the right form. -/
theorem weight_triangle (w : stdSimplex ℝ (Fin 3)) :
    weight ⟨triangle w.1, triangle_ne_zero w⟩ = w := by
  obtain ⟨c, hc, h1, -⟩ := triangle_spec w
  refine Subtype.ext (funext fun k => ?_)
  have h2 : perimeter (triangle w.1) = 2 * c := by
    rw [perimeter]
    simp only [h1, ← Finset.sum_mul, Finset.sum_sub_distrib, w.2.2]
    norm_num
  simp only [weight, h1, h2]
  field_simp
  ring

/-- The mirror image lies over the same point. -/
theorem weight_mirror (ξ : {ξ : ℂ × ℂ // ξ ≠ 0}) :
    weight ⟨mirror ξ.1, mirror_ne_zero ξ.2⟩ = weight ξ :=
  Subtype.ext (funext fun k => by simp only [weight, perimeter, norm_sides_mirror])

/-- Each point of the pillow is the form of its triangle. -/
theorem shape_lift (x : Pillow) : shape (lift x) = x := by
  have h0 := abs_eq_least x
  have h1 := weight_triangle (base x)
  obtain ⟨-, -, -, h2⟩ := triangle_spec (base x)
  unfold lift
  split_ifs with h
  · refine Subtype.ext (Prod.ext (congrArg Subtype.val h1) ?_)
    simp only [shape, h1]
    exact (if_pos h2).trans (h0.symm.trans (abs_of_nonneg h))
  · have h3 := (weight_mirror ⟨triangle (base x).1, triangle_ne_zero (base x)⟩).trans h1
    refine Subtype.ext (Prod.ext (congrArg Subtype.val h3) ?_)
    have h4 : area (triangle (base x).1) ≠ 0 := fun h4 => by
      have h5 := (least_weight_eq_zero_iff ⟨triangle (base x).1, triangle_ne_zero (base x)⟩).2 h4
      rw [h1] at h5
      exact h (abs_eq_zero.1 (h0.trans h5)).ge
    simp only [shape, h3, area_mirror]
    refine (if_neg ?_).trans ?_
    · rw [neg_nonneg, not_le]
      exact h2.lt_of_ne' h4
    · rw [show least (base x).1 = |x.1.2| from h0.symm, abs_of_neg (not_le.1 h), neg_neg]

/-- A linear combination of two pairs. -/
def combine (p q ξ : ℂ × ℂ) : ℂ × ℂ := ξ.1 • p + ξ.2 • q

/-- The determinant is multiplicative. -/
theorem cross_combine (p q ξ η : ℂ × ℂ) :
    cross (combine p q ξ) (combine p q η) = cross p q * cross ξ η := by
  simp only [cross, combine, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A linear map with a determinant other than zero is injective. -/
theorem combine_ne_zero {p q ξ : ℂ × ℂ} (h : cross p q ≠ 0) (hξ : ξ ≠ 0) : combine p q ξ ≠ 0 :=
  fun h' => by
  have h1 : ∀ η, cross ξ η = 0 := fun η => by
    have h2 := cross_combine p q ξ η
    rw [h', cross, Prod.fst_zero, Prod.snd_zero, zero_mul, zero_mul, sub_zero, eq_comm,
      mul_eq_zero, or_iff_right h] at h2
    exact h2
  refine hξ (Prod.ext ?_ ?_)
  · simpa [cross] using h1 (0, 1)
  · simpa [cross] using h1 (1, 0)

/-- The pillow is moved by a linear map of the plane of forms. -/
def warp (p q : ℂ × ℂ) (h : cross p q ≠ 0) (x : Pillow) : Pillow :=
  shape ⟨combine p q (lift x).1, combine_ne_zero h (lift x).2⟩

/-- The map can be computed with any triangle of the form. -/
theorem warp_shape {p q : ℂ × ℂ} (h : cross p q ≠ 0) (ξ : {ξ : ℂ × ℂ // ξ ≠ 0}) :
    warp p q h (shape ξ) = shape ⟨combine p q ξ.1, combine_ne_zero h ξ.2⟩ := by
  rw [warp, shape_eq_iff, cross_combine, (shape_eq_iff _ _).1 (shape_lift (shape ξ)),
    mul_zero]

/-- The map of the pillow is bijective. -/
theorem bijective_warp {p q : ℂ × ℂ} (h : cross p q ≠ 0) : Function.Bijective (warp p q h) := by
  constructor
  · intro x y hxy
    rw [warp, warp, shape_eq_iff, cross_combine, mul_eq_zero, or_iff_right h,
      ← shape_eq_iff, shape_lift, shape_lift] at hxy
    exact hxy
  · intro y
    have h1 : combine p q (cross (lift y).1 q, cross p (lift y).1) = cross p q • (lift y).1 := by
      apply Prod.ext <;> simp [combine, cross] <;> ring
    have h2 : (cross (lift y).1 q, cross p (lift y).1) ≠ 0 := fun h2 => by
      rw [h2] at h1
      refine smul_ne_zero h (lift y).2 (h1.symm.trans ?_)
      simp [combine]
    have h3 : (⟨combine p q _, combine_ne_zero h h2⟩ : {ξ : ℂ × ℂ // ξ ≠ 0}) =
        ⟨cross p q • (lift y).1, smul_ne_zero h (lift y).2⟩ := Subtype.ext h1
    exact ⟨shape ⟨_, h2⟩, by rw [warp_shape, h3, shape_smul, shape_lift]⟩

/-- The map of the pillow depends continuously on the linear map. -/
theorem continuous_warp {T : Type*} [TopologicalSpace T] {p q : T → ℂ × ℂ} (hp : Continuous p)
    (hq : Continuous q) (h : ∀ t, cross (p t) (q t) ≠ 0) :
    Continuous fun x : T × Pillow => warp (p x.1) (q x.1) (h x.1) x.2 := by
  have hu : Continuous fun x : T × Pillow => triangle (base x.2).1 :=
    continuous_triangle.comp (continuous_subtype_val.comp continuous_snd).fst
  have hm : Continuous fun x : T × Pillow => mirror (triangle (base x.2).1) :=
    (Complex.continuous_conj.comp hu.fst).prodMk (Complex.continuous_conj.comp hu.snd)
  have hc : ∀ f : T × Pillow → ℂ × ℂ, Continuous f →
      Continuous fun x => combine (p x.1) (q x.1) (f x) := fun f hf =>
    (hf.fst.smul (hp.comp continuous_fst)).add (hf.snd.smul (hq.comp continuous_fst))
  have h1 : (fun x : T × Pillow => warp (p x.1) (q x.1) (h x.1) x.2) = fun x =>
      if 0 ≤ x.2.1.2 then shape ⟨combine (p x.1) (q x.1) (triangle (base x.2).1),
        combine_ne_zero (h x.1) (triangle_ne_zero _)⟩ else
      shape ⟨combine (p x.1) (q x.1) (mirror (triangle (base x.2).1)),
        combine_ne_zero (h x.1) (mirror_ne_zero (triangle_ne_zero _))⟩ := funext fun x => by
    simp only [warp, lift]
    split_ifs <;> rfl
  rw [h1]
  refine Continuous.if_le (continuous_shape.comp ((hc _ hu).subtype_mk _))
    (continuous_shape.comp ((hc _ hm).subtype_mk _)) continuous_const
    (continuous_subtype_val.comp continuous_snd).snd fun x hx => ?_
  rw [shape_eq_iff, cross_combine, cross_mirror]
  have h2 := (least_weight_eq_zero_iff ⟨triangle (base x.2).1, triangle_ne_zero _⟩).1 (by
    rw [weight_triangle]
    exact (abs_eq_least x.2).symm.trans (abs_eq_zero.2 hx.symm))
  simp only [h2, Complex.ofReal_zero, mul_zero]

/-- The least number does not depend on the order. -/
theorem least_comp (w : Fin 3 → ℝ) (s : Equiv.Perm (Fin 3)) : least (w ∘ s) = least w := by
  obtain ⟨j, hj⟩ := exists_eq_least w
  obtain ⟨k, hk⟩ := exists_eq_least (w ∘ s)
  refine le_antisymm ?_ ((least_le w (s k)).trans_eq hk)
  have h := least_le (w ∘ s) (s.symm j)
  rwa [Function.comp_apply, Equiv.apply_symm_apply, hj] at h

/-- The height of a form. -/
theorem height_shape (ξ : {ξ : ℂ × ℂ // ξ ≠ 0}) :
    (shape ξ).1.2 = SignType.sign (area ξ.1) * least (weight ξ).1 := by
  simp only [shape]
  split_ifs with h
  · obtain h | h := h.lt_or_eq
    · simp [sign_pos h]
    · simp [(least_weight_eq_zero_iff ξ).2 h.symm]
  · simp [sign_neg (not_le.1 h)]

/-- The triangle with the sides in another order. -/
def permute (s : Equiv.Perm (Fin 3)) (ξ : ℂ × ℂ) : ℂ × ℂ :=
  (sides ξ (s.symm 0), sides ξ (s.symm 1))

/-- The sides add up to zero. -/
theorem sum_sides (ξ : ℂ × ℂ) : ∑ k, sides ξ k = 0 := by
  rw [Fin.sum_univ_three]
  exact add_neg_cancel _

/-- The sides in another order. -/
theorem sides_permute (s : Equiv.Perm (Fin 3)) (ξ : ℂ × ℂ) (k : Fin 3) :
    sides (permute s ξ) k = sides ξ (s.symm k) := by
  fin_cases k
  · rfl
  · rfl
  · have h := (Equiv.sum_comp s.symm (sides ξ)).trans (sum_sides ξ)
    rw [Fin.sum_univ_three] at h
    exact (eq_neg_of_add_eq_zero_right h).symm

/-- The six permutations of the corners. -/
theorem perm_cases (s : Equiv.Perm (Fin 3)) : (s.symm 0, s.symm 1, Equiv.Perm.sign s) ∈
    [((0 : Fin 3), (1 : Fin 3), (1 : ℤˣ)), (1, 2, 1), (2, 0, 1), (0, 2, -1), (2, 1, -1),
      (1, 0, -1)] := by
  revert s
  decide

/-- Odd permutations of the sides change the orientation. -/
theorem area_permute (s : Equiv.Perm (Fin 3)) (ξ : ℂ × ℂ) :
    area (permute s ξ) = (Equiv.Perm.sign s : ℤ) * area ξ := by
  have h := perm_cases s
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨h₀, h₁, h⟩ | ⟨h₀, h₁, h⟩ | ⟨h₀, h₁, h⟩ | ⟨h₀, h₁, h⟩ | ⟨h₀, h₁, h⟩ |
    ⟨h₀, h₁, h⟩ <;> simp [permute, h₀, h₁, h, sides, area] <;> ring

/-- The determinant of a permutation of the sides is its sign. -/
theorem cross_permute (s : Equiv.Perm (Fin 3)) (ξ η : ℂ × ℂ) :
    cross (permute s ξ) (permute s η) = (Equiv.Perm.sign s : ℤ) * cross ξ η := by
  have h := perm_cases s
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨h₀, h₁, h⟩ | ⟨h₀, h₁, h⟩ | ⟨h₀, h₁, h⟩ | ⟨h₀, h₁, h⟩ | ⟨h₀, h₁, h⟩ |
    ⟨h₀, h₁, h⟩ <;> simp [permute, h₀, h₁, h, sides, cross] <;> ring

/-- A triangle with its sides in another order is not zero. -/
theorem permute_ne_zero (s : Equiv.Perm (Fin 3)) {ξ : ℂ × ℂ} (h : ξ ≠ 0) : permute s ξ ≠ 0 :=
  fun h' => (perimeter_pos h).ne' (by
    rw [perimeter, ← Equiv.sum_comp s.symm]
    simp only [← sides_permute, h']
    rw [← perimeter, perimeter_eq]
    simp)

/-- A turn of the pillow permutes the sides of the triangles. -/
theorem turn_shape (s : Equiv.Perm (Fin 3)) (ξ : {ξ : ℂ × ℂ // ξ ≠ 0}) :
    turn s (shape ξ) = shape ⟨permute s ξ.1, permute_ne_zero s ξ.2⟩ := by
  have hw : (weight ⟨permute s ξ.1, permute_ne_zero s ξ.2⟩).1 = (weight ξ).1 ∘ s.symm := by
    have hp : perimeter (permute s ξ.1) = perimeter ξ.1 := by
      simp only [perimeter, sides_permute]
      exact Equiv.sum_comp s.symm fun k => ‖sides ξ.1 k‖
    exact funext fun k => by simp only [weight, hp, sides_permute, Function.comp_apply]
  refine Subtype.ext (Prod.ext hw.symm ?_)
  rw [height_shape, hw, least_comp, area_permute]
  change ((Equiv.Perm.sign s : ℤ) : ℝ) * (shape ξ).1.2 = _
  rw [height_shape]
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h, Left.sign_neg]

/-- To permute the sides is linear. -/
theorem combine_permute (s : Equiv.Perm (Fin 3)) (ξ : ℂ × ℂ) :
    combine (permute s (1, 0)) (permute s (0, 1)) ξ = permute s ξ := by
  have h : ∀ k, ξ.1 * sides (1, 0) k + ξ.2 * sides (0, 1) k = sides ξ k := fun k => by
    fin_cases k
    · simp [sides]
    · simp [sides]
    · change ξ.1 * -(1 + 0) + ξ.2 * -(0 + 1) = -(ξ.1 + ξ.2)
      ring
  exact Prod.ext (h _) (h _)

/-- A turn of the pillow comes from a linear map. -/
theorem turn_eq_warp (s : Equiv.Perm (Fin 3)) : ∃ p q h, turn s = warp p q h := by
  refine ⟨permute s (1, 0), permute s (0, 1), ?_, funext fun x => ?_⟩
  · rw [cross_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h, cross]
  · conv_lhs => rw [← shape_lift x]
    simp only [turn_shape, warp, combine_permute]

/-- The degenerate triangles at the corners. -/
def tip : Fin 3 → ℂ × ℂ := ![(0, 1), (1, 0), (1, -1)]

/-- Over a corner of the triangle lies a single point. -/
theorem eq_corner {x : Pillow} {k : Fin 3} (h : x.1.1 = Pi.single k 1) : x = corner k := by
  refine Subtype.ext (Prod.ext h (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))))
  have h' : ∀ k : Fin 3, k + 1 ≠ k := by decide
  exact (x.2.1 (k + 1)).trans_eq (by rw [h, Pi.single_eq_of_ne (h' k)])

/-- The degenerate triangles are not zero. -/
theorem tip_ne_zero (k : Fin 3) : tip k ≠ 0 := by
  fin_cases k <;> simp [tip]

/-- Their forms are the corners. -/
theorem shape_tip (k : Fin 3) : shape ⟨tip k, tip_ne_zero k⟩ = corner k := by
  refine eq_corner (funext fun j => ?_)
  change 1 - 2 * ‖sides (tip k) j‖ / perimeter (tip k) = _
  rw [perimeter_eq]
  fin_cases k <;> fin_cases j <;> norm_num [tip, sides, Pi.single_apply]

/-- **Three points determine the map.** -/
theorem warp_congr {p q p' q' : ℂ × ℂ} (h : cross p q ≠ 0) (h' : cross p' q' ≠ 0)
    (hc : ∀ k, warp p q h (corner k) = warp p' q' h' (corner k)) : warp p q h = warp p' q' h' := by
  have h1 : ∀ k, cross (combine p q (tip k)) (combine p' q' (tip k)) = 0 := fun k => by
    have h2 := hc k
    rwa [← shape_tip, warp_shape, warp_shape, shape_eq_iff] at h2
  have h2 := h1 0
  have h3 := h1 1
  have h4 := h1 2
  simp only [tip, combine, cross, Matrix.cons_val, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h2 h3 h4
  refine funext fun x => (shape_eq_iff _ _).2 ?_
  simp only [combine, cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  obtain ⟨⟨a, b⟩, -⟩ := lift x
  linear_combination (b ^ 2 + a * b) * h2 + (a ^ 2 + a * b) * h3 - a * b * h4

/-- **A braid of three strands over the pillow is straightened by an isotopy of the pillow**, which
ends with the turn of the corners. -/
theorem exists_isotopy_of_braid (s : Equiv.Perm (Fin 3)) (β : Fin 3 → C(I, stdSimplex ℝ (Fin 3)))
    (hβ : ∀ t, Function.Injective fun k => β k t)
    (h₀ : ∀ k, (β k 0).1 = Pi.single k 1) (h₁ : ∀ k, (β k 1).1 = Pi.single (s k) 1) :
    ∃ Ψ : I × Pillow ≃ₜ I × Pillow, (∀ y, (Ψ y).1 = y.1) ∧ (∀ x, Ψ (0, x) = (0, x)) ∧
      (∀ x, Ψ (1, x) = (1, turn s x)) ∧
      ∀ t k, (Ψ (t, corner k)).2.1.1 = (β k t).1 ∧ 0 ≤ (Ψ (t, corner k)).2.1.2 := by
  let v : Fin 3 → I → ℂ × ℂ := fun k t => triangle (β k t).1
  have hv : ∀ k, Continuous (v k) := fun k =>
    continuous_triangle.comp (continuous_subtype_val.comp (β k).continuous)
  have hv' : ∀ j k t, j ≠ k → cross (v j t) (v k t) ≠ 0 := fun j k t hjk h => hjk (hβ t (by
    have h1 := (shape_eq_iff ⟨_, triangle_ne_zero (β j t)⟩ ⟨_, triangle_ne_zero (β k t)⟩).2 h
    have h2 := congrArg (fun x : Pillow => x.1.1) h1
    have h3 := Subtype.ext (a1 := weight _) (a2 := weight _) h2
    rwa [weight_triangle, weight_triangle] at h3))
  let p : I → ℂ × ℂ := fun t => cross (v 0 t) (v 2 t) • v 1 t
  let q : I → ℂ × ℂ := fun t => cross (v 1 t) (v 2 t) • v 0 t
  have hx : ∀ j k, Continuous fun t => cross (v j t) (v k t) := fun j k =>
    ((hv j).fst.mul (hv k).snd).sub ((hv j).snd.mul (hv k).fst)
  have hpq : ∀ t, cross (p t) (q t) ≠ 0 := fun t => by
    have h : cross (p t) (q t) =
        cross (v 0 t) (v 2 t) * cross (v 1 t) (v 2 t) * cross (v 1 t) (v 0 t) := by
      simp only [p, q, cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (hv' _ _ t (by decide)) (hv' _ _ t (by decide)))
      (hv' _ _ t (by decide))
  let f : I → Pillow → Pillow := fun t => warp (p t) (q t) (hpq t)
  have hf : ∀ t k, f t (corner k) = shape ⟨v k t, triangle_ne_zero _⟩ := fun t k => by
    rw [← shape_tip]
    refine (warp_shape (hpq t) _).trans ((shape_eq_iff _ _).2 ?_)
    fin_cases k <;> simp [tip, combine, cross, p, q] <;> ring
  have hf' : ∀ t k, (f t (corner k)).1.1 = (β k t).1 := fun t k => by
    rw [hf]
    exact congrArg Subtype.val (weight_triangle (β k t))
  have he : ∀ t s, (∀ k, (β k t).1 = Pi.single (s k) 1) → f t = turn s := fun t s h => by
    obtain ⟨p', q', h', e⟩ := turn_eq_warp s
    rw [e]
    refine warp_congr _ _ fun k => ?_
    rw [← e, turn_corner]
    exact eq_corner ((hf' t k).trans (h k))
  have hb : Function.Bijective fun y : I × Pillow => (y.1, f y.1 y.2) := by
    constructor
    · rintro ⟨t, x⟩ ⟨t', x'⟩ h
      obtain ⟨rfl, h⟩ := Prod.mk.inj h
      exact congrArg (Prod.mk t) ((bijective_warp (hpq t)).1 h)
    · rintro ⟨t, y⟩
      obtain ⟨x, hx⟩ := (bijective_warp (hpq t)).2 y
      exact ⟨(t, x), congrArg (Prod.mk t) hx⟩
  have hc : Continuous (Equiv.ofBijective _ hb) := continuous_fst.prodMk
    (continuous_warp ((hx 0 2).smul (hv 1)) ((hx 1 2).smul (hv 0)) hpq)
  refine ⟨hc.homeoOfEquivCompactToT2, fun _ => rfl, fun x => congrArg (Prod.mk 0) ?_,
    fun x => congrArg (Prod.mk 1) ?_, fun t k => ⟨hf' t k, ?_⟩⟩
  · exact (congrFun (he 0 1 h₀) x).trans (turn_one x)
  · exact congrFun (he 1 s h₁) x
  · change 0 ≤ (f t (corner k)).1.2
    rw [hf, ← area_nonneg_iff]
    exact (triangle_spec (β k t)).choose_spec.2.2

end FundamentalShadowLink.Pillow
