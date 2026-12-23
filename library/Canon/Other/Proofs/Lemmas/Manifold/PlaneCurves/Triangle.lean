import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Winding
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.IntervalCases

/-!
# Triangles in the plane

Affine coordinates of a triangle with vertices `u`, `v`, `w` measured from `v`, and the winding of
its boundary: nonzero inside and zero outside.
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology ComplexConjugate

namespace Canon.PlanePolygon

/-- The determinant of two plane vectors. -/
def cross (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

lemma cross_swap (a b : ℂ) : cross b a = -cross a b := by simp [cross]; ring

variable (u v w : ℂ)

/-- The coordinate along `u - v` from `v`. -/
def coordU (q : ℂ) : ℝ := cross (q - v) (w - v) / cross (u - v) (w - v)

/-- The coordinate along `w - v` from `v`. -/
def coordW (q : ℂ) : ℝ := cross (u - v) (q - v) / cross (u - v) (w - v)

/-- The coordinate of the corner `v`, which vanishes on the opposite side. -/
def coordV (q : ℂ) : ℝ := 1 - coordU u v w q - coordW u v w q

/-- The closed triangle with the vertices `u`, `v`, `w`. -/
def triangle : Set ℂ := {q | 0 ≤ coordU u v w q ∧ 0 ≤ coordW u v w q ∧ 0 ≤ coordV u v w q}

/-- The open triangle with the vertices `u`, `v`, `w`. -/
def openTriangle : Set ℂ := {q | 0 < coordU u v w q ∧ 0 < coordW u v w q ∧ 0 < coordV u v w q}

variable {u v w}

/-- A point is recovered from its coordinates. -/
lemma eq_add_coord (h : cross (u - v) (w - v) ≠ 0) (q : ℂ) :
    q = v + (coordU u v w q : ℂ) * (u - v) + (coordW u v w q : ℂ) * (w - v) := by
  have key : ∀ D : ℝ, D = cross (u - v) (w - v) → (D : ℂ) * (q - v) =
      (cross (q - v) (w - v) : ℂ) * (u - v) + (cross (u - v) (q - v) : ℂ) * (w - v) := by
    rintro D rfl
    apply Complex.ext <;> simp [cross] <;> ring
  have hk := key _ rfl
  have h' : (cross (u - v) (w - v) : ℂ) ≠ 0 := by exact_mod_cast h
  simp only [coordU, coordW, ofReal_div]
  field_simp
  linear_combination hk

lemma coordU_combo (p d : ℂ) (t : ℝ) : coordU u v w (p + (t : ℂ) * (d - p)) =
    (1 - t) * coordU u v w p + t * coordU u v w d := by
  simp only [coordU, cross, mul_div_assoc', ← add_div]
  congr 1
  simp
  ring

lemma coordW_combo (p d : ℂ) (t : ℝ) : coordW u v w (p + (t : ℂ) * (d - p)) =
    (1 - t) * coordW u v w p + t * coordW u v w d := by
  simp only [coordW, cross, mul_div_assoc', ← add_div]
  congr 1
  simp
  ring

lemma coordV_combo (p d : ℂ) (t : ℝ) : coordV u v w (p + (t : ℂ) * (d - p)) =
    (1 - t) * coordV u v w p + t * coordV u v w d := by
  simp only [coordV, coordU_combo, coordW_combo]
  ring

lemma coord_corner_u (h : cross (u - v) (w - v) ≠ 0) :
    coordU u v w u = 1 ∧ coordW u v w u = 0 ∧ coordV u v w u = 0 := by
  have : coordU u v w u = 1 ∧ coordW u v w u = 0 :=
    ⟨div_self h, by simp [coordW, cross, mul_comm]⟩
  exact ⟨this.1, this.2, by simp [coordV, this]⟩

lemma coord_corner_v : coordU u v w v = 0 ∧ coordW u v w v = 0 ∧ coordV u v w v = 1 := by
  simp [coordU, coordW, coordV, cross]

lemma coord_corner_w (h : cross (u - v) (w - v) ≠ 0) :
    coordU u v w w = 0 ∧ coordW u v w w = 1 ∧ coordV u v w w = 0 := by
  have : coordU u v w w = 0 ∧ coordW u v w w = 1 :=
    ⟨by simp [coordU, cross, mul_comm], div_self h⟩
  exact ⟨this.1, this.2, by simp [coordV, this]⟩

/-- The coordinates of an affine combination of the three corners. -/
lemma coord_add (h : cross (u - v) (w - v) ≠ 0) (a b : ℝ) :
    coordU u v w (v + (a : ℂ) * (u - v) + (b : ℂ) * (w - v)) = a ∧
      coordW u v w (v + (a : ℂ) * (u - v) + (b : ℂ) * (w - v)) = b := by
  constructor
  · rw [coordU, div_eq_iff h]
    simp [cross]
    ring
  · rw [coordW, div_eq_iff h]
    simp [cross]
    ring

/-- A point without a component along `w - v` is on the side from `v` to `u`. -/
lemma mem_segment_of_coordW_eq_zero (h : cross (u - v) (w - v) ≠ 0) {q : ℂ}
    (hW : coordW u v w q = 0) (h1 : 0 ≤ coordU u v w q) (h2 : coordU u v w q ≤ 1) :
    q ∈ segment ℝ v u := by
  rw [segment_eq_image']
  refine ⟨coordU u v w q, ⟨h1, h2⟩, ?_⟩
  conv_rhs => rw [eq_add_coord h q, hW]
  simp [Complex.real_smul]

/-- A point without a component along `u - v` is on the side from `v` to `w`. -/
lemma mem_segment_of_coordU_eq_zero (h : cross (u - v) (w - v) ≠ 0) {q : ℂ}
    (hU : coordU u v w q = 0) (h1 : 0 ≤ coordW u v w q) (h2 : coordW u v w q ≤ 1) :
    q ∈ segment ℝ v w := by
  rw [segment_eq_image']
  refine ⟨coordW u v w q, ⟨h1, h2⟩, ?_⟩
  conv_rhs => rw [eq_add_coord h q, hU]
  simp [Complex.real_smul]

lemma continuous_coord : Continuous (coordU u v w) ∧ Continuous (coordW u v w) := by
  constructor <;> (first | unfold coordU | unfold coordW) <;> unfold cross <;>
    exact Continuous.div_const (by fun_prop) _

lemma isClosed_triangle : IsClosed (triangle u v w) := by
  obtain ⟨hU, hW⟩ := continuous_coord (u := u) (v := v) (w := w)
  exact (isClosed_le continuous_const hU).inter ((isClosed_le continuous_const hW).inter
    (isClosed_le continuous_const ((continuous_const.sub hU).sub hW)))

lemma openTriangle_subset : openTriangle u v w ⊆ triangle u v w :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

lemma convex_triangle : Convex ℝ (triangle u v w) := by
  intro x hx y hy a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  rw [show (1 - b) • x + b • y = x + (b : ℂ) * (y - x) by
    simp [Complex.real_smul]; ring]
  exact ⟨by rw [coordU_combo]; nlinarith [hx.1, hy.1],
    by rw [coordW_combo]; nlinarith [hx.2.1, hy.2.1],
    by rw [coordV_combo]; nlinarith [hx.2.2, hy.2.2]⟩

/-- The side opposite `v` lies in the triangle. -/
lemma segment_subset_triangle (h : cross (u - v) (w - v) ≠ 0) :
    segment ℝ w u ⊆ triangle u v w := by
  have hu := coord_corner_u h
  have hw := coord_corner_w h
  refine convex_triangle.segment_subset ?_ ?_
  · exact ⟨hw.1.ge, by rw [hw.2.1]; norm_num, hw.2.2.ge⟩
  · exact ⟨by rw [hu.1]; norm_num, hu.2.1.ge, hu.2.2.ge⟩

/-- The sides at `v` lie in the triangle. -/
lemma segment_left_subset_triangle (h : cross (u - v) (w - v) ≠ 0) :
    segment ℝ u v ⊆ triangle u v w := by
  have hu := coord_corner_u h
  have hv := coord_corner_v (u := u) (v := v) (w := w)
  refine convex_triangle.segment_subset ?_ ?_
  · exact ⟨by rw [hu.1]; norm_num, hu.2.1.ge, hu.2.2.ge⟩
  · exact ⟨hv.1.ge, hv.2.1.ge, by rw [hv.2.2]; norm_num⟩

/-- The sides at `v` lie in the triangle. -/
lemma segment_right_subset_triangle (h : cross (u - v) (w - v) ≠ 0) :
    segment ℝ v w ⊆ triangle u v w := by
  have hw := coord_corner_w h
  have hv := coord_corner_v (u := u) (v := v) (w := w)
  refine convex_triangle.segment_subset ?_ ?_
  · exact ⟨hv.1.ge, hv.2.1.ge, by rw [hv.2.2]; norm_num⟩
  · exact ⟨hw.1.ge, by rw [hw.2.1]; norm_num, hw.2.2.ge⟩

/-- The angle under which a side is seen is positive on the positive side of it. -/
lemma angle_pos_iff {a b q : ℂ} : 0 < cross (a - q) (b - q) → 0 < angle a b q := fun hc => by
  have ha : 0 < normSq (a - q) := normSq_pos.2 fun e => by simp [cross, e] at hc
  have : 0 < ((b - q) / (a - q)).im := by
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ ha
    simp only [cross] at hc
    linarith
  exact arg_nonneg_iff.2 this.le |>.lt_of_ne fun e =>
    this.ne' (arg_eq_zero_iff.1 e.symm).2

/-- The angle under which a side is seen is negative on the negative side of it. -/
lemma angle_neg_iff {a b q : ℂ} : cross (a - q) (b - q) < 0 → angle a b q < 0 := fun hc => by
  have ha : 0 < normSq (a - q) := normSq_pos.2 fun e => by simp [cross, e] at hc
  refine arg_neg_iff.2 ?_
  rw [Complex.div_im, ← sub_div]
  refine div_neg_of_neg_of_pos ?_ ha
  simp only [cross] at hc
  linarith

/-- The sum of the three angles under which the sides are seen. -/
def triangleWinding (u v w q : ℂ) : ℝ := angle u v q + angle v w q + angle w u q

/-- The boundary of a triangle winds round the points inside. -/
lemma triangleWinding_ne_zero {q : ℂ} (hq : q ∈ openTriangle u v w) :
    triangleWinding u v w q ≠ 0 := by
  obtain ⟨hU, hW, hV⟩ := hq
  have h : cross (u - v) (w - v) ≠ 0 := fun e => by simp [coordU, e] at hU
  set D := cross (u - v) (w - v) with hD
  have e1 : cross (u - q) (v - q) = -(coordW u v w q) * D := by
    rw [coordW, ← hD, neg_mul, div_mul_cancel₀ _ h]
    simp [cross]; ring
  have e2 : cross (v - q) (w - q) = -(coordU u v w q) * D := by
    rw [coordU, ← hD, neg_mul, div_mul_cancel₀ _ h]
    simp [cross]; ring
  have e3 : cross (w - q) (u - q) = -(coordV u v w q) * D := by
    rw [coordV, coordU, coordW, ← hD, neg_mul, sub_mul, sub_mul, one_mul,
      div_mul_cancel₀ _ h, div_mul_cancel₀ _ h, hD]
    simp [cross]; ring
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have a1 := angle_pos_iff (a := u) (b := v) (q := q) (by rw [e1]; nlinarith)
    have a2 := angle_pos_iff (a := v) (b := w) (q := q) (by rw [e2]; nlinarith)
    have a3 := angle_pos_iff (a := w) (b := u) (q := q) (by rw [e3]; nlinarith)
    exact (by unfold triangleWinding; linarith : 0 < triangleWinding u v w q).ne'
  · have a1 := angle_neg_iff (a := u) (b := v) (q := q) (by rw [e1]; nlinarith)
    have a2 := angle_neg_iff (a := v) (b := w) (q := q) (by rw [e2]; nlinarith)
    have a3 := angle_neg_iff (a := w) (b := u) (q := q) (by rw [e3]; nlinarith)
    exact (by unfold triangleWinding; linarith : triangleWinding u v w q < 0).ne

/-- The triangle as a polygon of period three. -/
def triPolygon (u v w : ℂ) (i : ℤ) : ℂ :=
  if i % 3 = 0 then u else if i % 3 = 1 then v else w

lemma winding_triPolygon (q : ℂ) :
    winding 3 (triPolygon u v w) q = triangleWinding u v w q := by
  simp [winding, Finset.sum_range_succ, triPolygon, triangleWinding]

/-- The boundary of a triangle does not wind round the points outside. -/
lemma triangleWinding_eq_zero (h : cross (u - v) (w - v) ≠ 0) {q : ℂ}
    (hq : q ∉ triangle u v w) : triangleWinding u v w q = 0 := by
  set c : ℂ := v + ((1 / 3 : ℝ) : ℂ) * (u - v) + ((1 / 3 : ℝ) : ℂ) * (w - v) with hc
  obtain ⟨cU, cW⟩ := coord_add h (1 / 3) (1 / 3)
  rw [← hc] at cU cW
  have hcT : c ∈ triangle u v w :=
    ⟨by rw [cU]; norm_num, by rw [cW]; norm_num, by simp only [coordV, cU, cW]; norm_num⟩
  have hne : q - c ≠ 0 := sub_ne_zero.2 fun e => hq (e ▸ hcT)
  rw [← winding_triPolygon]
  refine winding_eq_zero_of_ray (by simp [triPolygon]) hne fun t ht hmem => hq ?_
  have hT : q + t * (q - c) ∈ triangle u v w := by
    obtain ⟨i, ⟨hi0, hi3⟩, hi⟩ := mem_boundary.1 hmem
    rw [edge_eq_segment] at hi
    push_cast at hi3
    interval_cases i <;> simp [triPolygon] at hi
    · exact segment_left_subset_triangle h hi
    · exact segment_right_subset_triangle h hi
    · exact segment_subset_triangle h hi
  refine convex_triangle.segment_subset hT hcT ?_
  rw [segment_eq_image']
  refine ⟨t / (1 + t), ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩, ?_⟩
  simp only [Complex.real_smul]
  push_cast
  have : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 + t ≠ 0)
  field_simp
  ring

/-- The open triangle is connected. -/
lemma isPreconnected_openTriangle : IsPreconnected (openTriangle u v w) := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
  obtain rfl : a = 1 - b := by linarith
  rw [show (1 - b) • x + b • y = x + (b : ℂ) * (y - x) by simp [Complex.real_smul]; ring]
  rcases hb.eq_or_lt with hb0 | hb0
  · simpa [← hb0] using hx
  exact ⟨by rw [coordU_combo]; nlinarith [hx.1, hy.1],
    by rw [coordW_combo]; nlinarith [hx.2.1, hy.2.1],
    by rw [coordV_combo]; nlinarith [hx.2.2, hy.2.2]⟩

/-- Every point of a triangle is near points inside it. -/
lemma triangle_subset_closure (h : cross (u - v) (w - v) ≠ 0) :
    triangle u v w ⊆ closure (openTriangle u v w) := fun p hp => by
  set c : ℂ := v + ((1 / 3 : ℝ) : ℂ) * (u - v) + ((1 / 3 : ℝ) : ℂ) * (w - v) with hc
  obtain ⟨cU, cW⟩ := coord_add h (1 / 3) (1 / 3)
  rw [← hc] at cU cW
  have cV : coordV u v w c = 1 / 3 := by simp only [coordV, cU, cW]; norm_num
  have hlim : Tendsto (fun s : ℝ => p + (s : ℂ) * (c - p)) (𝓝[Ioi 0] 0) (𝓝 p) :=
    ((by fun_prop : Continuous fun s : ℝ => p + (s : ℂ) * (c - p)).tendsto' 0 p
      (by simp)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s ⟨hs, hs1⟩
  exact ⟨by rw [coordU_combo, cU]; nlinarith [hp.1],
    by rw [coordW_combo, cW]; nlinarith [hp.2.1],
    by rw [coordV_combo, cV]; nlinarith [hp.2.2]⟩

end Canon.PlanePolygon

end
