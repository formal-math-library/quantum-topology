/-
Existence of sawteeth on the negative edges of polygonal links.
-/
import Canon.Lemmas.PLMarkov.Defs
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Existence of sawteeth

A segment `A B` that runs clockwise about the vertical axis, such as a negative edge of a
polygonal link, can be replaced by a sawtooth (`PolyLink.IsSawtooth`): a broken line
`A D₁ x₁ D₂ x₂ … D B` whose edges run counterclockwise, where the triangles `x_{j-1} x_j D_j`
meet the link only in the segment and meet each other only in points of the segment. This file
proves that sawteeth exist.

The teeth are thin triangles that reach from a short piece of the segment to a point just
beyond the axis. For a point `x` of the segment, all but finitely many points `q` of the axis
are targets: the segment from `x` to `q` meets no edge of the link that does not pass through
`x`. Then the triangles with a base near `x` and an apex near `q` are free, the segment is
covered by finitely many such neighbourhoods, and different targets for different teeth put the
triangles into different half-planes through the line `A B`.

## Main definitions

* `PolyLink.axisPt h`: the point of the axis at the height `h`.
* `PolyLink.InHalfPlane A B q D`: the point `D` lies in the open half-plane, bounded by the line
  through `A` and `B`, that contains `q`.

## Main results

* `PolyLink.exists_sawtooth_of_local`: the assembly of a sawtooth, for an arbitrary condition on
  teeth that holds locally: near every point of the segment, for all apexes near one axis point.
* `PolyLink.exists_local_of_disjoint`, `PolyLink.exists_local_segments`: the local condition for
  the teeth that meet finitely many given segments only in their bases: for a given target, and
  for all targets but finitely many.
* `PolyLink.exists_isSawtooth`: **a segment that runs clockwise about the axis carries a
  sawtooth** with respect to a polygonal link, with prescribed base points, the other base
  points off a finite set, and the apexes off finitely many half-planes through the segment,
  off finitely many planes through the axis, and off a closed set that meets the axis in
  finitely many points.
-/

open Set

namespace PolyLink

/-! ### The axis and the half-planes through a line -/

/-- The point of the vertical axis at the height `h`. -/
noncomputable def axisPt (h : ℝ) : R3 := !₂[0, 0, h]

@[simp] theorem axisPt_zero (h : ℝ) : axisPt h 0 = 0 := by simp [axisPt]

@[simp] theorem axisPt_one (h : ℝ) : axisPt h 1 = 0 := by simp [axisPt]

@[simp] theorem axisPt_two (h : ℝ) : axisPt h 2 = h := by simp [axisPt]

theorem dist_axisPt (h h' : ℝ) : dist (axisPt h) (axisPt h') = |h - h'| := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_three, Real.dist_eq, axisPt_zero, axisPt_one, axisPt_two, sub_self,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, sq_abs]
  exact Real.sqrt_sq_eq_abs _

/-- The point `D` lies in the open half-plane, bounded by the line through `A` and `B`, that
contains the point `q`. -/
def InHalfPlane (A B q D : R3) : Prop :=
  ∃ a b : ℝ, 0 < b ∧ D - A = a • (B - A) + b • (q - A)

/-- A point of the open half-plane of `q` that lies in the open half-plane of `V`: then `q` lies
in the open half-plane of `V`. -/
theorem InHalfPlane.trans {A B q V D : R3} (hD : InHalfPlane A B q D)
    (hV : InHalfPlane A B V D) : InHalfPlane A B V q := by
  obtain ⟨a, b, hb, h1⟩ := hD
  obtain ⟨a', b', hb', h2⟩ := hV
  refine ⟨(a' - a) / b, b' / b, div_pos hb' hb, ?_⟩
  have h3 : b • (q - A) = (a' - a) • (B - A) + b' • (V - A) := by
    have : a • (B - A) + b • (q - A) = a' • (B - A) + b' • (V - A) := h1.symm.trans h2
    calc b • (q - A) = a • (B - A) + b • (q - A) - a • (B - A) := by abel
      _ = a' • (B - A) + b' • (V - A) - a • (B - A) := by rw [this]
      _ = (a' - a) • (B - A) + b' • (V - A) := by module
  have h4 : q - A = (1 / b) • (b • (q - A)) := by
    rw [smul_smul, one_div, inv_mul_cancel₀ hb.ne', one_smul]
  rw [h4, h3]
  module

/-- The line through `A` and `B`, skew to the axis, and two points of the axis at different
heights span the space: a combination of `B - A` and of the vector to the first point equals a
combination of `B - A` and of the vector to the second point only if neither axis point is
used. -/
theorem eq_zero_of_combination_eq {A B : R3} (hAB : cross2 A B ≠ 0) {h h' : ℝ} (hh : h ≠ h')
    {a b a' b' : ℝ}
    (heq : a • (B - A) + b • (axisPt h - A) = a' • (B - A) + b' • (axisPt h' - A)) :
    b = 0 ∧ b' = 0 := by
  have e0 := congrFun (congrArg (fun v : R3 => (v : Fin 3 → ℝ)) heq) 0
  have e1 := congrFun (congrArg (fun v : R3 => (v : Fin 3 → ℝ)) heq) 1
  have e2 := congrFun (congrArg (fun v : R3 => (v : Fin 3 → ℝ)) heq) 2
  simp at e0 e1 e2
  simp only [cross2] at hAB
  have haa : a = a' := by
    by_contra hne
    apply hAB
    have h3 : (a - a') * (A 0 * B 1 - A 1 * B 0) = 0 := by linear_combination A 0 * e1 - A 1 * e0
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (sub_eq_zero.1 h4) hne
    · exact h4
  subst haa
  have hbb : b = b' := by
    by_contra hne
    apply hAB
    have h3 : (b - b') * A 0 = 0 := by linear_combination -e0
    have h4 : (b - b') * A 1 = 0 := by linear_combination -e1
    have hb : b - b' ≠ 0 := sub_ne_zero.2 hne
    rw [(mul_eq_zero.1 h3).resolve_left hb, (mul_eq_zero.1 h4).resolve_left hb]
    ring
  subst hbb
  have h5 : b * (h - h') = 0 := by linear_combination e2
  have hb0 : b = 0 := (mul_eq_zero.1 h5).resolve_right (sub_ne_zero.2 hh)
  exact ⟨hb0, hb0⟩

/-- A point of the open half-plane of an axis point does not lie on the line through `A` and
`B`. -/
theorem InHalfPlane.ne_smul {A B : R3} (hAB : cross2 A B ≠ 0) {h : ℝ} {D : R3}
    (hD : InHalfPlane A B (axisPt h) D) (c : ℝ) : D - A ≠ c • (B - A) := by
  obtain ⟨a, b, hb, h1⟩ := hD
  intro h2
  have h3 : a • (B - A) + b • (axisPt h - A) = c • (B - A) + (0 : ℝ) • (axisPt (h + 1) - A) := by
    rw [← h1, h2]
    module
  exact hb.ne' (eq_zero_of_combination_eq hAB (by linarith) h3).1

/-- At most one point of the axis lies in a given open half-plane through the line `A B`. -/
theorem height_eq_of_inHalfPlane {A B V : R3} (hAB : cross2 A B ≠ 0) {h h' : ℝ}
    (hq : InHalfPlane A B V (axisPt h)) (hq' : InHalfPlane A B V (axisPt h')) : h = h' := by
  obtain ⟨a, b, hb, h1⟩ := hq
  obtain ⟨a', b', hb', h2⟩ := hq'
  by_contra hne
  have h3 : (0 : ℝ) • (B - A) + b' • (axisPt h - A) =
      (b' * a - b * a') • (B - A) + b • (axisPt h' - A) := by
    rw [h1, h2]
    module
  exact hb'.ne' (eq_zero_of_combination_eq hAB hne h3).1

/-! ### Triangles over a line skew to the axis -/

/-- A point of a triangle with its base on the line through `A` and `B` and its apex in the open
half-plane of `q`: it lies in the closed half-plane of `q`, and on the boundary only if it is a
point of the base. -/
theorem exists_of_mem_triangle_lineMap {A B q D : R3} (hD : InHalfPlane A B q D) {s t : ℝ}
    {x : R3} (hx : x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D) :
    ∃ c d : ℝ, 0 ≤ d ∧ x - A = c • (B - A) + d • (q - A) ∧
      (d = 0 → x ∈ segment ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hx
  obtain ⟨a, b, hb, hD⟩ := hD
  have hD' : D = A + (a • (B - A) + b • (q - A)) := by rw [← hD]; abel
  subst hD'
  have hα' : α = 1 - β - γ := by linarith
  refine ⟨α * s + β * t + γ * a, γ * b, by positivity, ?_, fun h0 => ?_⟩
  · subst hα'
    simp only [AffineMap.lineMap_apply_module]
    module
  · have hγ0 : γ = 0 := (mul_eq_zero.1 h0).resolve_right hb.ne'
    subst hγ0
    exact ⟨α, β, hα, hβ, by linarith, by simp⟩

/-- **Teeth over one line with different targets meet only in their bases.** Two triangles with
their bases on the line through `A` and `B`, which is skew to the axis, and with their apexes
in the open half-planes of two different points of the axis: a common point lies on both
bases. -/
theorem mem_segment_of_mem_triangle_of_mem_triangle {A B : R3} (hAB : cross2 A B ≠ 0)
    {h h' : ℝ} (hh : h ≠ h') {D D' : R3} (hD : InHalfPlane A B (axisPt h) D)
    (hD' : InHalfPlane A B (axisPt h') D') {s t s' t' : ℝ} {x : R3}
    (hx : x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D)
    (hx' : x ∈ triangle (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') D') :
    x ∈ segment ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) ∧
      x ∈ segment ℝ (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') := by
  obtain ⟨c, d, -, h1, h2⟩ := exists_of_mem_triangle_lineMap hD hx
  obtain ⟨c', d', -, h1', h2'⟩ := exists_of_mem_triangle_lineMap hD' hx'
  have h3 := eq_zero_of_combination_eq hAB hh (h1.symm.trans h1')
  exact ⟨h2 h3.1, h2' h3.2⟩

/-- **The cone condition.** A triangle with its base on the line through `A` and `B`, and its
apex off this line and off the open half-plane of `V`, meets a segment from a point of the line
to `V` only in its base. -/
theorem mem_segment_of_mem_triangle_of_mem_segment {A B V D : R3}
    (hD : ∀ a : ℝ, D - A ≠ a • (B - A)) (hV : ¬ InHalfPlane A B V D) {s t c : ℝ} {x : R3}
    (hx : x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D)
    (hxV : x ∈ segment ℝ (AffineMap.lineMap A B c) V) :
    x ∈ segment ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hx
  obtain ⟨a', b', ha', hb', hab', hxV⟩ := hxV
  rcases hγ.eq_or_lt with hγ0 | hγ0
  · subst hγ0
    exact ⟨α, β, hα, hβ, by linarith, by simp⟩
  exfalso
  have hα' : α = 1 - β - γ := by linarith
  have ha'' : a' = 1 - b' := by linarith
  have key : γ • (D - A) = (a' * c - α * s - β * t) • (B - A) + b' • (V - A) := by
    have h1 : γ • D = a' • AffineMap.lineMap A B c + b' • V - α • AffineMap.lineMap A B s -
        β • AffineMap.lineMap A B t := by
      rw [hxV]
      abel
    have h2 : γ • (D - A) = γ • D - γ • A := smul_sub _ _ _
    rw [h2, h1]
    subst hα' ha''
    simp only [AffineMap.lineMap_apply_module]
    module
  have hDA : D - A = (1 / γ) • (γ • (D - A)) := by
    rw [smul_smul, one_div, inv_mul_cancel₀ hγ0.ne', one_smul]
  rcases hb'.eq_or_lt with hb0 | hb0
  · apply hD ((a' * c - α * s - β * t) / γ)
    rw [hDA, key, ← hb0]
    module
  · apply hV
    refine ⟨(a' * c - α * s - β * t) / γ, b' / γ, div_pos hb0 hγ0, ?_⟩
    rw [hDA, key]
    module

/-- **Triangles near a segment that misses a closed set miss the set.** -/
theorem exists_pos_disjoint_triangle {x q : R3} {K : Set R3} (hK : IsClosed K)
    (hdisj : Disjoint (segment ℝ x q) K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x' y' D : R3, dist x' x < δ → dist y' x < δ → dist D q < δ →
      Disjoint (triangle x' y' D) K := by
  have hc : IsCompact (segment ℝ x q) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hth⟩ := hdisj.exists_thickenings hc hK
  refine ⟨δ, hδ, fun x' y' D hx' hy' hD => Set.disjoint_left.2 fun p hp hpK => ?_⟩
  obtain ⟨a, b, c, ha, hb, hc', hsum, rfl⟩ := hp
  have hmem : (a + b) • x + c • q ∈ segment ℝ x q :=
    ⟨a + b, c, by positivity, hc', by linarith, rfl⟩
  have hdist : dist (a • x' + b • y' + c • D) ((a + b) • x + c • q) < δ := by
    rw [dist_eq_norm]
    have h1 : a • x' + b • y' + c • D - ((a + b) • x + c • q) =
        a • (x' - x) + b • (y' - x) + c • (D - q) := by module
    rw [h1]
    have h2 : ‖a • (x' - x) + b • (y' - x) + c • (D - q)‖ ≤
        a * ‖x' - x‖ + b * ‖y' - x‖ + c * ‖D - q‖ := by
      refine (norm_add₃_le).trans ?_
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        Real.norm_of_nonneg hc']
    rw [dist_eq_norm] at hx' hy' hD
    have h3 : a * ‖x' - x‖ + b * ‖y' - x‖ + c * ‖D - q‖ < δ := by
      have h4 : 0 < a * (δ - ‖x' - x‖) + b * (δ - ‖y' - x‖) + c * (δ - ‖D - q‖) := by
        rcases ha.eq_or_lt with ha0 | ha0
        · rcases hb.eq_or_lt with hb0 | hb0
          · have hc1 : c = 1 := by linarith
            rw [← ha0, ← hb0, hc1]
            linarith
          · have := mul_pos hb0 (sub_pos.2 hy')
            have := mul_nonneg ha (sub_pos.2 hx').le
            have := mul_nonneg hc' (sub_pos.2 hD).le
            linarith
        · have := mul_pos ha0 (sub_pos.2 hx')
          have := mul_nonneg hb (sub_pos.2 hy').le
          have := mul_nonneg hc' (sub_pos.2 hD).le
          linarith
      have h5 : a * δ + b * δ + c * δ = δ := by
        rw [← add_mul, ← add_mul, hsum, one_mul]
      linarith
    exact lt_of_le_of_lt h2 h3
  have h6 : a • x' + b • y' + c • D ∈ Metric.thickening δ (segment ℝ x q) :=
    Metric.mem_thickening_iff.2 ⟨_, hmem, hdist⟩
  exact Set.disjoint_left.1 hth h6 (Metric.self_subset_thickening hδ K hpK)

/-- **A segment hides at most one point of the axis.** Let `x` be a point off the axis and let
`U V` be a segment that does not pass through `x` and does not lie in the plane through `x` and
the axis. Then the segments from `x` to the points of the axis meet `U V` for at most one point
of the axis. -/
theorem height_eq_of_mem_segment {x U V : R3} (hx : x 0 ≠ 0 ∨ x 1 ≠ 0)
    (hUV : ¬ (cross2 x U = 0 ∧ cross2 x V = 0)) (hxUV : x ∉ segment ℝ U V) {h h' : ℝ}
    {p p' : R3} (hp : p ∈ segment ℝ U V) (hpx : p ∈ segment ℝ x (axisPt h))
    (hp' : p' ∈ segment ℝ U V) (hpx' : p' ∈ segment ℝ x (axisPt h')) : h = h' := by
  obtain ⟨u, hu0, hu1, rfl⟩ := mem_segment_iff.1 hp
  obtain ⟨u', hu0', hu1', rfl⟩ := mem_segment_iff.1 hp'
  obtain ⟨v, hv0, hv1, hv⟩ := mem_segment_iff.1 hpx
  obtain ⟨v', hv0', hv1', hv'⟩ := mem_segment_iff.1 hpx'
  have c0 := congrFun (congrArg (fun w : R3 => (w : Fin 3 → ℝ)) hv) 0
  have c1 := congrFun (congrArg (fun w : R3 => (w : Fin 3 → ℝ)) hv) 1
  have c2 := congrFun (congrArg (fun w : R3 => (w : Fin 3 → ℝ)) hv) 2
  have c0' := congrFun (congrArg (fun w : R3 => (w : Fin 3 → ℝ)) hv') 0
  have c1' := congrFun (congrArg (fun w : R3 => (w : Fin 3 → ℝ)) hv') 1
  have c2' := congrFun (congrArg (fun w : R3 => (w : Fin 3 → ℝ)) hv') 2
  simp at c0 c1 c2 c0' c1' c2'
  -- the two points have the same parameter on `U V`
  have huu : u = u' := by
    by_contra hne
    apply hUV
    simp only [cross2]
    have g : (1 - u) * (x 0 * U 1 - x 1 * U 0) + u * (x 0 * V 1 - x 1 * V 0) = 0 := by
      linear_combination x 0 * c1 - x 1 * c0
    have g' : (1 - u') * (x 0 * U 1 - x 1 * U 0) + u' * (x 0 * V 1 - x 1 * V 0) = 0 := by
      linear_combination x 0 * c1' - x 1 * c0'
    have hd : (u - u') * ((x 0 * V 1 - x 1 * V 0) - (x 0 * U 1 - x 1 * U 0)) = 0 := by
      linear_combination g - g'
    have he : x 0 * V 1 - x 1 * V 0 = x 0 * U 1 - x 1 * U 0 := by
      have := (mul_eq_zero.1 hd).resolve_left (sub_ne_zero.2 hne)
      linarith
    have hU0 : x 0 * U 1 - x 1 * U 0 = 0 := by
      rw [he] at g
      linarith
    exact ⟨hU0, by rw [he]; exact hU0⟩
  subst huu
  have hvv : v = v' := by
    rcases hx with hx0 | hx1
    · have : (v - v') * x 0 = 0 := by linear_combination c0 - c0'
      have := (mul_eq_zero.1 this).resolve_right hx0
      linarith
    · have : (v - v') * x 1 = 0 := by linear_combination c1 - c1'
      have := (mul_eq_zero.1 this).resolve_right hx1
      linarith
  subst hvv
  have hvh : v * (h - h') = 0 := by linear_combination c2' - c2
  rcases mul_eq_zero.1 hvh with hv0'' | hh
  · exfalso
    apply hxUV
    rw [hv0''] at hv
    have : U + u • (V - U) = x := by rw [hv]; simp
    rw [← this]
    exact mem_segment_iff.2 ⟨u, hu0, hu1, rfl⟩
  · linarith

/-! ### Apexes beyond a point of the axis -/

/-- The horizontal position of a point off the line `A B` that is beyond the axis point, seen
from a point of the line: the sign of the turn to the points of the line. -/
theorem cross2_apex_lineMap (A B : R3) (h η μ τ : ℝ) :
    cross2 (axisPt h + η • (axisPt h - AffineMap.lineMap A B μ)) (AffineMap.lineMap A B τ) =
      -(η * (τ - μ) * cross2 A B) := by
  simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, axisPt_zero, axisPt_one, smul_eq_mul]
  ring

theorem cross2_lineMap_apex (A B : R3) (h η μ τ : ℝ) :
    cross2 (AffineMap.lineMap A B τ) (axisPt h + η • (axisPt h - AffineMap.lineMap A B μ)) =
      -(η * (μ - τ) * cross2 A B) := by
  simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, axisPt_zero, axisPt_one, smul_eq_mul]
  ring

/-- A point beyond an axis point, seen from a point of the line `A B`, lies in the open
half-plane of the axis point. -/
theorem inHalfPlane_apex (A B : R3) (h μ : ℝ) {η : ℝ} (hη : 0 < η) :
    InHalfPlane A B (axisPt h) (axisPt h + η • (axisPt h - AffineMap.lineMap A B μ)) := by
  refine ⟨-(η * μ), 1 + η, by linarith, ?_⟩
  simp only [AffineMap.lineMap_apply_module]
  module

/-- The points of a line skew to the axis are off the axis. -/
theorem lineMap_off_axis {A B : R3} (hAB : cross2 A B ≠ 0) (s : ℝ) :
    (AffineMap.lineMap A B s : R3) 0 ≠ 0 ∨ (AffineMap.lineMap A B s : R3) 1 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨h0, h1⟩ := hcon
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    at h0 h1
  apply hAB
  simp only [cross2]
  have e1 : (1 - s) * (A 0 * B 1 - A 1 * B 0) = 0 := by linear_combination B 1 * h0 - B 0 * h1
  have e2 : s * (A 0 * B 1 - A 1 * B 0) = 0 := by linear_combination A 0 * h1 - A 1 * h0
  linarith

/-- Two points in a plane through the axis and a point off the axis span no area about the
axis. -/
theorem cross2_eq_zero_of_cross2_eq_zero {x U V : R3} (hx : x 0 ≠ 0 ∨ x 1 ≠ 0)
    (hU : cross2 x U = 0) (hV : cross2 x V = 0) : cross2 U V = 0 := by
  simp only [cross2] at hU hV ⊢
  rcases hx with hx | hx
  · have : x 0 * (U 0 * V 1 - U 1 * V 0) = 0 := by linear_combination U 0 * hV - V 0 * hU
    exact (mul_eq_zero.1 this).resolve_left hx
  · have : x 1 * (U 0 * V 1 - U 1 * V 0) = 0 := by linear_combination U 1 * hV - V 1 * hU
    exact (mul_eq_zero.1 this).resolve_left hx

theorem isClosed_segment (U V : R3) : IsClosed (segment ℝ U V) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-! ### The local lemma for finitely many segments -/

/-- **Local existence of free teeth, for a given target.** Let `A B` be a line skew to the axis,
`x` a point of the line, `E` a finite set of segments and `N` a closed set. Let `h₀` be a height
such that the axis point at this height is not in `N` and is seen from `x` past all the segments
of `E` that do not pass through `x`. Then there are a radius `δ` and finitely many heights such
that every triangle with its base on the line within `δ` of `x` and its apex within `δ` of an
axis point, whose height is within `δ` of `h₀` and is none of the finitely many, in the open
half-plane of this axis point, meets every segment of `E` only in points of its base; moreover
such an apex is not in `N` and is in the open half-plane of none of the points of a given finite
set `Ds`. -/
theorem exists_local_of_disjoint {A B : R3} (hAB : cross2 A B ≠ 0) {E : Set (R3 × R3)}
    (hE : E.Finite) {N : Set R3} (hN : IsClosed N) (Ds : Finset R3) (s : ℝ) {h₀ : ℝ}
    (hh₀ : ∀ e ∈ E, (AffineMap.lineMap A B s : R3) ∉ segment ℝ e.1 e.2 →
      Disjoint (segment ℝ (AffineMap.lineMap A B s : R3) (axisPt h₀)) (segment ℝ e.1 e.2))
    (hN₀ : axisPt h₀ ∉ N) :
    ∃ (δ : ℝ) (F : Finset ℝ), 0 < δ ∧ ∀ s' t' : ℝ,
      dist (AffineMap.lineMap A B s' : R3) (AffineMap.lineMap A B s) < δ →
      dist (AffineMap.lineMap A B t' : R3) (AffineMap.lineMap A B s) < δ →
      ∀ h ∉ F, |h - h₀| < δ → ∀ D : R3, dist D (axisPt h) < δ → InHalfPlane A B (axisPt h) D →
        (∀ e ∈ E, ∀ p ∈ triangle (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') D,
          p ∈ segment ℝ e.1 e.2 →
          p ∈ segment ℝ (AffineMap.lineMap A B s' : R3) (AffineMap.lineMap A B t')) ∧
        (∀ D₀ ∈ Ds, ¬ InHalfPlane A B D₀ D) ∧ D ∉ N := by
  set x : R3 := AffineMap.lineMap A B s with hx
  -- the finitely many forbidden heights
  set W : Set R3 := (Prod.fst '' E ∪ Prod.snd '' E) ∪ ↑Ds with hW
  have hWfin : W.Finite := ((hE.image _).union (hE.image _)).union Ds.finite_toSet
  set F₂ : Set ℝ := ⋃ V ∈ W, {h | InHalfPlane A B V (axisPt h)} with hF₂
  have hF₂fin : F₂.Finite :=
    hWfin.biUnion fun V _ => Set.Subsingleton.finite fun h hh h' hh' =>
      height_eq_of_inHalfPlane hAB hh hh'
  -- the far segments
  set K : Set R3 := ⋃ e ∈ {e ∈ E | x ∉ segment ℝ e.1 e.2}, segment ℝ e.1 e.2 with hK
  have hKcl : IsClosed K :=
    (hE.subset fun e he => he.1).isClosed_biUnion fun e _ => isClosed_segment _ _
  have hdisj : Disjoint (segment ℝ x (axisPt h₀)) K := by
    refine Set.disjoint_left.2 fun p hp hpK => ?_
    obtain ⟨e, ⟨he, hxe⟩, hpe⟩ := Set.mem_iUnion₂.1 hpK
    exact Set.disjoint_left.1 (hh₀ e he hxe) hp hpe
  obtain ⟨δ, hδ, hfar⟩ := exists_pos_disjoint_triangle hKcl hdisj
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hN.isOpen_compl (axisPt h₀) hN₀
  refine ⟨min δ ε / 2, hF₂fin.toFinset, half_pos (lt_min hδ hε), ?_⟩
  intro s' t' hs' ht' h hh hhd D hD hDhalf
  have hmδ : min δ ε / 2 ≤ δ := (half_le_self (lt_min hδ hε).le).trans (min_le_left _ _)
  have hDq : dist D (axisPt h₀) < min δ ε := by
    refine (dist_triangle D (axisPt h) (axisPt h₀)).trans_lt ?_
    rw [dist_axisPt]
    linarith
  have hhalf : ∀ V ∈ W, ¬ InHalfPlane A B V D := fun V hV hVD =>
    hh (hF₂fin.mem_toFinset.2 (Set.mem_iUnion₂.2 ⟨V, hV, hDhalf.trans hVD⟩))
  refine ⟨fun e he p hp hpe => ?_, fun D₀ hD₀ => hhalf D₀ (Or.inr hD₀),
    fun hDN => hball (Metric.mem_ball.2 (hDq.trans_le (min_le_right _ _))) hDN⟩
  by_cases hxe : x ∈ segment ℝ e.1 e.2
  · rw [← segment_union_of_mem hxe] at hpe
    rcases hpe with h1 | h2
    · rw [segment_symm] at h1
      exact mem_segment_of_mem_triangle_of_mem_segment (hDhalf.ne_smul hAB)
        (hhalf e.1 (Or.inl (Or.inl ⟨e, he, rfl⟩))) hp h1
    · exact mem_segment_of_mem_triangle_of_mem_segment (hDhalf.ne_smul hAB)
        (hhalf e.2 (Or.inl (Or.inr ⟨e, he, rfl⟩))) hp h2
  · exfalso
    have h1 := hfar _ _ D (lt_of_lt_of_le hs' hmδ) (lt_of_lt_of_le ht' hmδ)
      (hDq.trans_le (min_le_left _ _))
    exact Set.disjoint_left.1 h1 hp (Set.mem_iUnion₂.2 ⟨e, ⟨he, hxe⟩, hpe⟩)

/-- **Local existence of free teeth, for all targets but finitely many.** Let `A B` be a line
skew to the axis, `x` a point of the line, `E` a finite set of segments none of which lies in
the plane through `x` and the axis unless it passes through `x`, and `N` a closed set that
contains only finitely many points of the axis. Then for every height `h₀` but finitely many
there are a radius `δ` and finitely many heights such that every triangle with its base on the
line within `δ` of `x` and its apex within `δ` of an axis point, whose height is within `δ` of
`h₀` and is none of the finitely many, in the open half-plane of this axis point, meets every
segment of `E` only in points of its base; moreover such an apex is not in `N` and is in the
open half-plane of none of the points of a given finite set `Ds`. -/
theorem exists_local_segments {A B : R3} (hAB : cross2 A B ≠ 0) {E : Set (R3 × R3)}
    (hE : E.Finite) {N : Set R3} (hN : IsClosed N) (hNfin : {h | axisPt h ∈ N}.Finite)
    (Ds : Finset R3) (s : ℝ)
    (hgen : ∀ e ∈ E, (AffineMap.lineMap A B s : R3) ∉ segment ℝ e.1 e.2 →
      ¬ (cross2 (AffineMap.lineMap A B s) e.1 = 0 ∧ cross2 (AffineMap.lineMap A B s) e.2 = 0)) :
    ∃ F₁ : Set ℝ, F₁.Finite ∧ ∀ h₀ ∉ F₁, ∃ (δ : ℝ) (F : Finset ℝ), 0 < δ ∧ ∀ s' t' : ℝ,
      dist (AffineMap.lineMap A B s' : R3) (AffineMap.lineMap A B s) < δ →
      dist (AffineMap.lineMap A B t' : R3) (AffineMap.lineMap A B s) < δ →
      ∀ h ∉ F, |h - h₀| < δ → ∀ D : R3, dist D (axisPt h) < δ → InHalfPlane A B (axisPt h) D →
        (∀ e ∈ E, ∀ p ∈ triangle (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') D,
          p ∈ segment ℝ e.1 e.2 →
          p ∈ segment ℝ (AffineMap.lineMap A B s' : R3) (AffineMap.lineMap A B t')) ∧
        (∀ D₀ ∈ Ds, ¬ InHalfPlane A B D₀ D) ∧ D ∉ N := by
  set x : R3 := AffineMap.lineMap A B s with hx
  have hxoff : x 0 ≠ 0 ∨ x 1 ≠ 0 := lineMap_off_axis hAB s
  set F₁ : Set ℝ := ⋃ e ∈ E, {h | x ∉ segment ℝ e.1 e.2 ∧
    ∃ p ∈ segment ℝ e.1 e.2, p ∈ segment ℝ x (axisPt h)} with hF₁
  have hF₁fin : F₁.Finite := by
    refine hE.biUnion fun e he => Set.Subsingleton.finite ?_
    rintro h ⟨hxe, p, hp, hpx⟩ h' ⟨-, p', hp', hpx'⟩
    exact height_eq_of_mem_segment hxoff (hgen e he hxe) hxe hp hpx hp' hpx'
  refine ⟨F₁ ∪ {h | axisPt h ∈ N}, hF₁fin.union hNfin, fun h₀ hh₀ => ?_⟩
  rw [Set.mem_union, not_or] at hh₀
  refine exists_local_of_disjoint hAB hE hN Ds s (fun e he hxe => ?_) hh₀.2
  exact Set.disjoint_left.2 fun p hp hpe =>
    hh₀.1 (Set.mem_iUnion₂.2 ⟨e, he, hxe, p, hpe, hp⟩)

/-- An edge of a link that does not pass through a point `x` of the edge `A B` is not in the
plane through `x` and the axis, if the edges of the link other than the two edges next to `A B`
are in no plane through the axis. -/
theorem not_cross2_lineMap_eq_zero {A B : R3} (hAB : cross2 A B ≠ 0) (s : ℝ) {e : R3 × R3}
    (he : e.2 ≠ A → e.1 ≠ B → cross2 e.1 e.2 ≠ 0)
    (hx : (AffineMap.lineMap A B s : R3) ∉ segment ℝ e.1 e.2) :
    ¬ (cross2 (AffineMap.lineMap A B s) e.1 = 0 ∧ cross2 (AffineMap.lineMap A B s) e.2 = 0) := by
  rintro ⟨h1, h2⟩
  by_cases hA : e.2 = A
  · rw [hA] at h2
    have h3 : cross2 (AffineMap.lineMap A B s) A = -(s * cross2 A B) := by
      simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [h3, neg_eq_zero, mul_eq_zero] at h2
    have hs : s = 0 := h2.resolve_right hAB
    apply hx
    rw [hs, AffineMap.lineMap_apply_zero, ← hA]
    exact right_mem_segment ℝ _ _
  by_cases hB : e.1 = B
  · rw [hB] at h1
    have h3 : cross2 (AffineMap.lineMap A B s) B = (1 - s) * cross2 A B := by
      simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [h3, mul_eq_zero] at h1
    have hs : s = 1 := by linarith [h1.resolve_right hAB]
    apply hx
    rw [hs, AffineMap.lineMap_apply_one, ← hB]
    exact left_mem_segment ℝ _ _
  exact he hA hB (cross2_eq_zero_of_cross2_eq_zero (lineMap_off_axis hAB s) h1 h2)

/-! ### The assembly of a sawtooth -/

/-- A subdivision of the unit interval with a small mesh that contains the prescribed points
`pts` and whose other points are outside the finite set `avoid`. -/
theorem exists_subdivision {lam : ℝ} (hlam : 0 < lam) (pts avoid : Finset ℝ)
    (hpts : ∀ τ ∈ pts, τ ∈ Ioo (0 : ℝ) 1) :
    ∃ L : List ℝ, L.Pairwise (· < ·) ∧ (∀ u ∈ L, 0 < u ∧ u < 1) ∧
      (∀ u : ℝ, 0 ≤ u → u < 1 → ∃ g, (g ∈ L ∨ g = 1) ∧ u < g ∧ g < u + lam) ∧
      (∀ τ ∈ pts, τ ∈ L) ∧ ∀ τ ∈ L, τ ∉ pts → τ ∉ avoid := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / lam)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNlam : 2 / (N : ℝ) < lam := by
    rw [div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hlam] at hN
    linarith
  have h1N : (0 : ℝ) < 1 / N := by positivity
  set bad : Finset ℝ := (Finset.range N).biUnion fun k => avoid.image fun a => a - (k : ℝ) / N
    with hbad
  obtain ⟨c, ⟨hc0, hc1⟩, hcbad⟩ := (Set.Ioo_infinite h1N).exists_notMem_finset bad
  set extra : Finset ℝ := (Finset.range N).image fun k : ℕ => c + (k : ℝ) / N with hextra
  have hex : ∀ u ∈ extra, 0 < u ∧ u < 1 ∧ u ∉ avoid := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
    refine ⟨by linarith, ?_, fun hav => hcbad ?_⟩
    · have : (k : ℝ) / N + 1 / N ≤ 1 := by
        rw [← add_div, div_le_one hN0]
        exact hkN
      linarith
    · refine Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image.2 ⟨_, hav, ?_⟩⟩
      ring
  refine ⟨(pts ∪ extra).sort (· ≤ ·), (Finset.sortedLT_sort _).pairwise, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.1 ((Finset.mem_sort _).1 hu) with h | h
    · exact hpts u h
    · exact ⟨(hex u h).1, (hex u h).2.1⟩
  · intro u hu0 hu1
    set j : ℕ := ⌊(u - c) * N⌋₊ with hj
    have hlt : (u - c) * N < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hug : u < c + ((j + 1 : ℕ) : ℝ) / N := by
      have : u - c < ((j : ℝ) + 1) / N := by rwa [lt_div_iff₀ hN0]
      push_cast
      linarith
    have hgu : c + ((j + 1 : ℕ) : ℝ) / N < u + lam := by
      push_cast
      rw [add_div]
      rcases le_or_gt 0 ((u - c) * N) with hnn | hneg
      · have h1 : (j : ℝ) ≤ (u - c) * N := Nat.floor_le hnn
        have h2 : (j : ℝ) / N ≤ u - c := by rwa [div_le_iff₀ hN0]
        have h3 : 1 / (N : ℝ) < 2 / N := by gcongr; norm_num
        linarith
      · have h1 : j = 0 := Nat.floor_of_nonpos hneg.le
        rw [h1]
        have h3 : 1 / (N : ℝ) + 1 / N = 2 / N := by ring
        simp only [Nat.cast_zero, zero_div]
        linarith
    by_cases hjN : j + 1 < N
    · refine ⟨c + ((j + 1 : ℕ) : ℝ) / N, Or.inl ?_, hug, hgu⟩
      exact (Finset.mem_sort _).2 (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨j + 1, Finset.mem_range.2 hjN, rfl⟩))
    · refine ⟨1, Or.inr rfl, hu1, ?_⟩
      have h1 : (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast not_lt.1 hjN
      have h2 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / N := by rwa [le_div_iff₀ hN0, one_mul]
      linarith
  · intro τ hτ
    exact (Finset.mem_sort _).2 (Finset.mem_union_left _ hτ)
  · intro τ hτ hτpts
    rcases Finset.mem_union.1 ((Finset.mem_sort _).1 hτ) with h | h
    · exact absurd h hτpts
    · exact (hex τ h).2.2

/-- **Short bases carry teeth.** Suppose that near every point of the segment `A B` the
triangles with their bases on the segment and their apexes near an axis point, in its open
half-plane, are admissible. Then all triangles with short enough bases have an admissible apex,
which makes their upper edges positive and can be chosen in the open half-plane of an axis point
whose height avoids any given finite set, off the planes through the axis and finitely many
given points of the line. -/
theorem exists_pos_forall_exists_tooth {A B : R3} (hAB : cross2 A B < 0)
    (Free : R3 → R3 → R3 → Prop)
    (hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ (h₀ δ : ℝ) (F : Finset ℝ), 0 < δ ∧
      ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, s' < t' →
        dist (AffineMap.lineMap A B s' : R3) (AffineMap.lineMap A B s) < δ →
        dist (AffineMap.lineMap A B t' : R3) (AffineMap.lineMap A B s) < δ →
        ∀ h ∉ F, |h - h₀| < δ → ∀ D : R3, dist D (axisPt h) < δ →
          InHalfPlane A B (axisPt h) D →
          Free (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') D)
    (ps : Finset ℝ) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ s' t' : ℝ, 0 ≤ s' → s' < t' → t' ≤ 1 → t' - s' < lam →
      ∀ F : Finset ℝ, ∃ h ∉ F, ∃ D : R3, 0 < cross2 (AffineMap.lineMap A B s') D ∧
        0 < cross2 D (AffineMap.lineMap A B t') ∧
        Free (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') D ∧
        InHalfPlane A B (axisPt h) D ∧ ∀ τ ∈ ps, cross2 D (AffineMap.lineMap A B τ) ≠ 0 := by
  classical
  choose! h₀ δ F₀ hδ hprop using hloc
  set c : Icc (0 : ℝ) 1 → Set ℝ := fun i =>
    {u | dist (AffineMap.lineMap A B u : R3) (AffineMap.lineMap A B (i : ℝ)) < δ i} with hc
  have hopen : ∀ i, IsOpen (c i) := fun i =>
    isOpen_lt (AffineMap.lineMap_continuous.dist continuous_const) continuous_const
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ i, c i := fun u hu =>
    Set.mem_iUnion.2 ⟨⟨u, hu⟩, by simp only [hc, Set.mem_ofPred_eq, dist_self]; exact hδ u hu⟩
  obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hopen hcover
  refine ⟨lam, hlam, fun s' t' hs0 hst ht1 hgap F => ?_⟩
  have hs'mem : s' ∈ Icc (0 : ℝ) 1 := ⟨hs0, by linarith⟩
  have ht'mem : t' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, ht1⟩
  obtain ⟨i, hi⟩ := hleb s' hs'mem
  have h1 : s' ∈ c i := hi (Metric.mem_ball_self hlam)
  have h2 : t' ∈ c i := hi (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    exact hgap)
  have hδi := hδ i i.2
  obtain ⟨h, ⟨hh1, hh2⟩, hhF⟩ := (Set.Ioo_infinite
    (show h₀ i - δ i < h₀ i + δ i by linarith)).exists_notMem_finset (F ∪ F₀ i)
  obtain ⟨μ, ⟨hμ1, hμ2⟩, hμps⟩ := (Set.Ioo_infinite hst).exists_notMem_finset ps
  set v : R3 := axisPt h - AffineMap.lineMap A B μ with hv
  set η : ℝ := δ i / (2 * (‖v‖ + 1)) with hη
  have hvpos : (0 : ℝ) < 2 * (‖v‖ + 1) := by positivity
  have hηpos : 0 < η := div_pos hδi hvpos
  have hηv : η * ‖v‖ < δ i := by
    rw [hη, div_mul_eq_mul_div, div_lt_iff₀ hvpos]
    nlinarith [norm_nonneg v]
  have hhalf := inHalfPlane_apex A B h μ hηpos
  refine ⟨h, fun hc => hhF (Finset.mem_union_left _ hc), axisPt h + η • v, ?_, ?_, ?_, hhalf, ?_⟩
  · rw [cross2_lineMap_apex]
    have := mul_neg_of_pos_of_neg (mul_pos hηpos (sub_pos.2 hμ1)) hAB
    linarith
  · rw [cross2_apex_lineMap]
    have := mul_neg_of_pos_of_neg (mul_pos hηpos (sub_pos.2 hμ2)) hAB
    linarith
  · refine hprop i i.2 s' hs'mem t' ht'mem hst h1 h2 h
      (fun hc => hhF (Finset.mem_union_right _ hc)) (abs_lt.2 ⟨by linarith, by linarith⟩) _ ?_ hhalf
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hηpos.le]
    exact hηv
  · intro τ hτ
    rw [cross2_apex_lineMap]
    have hτμ : τ - μ ≠ 0 := sub_ne_zero.2 fun hc => hμps (hc ▸ hτ)
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hηpos.ne' hτμ) hAB.ne)

/-- **Teeth along a subdivision.** If every short base on the line `A B` carries a tooth that is
good for an axis point whose height avoids any given finite set, then a subdivision with a small
mesh carries a chain of teeth, in the shape of a sawtooth, that are good for pairwise different
axis points. -/
theorem exists_teeth_chain {A B : R3} {lam : ℝ} (G : R3 → R3 → R3 → ℝ → Prop)
    (hG : ∀ s' t' : ℝ, 0 ≤ s' → s' < t' → t' ≤ 1 → t' - s' < lam → ∀ F : Finset ℝ,
      ∃ h ∉ F, ∃ D : R3, G (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') D h) :
    ∀ (L : List ℝ) (s₀ : ℝ) (F : Finset ℝ), 0 ≤ s₀ → L.Pairwise (· < ·) →
      (∀ u ∈ L, s₀ < u ∧ u < 1) →
      (∀ u : ℝ, s₀ ≤ u → u < 1 → ∃ g, (g ∈ L ∨ g = 1) ∧ u < g ∧ g < u + lam) → s₀ < 1 →
      ∃ (ts : List (R3 × ℝ)) (D : R3), ts.map Prod.snd = L ∧
        (∀ T ∈ sawTeeth A B (AffineMap.lineMap A B s₀) ts D, ∃ h ∉ F, G T.1 T.2.2 T.2.1 h) ∧
        (sawTeeth A B (AffineMap.lineMap A B s₀) ts D).Pairwise fun T T' =>
          ∃ h h', h ≠ h' ∧ G T.1 T.2.2 T.2.1 h ∧ G T'.1 T'.2.2 T'.2.1 h' := by
  classical
  intro L
  induction L with
  | nil =>
    intro s₀ F hs0 _ _ hdense hs1
    obtain ⟨g, hg, hg1, hg2⟩ := hdense s₀ le_rfl hs1
    have hg' : g = 1 := by
      rcases hg with hg | hg
      · simp at hg
      · exact hg
    subst hg'
    obtain ⟨h, hF, D, hGD⟩ := hG s₀ 1 hs0 hs1 le_rfl (by linarith) F
    rw [AffineMap.lineMap_apply_one] at hGD
    refine ⟨[], D, rfl, ?_, ?_⟩
    · intro T hT
      simp only [sawTeeth, List.mem_singleton] at hT
      subst hT
      exact ⟨h, hF, hGD⟩
    · simp [sawTeeth]
  | cons s₁ L' ih =>
    intro s₀ F hs0 hsort hmem hdense hs1
    have hs₁ := hmem s₁ List.mem_cons_self
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hsort
    obtain ⟨g, hg, hg1, hg2⟩ := hdense s₀ le_rfl hs1
    have hs₁g : s₁ ≤ g := by
      rcases hg with hg | hg
      · rcases List.mem_cons.1 hg with hg' | hg'
        · exact hg'.ge
        · exact (hhead g hg').le
      · rw [hg]
        exact hs₁.2.le
    obtain ⟨h₁, hF₁, D₁, hG₁⟩ := hG s₀ s₁ hs0 hs₁.1 hs₁.2.le (by linarith) F
    obtain ⟨ts, D, hts, hall, hpair⟩ := ih s₁ (insert h₁ F) (by linarith) htail
      (fun u hu => ⟨hhead u hu, (hmem u (List.mem_cons_of_mem _ hu)).2⟩)
      (fun u hu1 hu2 => by
        obtain ⟨g, hg, hg1, hg2⟩ := hdense u (by linarith) hu2
        refine ⟨g, ?_, hg1, hg2⟩
        rcases hg with hg | hg
        · rcases List.mem_cons.1 hg with hg' | hg'
          · rw [hg'] at hg1
            exact absurd hg1 (not_lt.2 hu1)
          · exact Or.inl hg'
        · exact Or.inr hg) hs₁.2
    refine ⟨(D₁, s₁) :: ts, D, by simp [hts], ?_, ?_⟩
    · intro T hT
      simp only [sawTeeth, List.mem_cons] at hT
      rcases hT with hT | hT
      · subst hT
        exact ⟨h₁, hF₁, hG₁⟩
      · obtain ⟨h, hh, hGT⟩ := hall T hT
        exact ⟨h, fun hc => hh (Finset.mem_insert_of_mem hc), hGT⟩
    · simp only [sawTeeth]
      rw [List.pairwise_cons]
      refine ⟨fun T hT => ?_, hpair⟩
      obtain ⟨h, hh, hGT⟩ := hall T hT
      exact ⟨h₁, h, fun hc => hh (hc ▸ Finset.mem_insert_self _ _), hG₁, hGT⟩

/-- Every apex of a sawtooth is the apex of one of its teeth. -/
theorem exists_mem_sawTeeth_of_mem_apex (A B : R3) :
    ∀ (ts : List (R3 × ℝ)) (X D : R3) {D' : R3}, D' ∈ D :: ts.map Prod.fst →
      ∃ T ∈ sawTeeth A B X ts D, T.2.1 = D'
  | [], X, D, D', h => by
    simp only [List.map_nil, List.mem_singleton] at h
    subst h
    exact ⟨(X, D', B), by simp [sawTeeth], rfl⟩
  | p :: ts, X, D, D', h => by
    have h' : D' = p.1 ∨ D' ∈ D :: ts.map Prod.fst := by
      simp only [List.map_cons, List.mem_cons] at h ⊢
      tauto
    rcases h' with h' | h'
    · exact ⟨(X, p.1, AffineMap.lineMap A B p.2), by simp [sawTeeth], h'.symm⟩
    · obtain ⟨T, hT, hTD⟩ := exists_mem_sawTeeth_of_mem_apex A B ts (AffineMap.lineMap A B p.2) D h'
      exact ⟨T, by simp only [sawTeeth, List.mem_cons]; exact Or.inr hT, hTD⟩

/-- **Assembly of a sawtooth from local data.** Let `A B` be a segment that runs clockwise about
the axis, and let `Free X Y D` be a condition on triangles with base `X Y` on the segment and
apex `D`. Suppose that near every point of the segment the triangles with their apexes near an
axis point, in its open half-plane, satisfy the condition (for all heights of the axis point
near a given one, but finitely many). Then the segment carries a sawtooth all of whose teeth
satisfy the condition, with prescribed base points `pts`, with its other base points off the
set `avoid`, and with every apex in the open half-plane of an axis point and off the planes
through the axis and the points of the segment with parameters in `ps`. The triangles of two
teeth meet only in points of both bases. -/
theorem exists_sawtooth_of_local {A B : R3} (hAB : cross2 A B < 0)
    (Free : R3 → R3 → R3 → Prop)
    (hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ (h₀ δ : ℝ) (F : Finset ℝ), 0 < δ ∧
      ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, s' < t' →
        dist (AffineMap.lineMap A B s' : R3) (AffineMap.lineMap A B s) < δ →
        dist (AffineMap.lineMap A B t' : R3) (AffineMap.lineMap A B s) < δ →
        ∀ h ∉ F, |h - h₀| < δ → ∀ D : R3, dist D (axisPt h) < δ →
          InHalfPlane A B (axisPt h) D →
          Free (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') D)
    (pts avoid ps : Finset ℝ) (hpts : ∀ τ ∈ pts, τ ∈ Ioo (0 : ℝ) 1) :
    ∃ (ts : List (R3 × ℝ)) (D : R3), (ts.map Prod.snd).Pairwise (· < ·) ∧
      (∀ p ∈ ts, p.2 ∈ Ioo (0 : ℝ) 1) ∧
      (∀ T ∈ sawTeeth A B A ts D, 0 < cross2 T.1 T.2.1 ∧ 0 < cross2 T.2.1 T.2.2 ∧
        Free T.1 T.2.2 T.2.1 ∧ (∃ h, InHalfPlane A B (axisPt h) T.2.1) ∧
        ∀ τ ∈ ps, cross2 T.2.1 (AffineMap.lineMap A B τ) ≠ 0) ∧
      ((sawTeeth A B A ts D).Pairwise fun T T' => ∀ x ∈ triangle T.1 T.2.2 T.2.1,
        x ∈ triangle T'.1 T'.2.2 T'.2.1 → x ∈ segment ℝ T.1 T.2.2 ∧ x ∈ segment ℝ T'.1 T'.2.2) ∧
      (∀ τ ∈ pts, τ ∈ ts.map Prod.snd) ∧ ∀ τ ∈ ts.map Prod.snd, τ ∉ pts → τ ∉ avoid := by
  obtain ⟨lam, hlam, hteeth⟩ := exists_pos_forall_exists_tooth hAB Free hloc ps
  obtain ⟨L, hLsort, hLmem, hLdense, hLpts, hLavoid⟩ := exists_subdivision hlam pts avoid hpts
  set G : R3 → R3 → R3 → ℝ → Prop := fun X Y D h =>
    (∃ s t : ℝ, X = AffineMap.lineMap A B s ∧ Y = AffineMap.lineMap A B t) ∧
      0 < cross2 X D ∧ 0 < cross2 D Y ∧ Free X Y D ∧ InHalfPlane A B (axisPt h) D ∧
      ∀ τ ∈ ps, cross2 D (AffineMap.lineMap A B τ) ≠ 0 with hGdef
  have hG : ∀ s' t' : ℝ, 0 ≤ s' → s' < t' → t' ≤ 1 → t' - s' < lam → ∀ F : Finset ℝ,
      ∃ h ∉ F, ∃ D : R3, G (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') D h := by
    intro s' t' h0 hst h1 hgap F
    obtain ⟨h, hF, D, c1, c2, c3, c4, c5⟩ := hteeth s' t' h0 hst h1 hgap F
    exact ⟨h, hF, D, ⟨s', t', rfl, rfl⟩, c1, c2, c3, c4, c5⟩
  obtain ⟨ts, D, hts, hall, hpair⟩ := exists_teeth_chain G hG L 0 ∅ le_rfl hLsort hLmem
    (fun u hu0 hu1 => hLdense u hu0 hu1) zero_lt_one
  rw [AffineMap.lineMap_apply_zero] at hall hpair
  refine ⟨ts, D, hts ▸ hLsort, fun p hp => ?_, fun T hT => ?_, ?_, fun τ hτ => ?_,
    fun τ hτ => ?_⟩
  · have : p.2 ∈ L := hts ▸ List.mem_map_of_mem (f := Prod.snd) hp
    exact hLmem p.2 this
  · obtain ⟨h, -, -, c1, c2, c3, c4, c5⟩ := hall T hT
    exact ⟨c1, c2, c3, ⟨h, c4⟩, c5⟩
  · refine hpair.imp ?_
    rintro T T' ⟨h, h', hne, ⟨⟨s, t, hs, ht⟩, -, -, -, hD, -⟩,
      ⟨⟨s', t', hs', ht'⟩, -, -, -, hD', -⟩⟩ x hx hx'
    rw [hs, ht] at hx ⊢
    rw [hs', ht'] at hx' ⊢
    exact mem_segment_of_mem_triangle_of_mem_triangle hAB.ne hne hD hD' hx hx'
  · rw [hts]
    exact hLpts τ hτ
  · rw [hts] at hτ
    exact hLavoid τ hτ

/-! ### Existence of sawteeth -/

variable {n : ℕ}

/-- **Existence of a sawtooth.** Let `Q` be a polygonal link and let `A B` be a segment that
runs clockwise about the axis, where the edges of `Q` other than those that end at `A` or start
at `B` are in no plane through the axis. Then the segment carries a sawtooth with respect to
`Q`. The sawtooth can be chosen with prescribed base points, given by a finite set `pts` of
parameters, with its other base points off a finite set `avoid` of parameters, and with every
apex off the open half-planes, bounded by the line `A B`, of finitely many given points `Ds`,
off the planes through the axis and the points of the segment with parameters in a finite set
`ps`, and off a closed set `N` that contains only finitely many points of the axis. -/
theorem exists_isSawtooth {Q : PolyLink n} {A B : R3} (hAB : cross2 A B < 0)
    (hgen : ∀ e ∈ Q.edges, e.2 ≠ A → e.1 ≠ B → cross2 e.1 e.2 ≠ 0)
    (pts avoid ps : Finset ℝ) (hpts : ∀ τ ∈ pts, τ ∈ Ioo (0 : ℝ) 1) (Ds : Finset R3)
    {N : Set R3} (hN : IsClosed N) (hNfin : {h | axisPt h ∈ N}.Finite) :
    ∃ (ts : List (R3 × ℝ)) (D : R3), IsSawtooth Q A B ts D ∧ (∀ τ ∈ pts, τ ∈ ts.map Prod.snd) ∧
      (∀ τ ∈ ts.map Prod.snd, τ ∉ pts → τ ∉ avoid) ∧
      ∀ D' ∈ D :: ts.map Prod.fst,
        (∀ D₀ ∈ Ds, ¬ ∃ s t : ℝ, 0 < t ∧ D' - A = s • (B - A) + t • (D₀ - A)) ∧
        (∀ τ ∈ ps, cross2 D' (AffineMap.lineMap A B τ) ≠ 0) ∧ D' ∉ N := by
  obtain ⟨ts, D, h1, h2, h3, h4, h5, h6⟩ := exists_sawtooth_of_local hAB
    (fun X Y D => (∀ p ∈ triangle X Y D, p ∈ Q.carrier → p ∈ segment ℝ X Y) ∧
      (∀ D₀ ∈ Ds, ¬ InHalfPlane A B D₀ D) ∧ D ∉ N)
    (fun s hs => by
      obtain ⟨F₁, hF₁, hF⟩ := exists_local_segments hAB.ne Q.finite_edges hN hNfin Ds s
        fun e he => not_cross2_lineMap_eq_zero hAB.ne s (hgen e he)
      obtain ⟨h₀, hh₀⟩ := hF₁.exists_notMem
      obtain ⟨δ, F, hδ, hF'⟩ := hF h₀ hh₀
      refine ⟨h₀, δ, F, hδ, fun s' _ t' _ _ hs' ht' h hh hhd D hD hDh => ?_⟩
      obtain ⟨c1, c2⟩ := hF' s' t' hs' ht' h hh hhd D hD hDh
      exact ⟨fun p hp ⟨e, he, hpe⟩ => c1 e he p hp hpe, c2⟩) pts avoid ps hpts
  refine ⟨ts, D, ⟨h1, h2, fun T hT => ⟨(h3 T hT).1, (h3 T hT).2.1⟩,
    fun T hT => (h3 T hT).2.2.1.1, h4⟩, h5, h6, fun D' hD' => ?_⟩
  obtain ⟨T, hT, rfl⟩ := exists_mem_sawTeeth_of_mem_apex A B ts A D hD'
  exact ⟨(h3 T hT).2.2.1.2.1, (h3 T hT).2.2.2.2, (h3 T hT).2.2.1.2.2⟩

end PolyLink
