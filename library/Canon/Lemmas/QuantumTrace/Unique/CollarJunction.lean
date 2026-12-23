/-
A curve that crosses a glued side of a glued space of triangles along two collar lines.
-/
import Canon.Lemmas.QuantumTrace.Unique.GluedChain

/-!
# Collar lines across a glued side

In a glued space of ideal triangles, the collar line over the point `p` of a side of a face
continues, across that side, as the collar line over the point `1 - p` of the side glued to it:
in the chart around the edge the two form one straight line.  Hence a curve that runs on the
first collar line towards the side and leaves on the second one with the same speed is a
regular curve at the time when it crosses the edge.

## Main results

* `Surface.IdealRealization.edgeChart_mkOfPlane_collarPoint`,
  `Surface.IdealRealization.edgeChart_mkOfPlane_collarPoint_of_ne`: the points of the two collar
  lines read in the chart around the edge.
* `Surface.IdealRealization.mfderivWithin_ne_zero_of_collarPoint`,
  `Surface.IdealRealization.mfderivWithin_collarJunction_ne_zero`: a curve that crosses a glued
  side along two collar lines, at the same speed, is smooth with nonzero velocity at the time of
  the crossing.
-/

open Topology Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-! ### Points of the collar lines -/

/-- The point of the collar line over an inner point `t` of a side, at a distance `u` from the
side with `0 ≤ u ≤ t`, is a point of the ideal triangle. -/
theorem collarPoint_mem_idealTriangle (k : Fin 3) {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 ≤ u) (hu : u ≤ t) : collarPoint k t u ∈ idealTriangle := by
  have key : ∀ i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := fun i => by revert k i; decide
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · rcases key i with rfl | rfl | rfl
    · rw [collarPoint_self]; linarith
    · rw [collarPoint_add_one]; linarith
    · rw [collarPoint_add_two]; exact hu0
  · have hsum : ∀ x : Fin 3 → ℝ, ∑ i, x i = x k + x (k + 1) + x (k + 2) := fun x => by
      rw [Fin.sum_univ_three]
      fin_cases k <;> simp <;> ring
    rw [hsum, collarPoint_self, collarPoint_add_one, collarPoint_add_two]
    ring
  · rcases key i with rfl | rfl | rfl
    · rw [collarPoint_self]; intro h; linarith
    · rw [collarPoint_add_one]; intro h; linarith
    · rw [collarPoint_add_two]; intro h; linarith

/-- The point of the side `k` at the parameter `t` is a point of the ideal triangle exactly when
`0 < t < 1`. -/
theorem collarPoint_zero_mem_idealTriangle_iff (k : Fin 3) {t : ℝ} :
    collarPoint k t 0 ∈ idealTriangle ↔ 0 < t ∧ t < 1 := by
  constructor
  · intro h
    have h1 := h.1.1 (k + 1)
    have h2 := h.2 k
    have h3 := h.1.1 k
    have h4 := h.2 (k + 1)
    rw [collarPoint_add_one] at h1 h4
    rw [collarPoint_self] at h2 h3
    constructor
    · refine lt_of_le_of_ne (by linarith) fun h0 => h2 ?_
      rw [← h0, sub_zero]
    · refine lt_of_le_of_ne (by linarith) fun h0 => h4 ?_
      rw [h0, sub_zero]
  · rintro ⟨h0, h1⟩
    exact collarPoint_mem_idealTriangle k h0 h1 le_rfl h0.le

/-- A point of the collar line over `t` at a small distance from the side `k` is nearer to the
side `k` than to the two other sides. -/
theorem nearSide_collarPoint (k : Fin 3) {t u : ℝ} (h1 : u < 1 - t) (h2 : 2 * u < t) :
    NearSide (collarPoint k t u) k := by
  constructor
  · rw [collarPoint_add_two, collarPoint_self]
    exact h1
  · rw [collarPoint_add_two, collarPoint_add_one]
    linarith

/-- The coordinates adapted to the side `k` of a point of a collar line of that side. -/
theorem sideCoord_collarPoint (k : Fin 3) (t u : ℝ) :
    sideCoord k (collarPoint k t u) = !₂[u, u - t] := by
  ext i
  fin_cases i
  · simp
  · simp

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### The collar lines in the chart around an edge -/

/-- The points of a collar line of a glued side `k` of the face `f`, near the side, read in the
chart around that side. -/
theorem edgeChart_mkOfPlane_collarPoint (hs : SideLeTwo side) {f : F} {k : Fin 3}
    (hb : ¬ IsBoundarySide side f k) {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 ≤ u)
    (h1 : u < 1 - p) (h2 : 2 * u < p) :
    mkOfPlane side f (collarPoint k p u) ∈ edgeNhd side (side f k) ∧
      (edgeChart hs f k (mkOfPlane side f (collarPoint k p u))).1 = !₂[1 + u, u - p] := by
  have hmem : collarPoint k p u ∈ idealTriangle :=
    collarPoint_mem_idealTriangle k hp0 hp1 hu0 (by linarith)
  have hnear : NearSide (collarPoint k p u) k := nearSide_collarPoint k h1 h2
  rw [mkOfPlane_of_mem f hmem]
  have hz : mk side f ⟨collarPoint k p u, hmem⟩ ∈ edgeNhd side (side f k) :=
    ⟨f, _, k, rfl, hnear, rfl⟩
  refine ⟨hz, ?_⟩
  rw [edgeChart_coe hs f k hz, edgeChartMap_mk, edgeChartFun_self hnear,
    edgeShift_of_not_boundary hb, sideCoord_collarPoint]
  ext i
  fin_cases i
  · simp
    ring
  · simp

/-- The points of the collar line over `1 - p` of the side `l` of the face `g`, near the side,
read in the chart around the side `k` of the face `f` to which it is glued: they continue the
collar line over `p` of the side `k`. -/
theorem edgeChart_mkOfPlane_collarPoint_of_ne (hs : SideLeTwo side) {f g : F} {k l : Fin 3}
    (hne : (g, l) ≠ (f, k)) (he : side g l = side f k) {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hu0 : 0 ≤ u) (h1 : u < p) (h2 : 2 * u < 1 - p) :
    mkOfPlane side g (collarPoint l (1 - p) u) ∈ edgeNhd side (side f k) ∧
      (edgeChart hs f k (mkOfPlane side g (collarPoint l (1 - p) u))).1 = !₂[1 - u, -u - p] := by
  have hmem : collarPoint l (1 - p) u ∈ idealTriangle :=
    collarPoint_mem_idealTriangle l (by linarith) (by linarith) hu0 (by linarith)
  have hnear : NearSide (collarPoint l (1 - p) u) l :=
    nearSide_collarPoint l (by linarith) h2
  rw [mkOfPlane_of_mem g hmem]
  have hz : mk side g ⟨collarPoint l (1 - p) u, hmem⟩ ∈ edgeNhd side (side f k) :=
    ⟨g, _, l, rfl, hnear, he⟩
  refine ⟨hz, ?_⟩
  rw [edgeChart_coe hs f k hz, edgeChartMap_mk, edgeChartFun_of_ne hnear he hne,
    sideCoord_collarPoint]
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring

/-- The straight line of the plane that the two collar lines follow in the chart around the
edge. -/
theorem contDiff_collarLine (p v t₁ : ℝ) :
    ContDiff ℝ ∞ fun t : ℝ =>
      (!₂[1 + v * (t₁ - t), v * (t₁ - t) - p] : EuclideanSpace ℝ (Fin 2)) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp
    fun_prop
  · simp
    fun_prop

/-- **A curve that crosses a glued side along two collar lines is regular.**  Let the side `l`
of the face `g` be glued to the side `k` of the face `f`.  Let `γ` be a curve of the glued space
which, at the times of a set `D` near `t₁`, runs before `t₁` on the collar line over the point
`p` of the side `k` of `f`, at the distance `v * (t₁ - t)` from the side, and after `t₁` on the
collar line over the point `1 - p` of the side `l` of `g`, at the distance `v * (t - t₁)` from
the side, with `v > 0`.  Then `γ` is smooth within `D` at `t₁`, with nonzero velocity. -/
theorem mfderivWithin_ne_zero_of_collarPoint [hs : Fact (SideLeTwo side)] {f g : F}
    {k l : Fin 3} (hne : (g, l) ≠ (f, k)) (he : side g l = side f k)
    {γ : ℝ → IdealRealization side} {D : Set ℝ} {t₁ : ℝ} (ht₁ : t₁ ∈ D)
    (hD : UniqueDiffWithinAt ℝ D t₁) {p v : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hv : 0 < v)
    (h₁ : ∀ᶠ t in 𝓝[D] t₁, t ≤ t₁ → γ t = mkOfPlane side f (collarPoint k p (v * (t₁ - t))))
    (h₂ : ∀ᶠ t in 𝓝[D] t₁, t₁ ≤ t →
      γ t = mkOfPlane side g (collarPoint l (1 - p) (v * (t - t₁)))) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ D t₁ ∧ mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ D t₁ ≠ 0 := by
  have hb : ¬ IsBoundarySide side f k := fun hb => hne (hb (g, l) he)
  set ℓ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => !₂[1 + v * (t₁ - t), v * (t₁ - t) - p]
    with hℓdef
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_collarLine p v t₁
  -- a radius within which the two collar lines stay near their sides
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * (v * ε) < p ∧ 2 * (v * ε) < 1 - p := by
    refine ⟨min p (1 - p) / (4 * v), by positivity [lt_min hp0 (sub_pos.2 hp1)], ?_, ?_⟩
    · have h4 : v * (min p (1 - p) / (4 * v)) = min p (1 - p) / 4 := by
        field_simp
      rw [h4]
      linarith [min_le_left p (1 - p)]
    · have h4 : v * (min p (1 - p) / (4 * v)) = min p (1 - p) / 4 := by
        field_simp
      rw [h4]
      linarith [min_le_right p (1 - p)]
  have hball : ∀ᶠ t in 𝓝[D] t₁, |t - t₁| < ε :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t₁ hε)
  -- the curve read in the chart around the edge
  have hev : ∀ᶠ t in 𝓝[D] t₁, γ t ∈ edgeNhd side (side f k) ∧
      (edgeChart hs.out f k (γ t)).1 = ℓ t := by
    filter_upwards [h₁, h₂, hball] with t ha hb' hlt
    rw [abs_lt] at hlt
    rcases le_total t t₁ with hle | hle
    · have hu0 : 0 ≤ v * (t₁ - t) := mul_nonneg hv.le (by linarith)
      have hu : v * (t₁ - t) < v * ε := mul_lt_mul_of_pos_left (by linarith) hv
      rw [ha hle]
      exact edgeChart_mkOfPlane_collarPoint hs.out hb hp0 hp1 hu0 (by linarith) (by linarith)
    · have hu0 : 0 ≤ v * (t - t₁) := mul_nonneg hv.le (by linarith)
      have hu : v * (t - t₁) < v * ε := mul_lt_mul_of_pos_left (by linarith) hv
      rw [hb' hle]
      have h := edgeChart_mkOfPlane_collarPoint_of_ne hs.out hne he hp0 hp1 hu0
        (by linarith) (by linarith)
      refine ⟨h.1, h.2.trans ?_⟩
      rw [hℓdef]
      ext i
      fin_cases i
      · simp
        ring
      · simp
        ring
  have hev₁ := hev.self_of_nhdsWithin ht₁
  -- continuity at the crossing
  have hcont : ContinuousWithinAt γ D t₁ := by
    have hy : (𝓡∂ 2).symm (ℓ t₁) ∈ (edgeChart hs.out f k).target := by
      rw [← hev₁.2, modelSymm_coe]
      exact (edgeChart hs.out f k).map_source hev₁.1
    have h1 : ContinuousAt (fun t : ℝ => (𝓡∂ 2).symm (ℓ t)) t₁ :=
      ((𝓡∂ 2).continuous_symm.comp hℓ.continuous).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => (edgeChart hs.out f k).symm ((𝓡∂ 2).symm (ℓ t))) t₁ :=
      ContinuousAt.comp (g := (edgeChart hs.out f k).symm)
        ((edgeChart hs.out f k).continuousAt_symm hy) h1
    have hEq : ∀ᶠ t in 𝓝[D] t₁,
        γ t = (edgeChart hs.out f k).symm ((𝓡∂ 2).symm (ℓ t)) := by
      filter_upwards [hev] with t ht
      rw [← ht.2, modelSymm_coe, (edgeChart hs.out f k).left_inv ht.1]
    exact h2.continuousWithinAt.congr_of_eventuallyEq hEq (hEq.self_of_nhdsWithin ht₁)
  refine mfderivWithin_ne_zero_of_chart ht₁ hD hcont (c := edgeChart hs.out f k)
    (Or.inr ⟨f, k, rfl⟩) hev₁.1 hℓ ?_ (hev.mono fun t ht => ht.2)
  refine deriv_ne_zero_of_apply (hℓ.differentiable (by simp) _) ⟨0, ?_⟩
  have hh : HasDerivAt (fun s : ℝ => 1 + v * (t₁ - s)) (v * (0 - 1)) t₁ :=
    (((hasDerivAt_const t₁ t₁).sub (hasDerivAt_id' t₁)).const_mul v).const_add 1
  have he' : (fun s : ℝ => ℓ s 0) = fun s : ℝ => 1 + v * (t₁ - s) := by
    funext s
    simp [hℓdef]
  rw [he', hh.deriv]
  simp only [zero_sub, mul_neg, mul_one, ne_eq, neg_eq_zero]
  exact hv.ne'

/-- **The junction of two collar lines.**  Let the side `l` of the face `f₂` be glued to the side
`k` of the face `f₁`.  A curve `Γ` which, at the times `t ≤ t₁` of a set `D`, runs on the collar
line over the point `p` of the side `k` of `f₁` towards the side, at the speed `v > 0`, and at
the times `t ≥ t₁` of `D` on the collar line over the point `1 - p` of the side `l` of `f₂` away
from the side, at the same speed, is smooth within `D` at `t₁`, with nonzero velocity. -/
theorem mfderivWithin_collarJunction_ne_zero [Fact (SideLeTwo side)] {f₁ f₂ : F} {k l : Fin 3}
    (hne : (f₂, l) ≠ (f₁, k)) (hside : side f₂ l = side f₁ k) {p v t₁ : ℝ} (hv : 0 < v)
    {Γ : ℝ → IdealRealization side} {D : Set ℝ} (ht₁ : t₁ ∈ D)
    (hD : UniqueDiffWithinAt ℝ D t₁)
    (hmem₁ : ∀ t ∈ D, t ≤ t₁ → collarPoint k p (v * (t₁ - t)) ∈ idealTriangle)
    (hΓ₁ : ∀ t ∈ D, t ≤ t₁ → Γ t = mkOfPlane side f₁ (collarPoint k p (v * (t₁ - t))))
    (hΓ₂ : ∀ t ∈ D, t₁ ≤ t → Γ t = mkOfPlane side f₂ (collarPoint l (1 - p) (v * (t - t₁)))) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ Γ D t₁ ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) Γ D t₁ ≠ 0 := by
  have h0 := hmem₁ t₁ ht₁ le_rfl
  rw [sub_self, mul_zero] at h0
  have hp := (collarPoint_zero_mem_idealTriangle_iff k).1 h0
  exact mfderivWithin_ne_zero_of_collarPoint hne hside ht₁ hD hp.1 hp.2 hv
    (eventually_nhdsWithin_of_forall hΓ₁) (eventually_nhdsWithin_of_forall hΓ₂)

end IdealRealization

end Surface
