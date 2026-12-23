/-
The edges of the standard crossing, closed up by cone arcs, and their Gauss linking integral.
-/
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Analysis.GaussLinking.Cone

/-!
# The model of the standard crossing

The two bands of the standard crossing have four edges over the cube `[-3, 3]³`: the edges
`y = 1/4` and `y = -1/4` of the upper band, at the height `hill x`, and the edges `x = -1/4` and
`x = 1/4` of the lower band, at the height `-hill y`.  The edges `y = 1/4`, `x = -1/4` are closed
up by cone arcs upwards, the edges `y = -1/4`, `x = 1/4` by cone arcs downwards.  The plane
projections of the two closed curves cross four times; at three of the crossings the first curve
is above the second one, and at the point `(-1/4, -1/4)` it is below.  Hence their Gauss linking
integral, seen through a chart `Φ`, is `4π` times the sign of the Jacobian determinant of `Φ`.

## Main results

* `Skein.isInsidePair_crossingEdge`: the four edges form an inside pair of the cube.
* `Skein.gaussLinking_closure_crossingEdge`: the Gauss linking integral of the two closed curves.
-/

open Set

open scoped ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_apply)

open GaussLinking

/-- The edges `y = 1/4` of the upper band and `x = -1/4` of the lower band of the standard
crossing, over the cube, in coordinates: `v ↦ overStrip (-3 + 6 v, 1)` and
`v ↦ underStrip (-3 + 6 v, -1)`. -/
def crossingEdgePos : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![fun v => coords3 (overStrip (-3 + 6 * v, 1)), fun v => coords3 (underStrip (-3 + 6 * v, -1))]

/-- The edges `y = -1/4` of the upper band and `x = 1/4` of the lower band of the standard
crossing, over the cube, in coordinates: `v ↦ overStrip (-3 + 6 v, -1)` and
`v ↦ underStrip (-3 + 6 v, 1)`. -/
def crossingEdgeNeg : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![fun v => coords3 (overStrip (-3 + 6 * v, -1)), fun v => coords3 (underStrip (-3 + 6 * v, 1))]

/-! ### The four edges in coordinates -/

/-- The edge `y = 1/4` of the upper band. -/
theorem crossingEdgePos_zero (v : ℝ) :
    crossingEdgePos 0 v = (-3 + 6 * v, 1 / 4, hill (-3 + 6 * v)) := by
  simp [crossingEdgePos, coords3_apply]

/-- The edge `x = -1/4` of the lower band. -/
theorem crossingEdgePos_one (v : ℝ) :
    crossingEdgePos 1 v = (-1 / 4, -3 + 6 * v, -hill (-3 + 6 * v)) := by
  simp [crossingEdgePos, coords3_apply]

/-- The edge `y = -1/4` of the upper band. -/
theorem crossingEdgeNeg_zero (v : ℝ) :
    crossingEdgeNeg 0 v = (-3 + 6 * v, -1 / 4, hill (-3 + 6 * v)) := by
  simp [crossingEdgeNeg, coords3_apply]

/-- The edge `x = 1/4` of the lower band. -/
theorem crossingEdgeNeg_one (v : ℝ) :
    crossingEdgeNeg 1 v = (1 / 4, -3 + 6 * v, -hill (-3 + 6 * v)) := by
  simp [crossingEdgeNeg, coords3_apply]

/-- The height of the edges along their parameter is twice continuously differentiable. -/
theorem contDiff_hill_edgeParam : ContDiff ℝ 2 fun v : ℝ => hill (-3 + 6 * v) :=
  (contDiff_hill.of_le (WithTop.coe_le_coe.2 le_top)).comp
    (contDiff_const.add (contDiff_const.mul contDiff_id))

/-- The hill function has absolute value at most `1`. -/
theorem abs_hill_le_one (x : ℝ) : |hill x| ≤ 1 :=
  abs_le.2 ⟨by linarith [hill_nonneg x], hill_le_one x⟩

/-- The hill function vanishes at the ends of the edges. -/
theorem hill_edgeParam_end {v : ℝ} (hv : v = 0 ∨ v = 1) : hill (-3 + 6 * v) = 0 := by
  rcases hv with rfl | rfl <;> exact hill_eq_zero (by norm_num)

/-- The hill function is positive at `1/4` and at `-1/4`. -/
theorem hill_quarter_pos : 0 < hill (1 / 4) ∧ 0 < hill (-1 / 4) :=
  ⟨hill_pos (by norm_num), hill_pos (by norm_num)⟩

/-- The edges of the standard crossing form an inside pair of the cube. -/
theorem isInsidePair_crossingEdge : IsInsidePair crossingEdgePos crossingEdgeNeg := by
  have hc : ContDiff ℝ 2 fun v : ℝ => -3 + 6 * v :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hx : ∀ v ∈ Icc (0 : ℝ) 1, |-3 + 6 * v| ≤ 3 := fun v hv =>
    abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hx' : ∀ v ∈ Ioo (0 : ℝ) 1, |-3 + 6 * v| < 3 := fun v hv =>
    abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hxe : ∀ v : ℝ, v = 0 ∨ v = 1 → |-3 + 6 * v| = 3 := by
    rintro v (rfl | rfl) <;> norm_num
  have hq : |(1 / 4 : ℝ)| ≤ 3 ∧ |(-1 / 4 : ℝ)| ≤ 3 :=
    ⟨abs_le.2 ⟨by norm_num, by norm_num⟩, abs_le.2 ⟨by norm_num, by norm_num⟩⟩
  have hq' : |(1 / 4 : ℝ)| < 3 ∧ |(-1 / 4 : ℝ)| < 3 :=
    ⟨abs_lt.2 ⟨by norm_num, by norm_num⟩, abs_lt.2 ⟨by norm_num, by norm_num⟩⟩
  have hh : ∀ x : ℝ, |hill x| ≤ 3 := fun x => (abs_hill_le_one x).trans (by norm_num)
  have hP0 : crossingEdgePos 0 = fun v => (-3 + 6 * v, 1 / 4, hill (-3 + 6 * v)) :=
    funext crossingEdgePos_zero
  have hP1 : crossingEdgePos 1 = fun v => (-1 / 4, -3 + 6 * v, -hill (-3 + 6 * v)) :=
    funext crossingEdgePos_one
  have hN0 : crossingEdgeNeg 0 = fun v => (-3 + 6 * v, -1 / 4, hill (-3 + 6 * v)) :=
    funext crossingEdgeNeg_zero
  have hN1 : crossingEdgeNeg 1 = fun v => (1 / 4, -3 + 6 * v, -hill (-3 + 6 * v)) :=
    funext crossingEdgeNeg_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [hP0]
      exact hc.prodMk (contDiff_const.prodMk contDiff_hill_edgeParam)
    · rw [hP1]
      exact contDiff_const.prodMk (hc.prodMk contDiff_hill_edgeParam.neg)
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [hN0]
      exact hc.prodMk (contDiff_const.prodMk contDiff_hill_edgeParam)
    · rw [hN1]
      exact contDiff_const.prodMk (hc.prodMk contDiff_hill_edgeParam.neg)
  · refine Fin.forall_fin_two.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [crossingEdgePos_zero]
      exact ⟨⟨hx v hv, hq.1, hh _⟩, abs_hill_le_one _⟩
    · rw [crossingEdgePos_one]
      exact ⟨⟨hq.2, hx v hv, by rw [abs_neg]; exact hh _⟩,
        by rw [abs_neg]; exact abs_hill_le_one _⟩
  · refine Fin.forall_fin_two.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [crossingEdgeNeg_zero]
      exact ⟨⟨hx v hv, hq.2, hh _⟩, abs_hill_le_one _⟩
    · rw [crossingEdgeNeg_one]
      exact ⟨⟨hq.1, hx v hv, by rw [abs_neg]; exact hh _⟩,
        by rw [abs_neg]; exact abs_hill_le_one _⟩
  · refine Fin.forall_fin_two.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [crossingEdgePos_zero]
      exact max_lt (hx' v hv) hq'.1
    · rw [crossingEdgePos_one]
      exact max_lt hq'.2 (hx' v hv)
  · refine Fin.forall_fin_two.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [crossingEdgeNeg_zero]
      exact max_lt (hx' v hv) hq'.2
    · rw [crossingEdgeNeg_one]
      exact max_lt hq'.1 (hx' v hv)
  · refine Fin.forall_fin_two.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [crossingEdgePos_zero]
      refine ⟨hill_edgeParam_end hv, ?_⟩
      show max |-3 + 6 * v| |(1 / 4 : ℝ)| = 3
      rw [hxe v hv]
      exact max_eq_left hq.1
    · rw [crossingEdgePos_one]
      refine ⟨by show -hill (-3 + 6 * v) = 0; rw [hill_edgeParam_end hv, neg_zero], ?_⟩
      show max |(-1 / 4 : ℝ)| |-3 + 6 * v| = 3
      rw [hxe v hv]
      exact max_eq_right hq.2
  · refine Fin.forall_fin_two.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [crossingEdgeNeg_zero]
      refine ⟨hill_edgeParam_end hv, ?_⟩
      show max |-3 + 6 * v| |(-1 / 4 : ℝ)| = 3
      rw [hxe v hv]
      exact max_eq_left hq.2
    · rw [crossingEdgeNeg_one]
      refine ⟨by show -hill (-3 + 6 * v) = 0; rw [hill_edgeParam_end hv, neg_zero], ?_⟩
      show max |(1 / 4 : ℝ)| |-3 + 6 * v| = 3
      rw [hxe v hv]
      exact max_eq_right hq.1
  · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · intro u _ v _ h
      rw [crossingEdgePos_zero, crossingEdgeNeg_zero] at h
      have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1
      norm_num at h2
    · intro u _ v _ h
      rw [crossingEdgePos_zero, crossingEdgeNeg_one] at h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1
      have h3 := (Prod.mk.inj (Prod.mk.inj h).2).2
      rw [h1, ← h2] at h3
      linarith [hill_quarter_pos.1]
    · intro u _ v _ h
      rw [crossingEdgePos_one, crossingEdgeNeg_zero] at h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1
      have h3 := (Prod.mk.inj (Prod.mk.inj h).2).2
      rw [h2, ← h1] at h3
      linarith [hill_quarter_pos.2]
    · intro u _ v _ h
      rw [crossingEdgePos_one, crossingEdgeNeg_one] at h
      have h1 := (Prod.mk.inj h).1
      norm_num at h1
  · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · intro u v _ _ h
      rw [crossingEdgePos_zero, crossingEdgeNeg_zero] at h
      have h2 := (Prod.mk.inj h).2
      norm_num at h2
    · intro u v hu _ h
      rw [crossingEdgePos_zero, crossingEdgeNeg_one] at h
      have h1 : -3 + 6 * u = 1 / 4 := (Prod.mk.inj h).1
      rcases hu with rfl | rfl <;> norm_num at h1
    · intro u v _ hv h
      rw [crossingEdgePos_one, crossingEdgeNeg_zero] at h
      have h1 : (-1 / 4 : ℝ) = -3 + 6 * v := (Prod.mk.inj h).1
      rcases hv with rfl | rfl <;> norm_num at h1
    · intro u v _ _ h
      rw [crossingEdgePos_one, crossingEdgeNeg_one] at h
      have h1 := (Prod.mk.inj h).1
      norm_num at h1

/-! ### The points of the two closed curves -/

/-- Every point of the closed curve obtained by closing up two arcs by cone arcs lies on one of
the two arcs, on the vertical part of the cone arc over one of their end points, or at the
height `2σ`. -/
theorem crossingModel_chain_cases (j : Fin 2 → ℝ → ℝ × ℝ × ℝ) (σ s : ℝ) :
    (∃ r, ∃ v ∈ Icc (0 : ℝ) 1, chain (closure j σ) s = j r v) ∨
      (∃ r e, (e = 0 ∨ e = 1) ∧ ∃ z ∈ Icc (0 : ℝ) 2,
        chain (closure j σ) s = ((j r e).1, (j r e).2.1, σ * z)) ∨
      (chain (closure j σ) s).2.2 = 2 * σ := by
  obtain ⟨q, v, hv, e⟩ := exists_chain_eq (closure j σ) s
  rcases closure_eq j σ q with ⟨r, h⟩ | ⟨r, e', he', h | h⟩
  · exact Or.inl ⟨r, v, hv, by rw [e, h]⟩
  · rcases cone_eq σ (j r e') v with ⟨z, hz, hc⟩ | ⟨l, hl, hc⟩
    · exact Or.inr (Or.inl ⟨r, e', he', z, hz, by rw [e, h, hc]⟩)
    · exact Or.inr (Or.inr (by rw [e, h, hc]))
  · have e2 : chain (closure j σ) s = cone σ (j r e') (1 - v) := by rw [e, h]
    rcases cone_eq σ (j r e') (1 - v) with ⟨z, hz, hc⟩ | ⟨l, hl, hc⟩
    · exact Or.inr (Or.inl ⟨r, e', he', z, hz, by rw [e2, hc]⟩)
    · exact Or.inr (Or.inr (by rw [e2, hc]))

/-- The closed curve obtained by closing up two arcs of the cube by cone arcs to the height `2`
or `-2` stays in the cube. -/
theorem crossingModel_chain_mem_cube {j : Fin 2 → ℝ → ℝ × ℝ × ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hj : ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, j r v ∈ cube) (s : ℝ) : chain (closure j σ) s ∈ cube := by
  have he : ∀ e : ℝ, e = 0 ∨ e = 1 → e ∈ Icc (0 : ℝ) 1 := by
    rintro e (rfl | rfl) <;> simp
  obtain ⟨q, v, hv, e⟩ := exists_chain_eq (closure j σ) s
  rcases closure_eq j σ q with ⟨r, h⟩ | ⟨r, e', he', h | h⟩
  · rw [e, h]
    exact hj r v hv
  · rw [e, h]
    exact cone_mem_cube hσ (hj r e' (he e' he')) v
  · have e2 : chain (closure j σ) s = cone σ (j r e') (1 - v) := by rw [e, h]
    rw [e2]
    exact cone_mem_cube hσ (hj r e' (he e' he')) (1 - v)

/-- The points of the first closed curve: on the edge `y = 1/4` at the height `hill x`, on the
edge `x = -1/4` at the height `-hill y`, or on a cone arc: at a height `≥ 0`, and at the height
`2` or over one of the four end points `(±3, 1/4)`, `(-1/4, ±3)`. -/
theorem crossingEdgePos_chain_cases (s : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : chain (closure crossingEdgePos 1) s = p) :
    (p.2.1 = 1 / 4 ∧ p.2.2 = hill p.1) ∨ (p.1 = -1 / 4 ∧ p.2.2 = -hill p.2.1) ∨
      (0 ≤ p.2.2 ∧ (p.2.2 = 2 ∨ (p.2.1 = 1 / 4 ∧ (p.1 = 3 ∨ p.1 = -3)) ∨
        (p.1 = -1 / 4 ∧ (p.2.1 = 3 ∨ p.2.1 = -3)))) := by
  subst hp
  rcases crossingModel_chain_cases crossingEdgePos 1 s with ⟨r, v, -, h⟩ | ⟨r, e, he, z, hz, h⟩ | h
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    · rw [h, crossingEdgePos_zero]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [h, crossingEdgePos_one]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · refine Or.inr (Or.inr ?_)
    obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    · rw [h, crossingEdgePos_zero]
      refine ⟨by show 0 ≤ 1 * z; linarith [hz.1], Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
      show -3 + 6 * e = 3 ∨ -3 + 6 * e = -3
      rcases he with rfl | rfl <;> norm_num
    · rw [h, crossingEdgePos_one]
      refine ⟨by show 0 ≤ 1 * z; linarith [hz.1], Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
      show -3 + 6 * e = 3 ∨ -3 + 6 * e = -3
      rcases he with rfl | rfl <;> norm_num
  · exact Or.inr (Or.inr ⟨by rw [h]; norm_num, Or.inl (by rw [h]; norm_num)⟩)

/-- The points of the second closed curve: on the edge `y = -1/4` at the height `hill x`, on the
edge `x = 1/4` at the height `-hill y`, or on a cone arc: at a height `≤ 0`, and at the height
`-2` or under one of the four end points `(±3, -1/4)`, `(1/4, ±3)`. -/
theorem crossingEdgeNeg_chain_cases (t : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : chain (closure crossingEdgeNeg (-1)) t = p) :
    (p.2.1 = -1 / 4 ∧ p.2.2 = hill p.1) ∨ (p.1 = 1 / 4 ∧ p.2.2 = -hill p.2.1) ∨
      (p.2.2 ≤ 0 ∧ (p.2.2 = -2 ∨ (p.2.1 = -1 / 4 ∧ (p.1 = 3 ∨ p.1 = -3)) ∨
        (p.1 = 1 / 4 ∧ (p.2.1 = 3 ∨ p.2.1 = -3)))) := by
  subst hp
  rcases crossingModel_chain_cases crossingEdgeNeg (-1) t with
    ⟨r, v, -, h⟩ | ⟨r, e, he, z, hz, h⟩ | h
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    · rw [h, crossingEdgeNeg_zero]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [h, crossingEdgeNeg_one]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · refine Or.inr (Or.inr ?_)
    obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    · rw [h, crossingEdgeNeg_zero]
      refine ⟨by show -1 * z ≤ 0; linarith [hz.1], Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
      show -3 + 6 * e = 3 ∨ -3 + 6 * e = -3
      rcases he with rfl | rfl <;> norm_num
    · rw [h, crossingEdgeNeg_one]
      refine ⟨by show -1 * z ≤ 0; linarith [hz.1], Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
      show -3 + 6 * e = 3 ∨ -3 + 6 * e = -3
      rcases he with rfl | rfl <;> norm_num
  · exact Or.inr (Or.inr ⟨by rw [h]; norm_num, Or.inl (by rw [h]; norm_num)⟩)

/-! ### The crossing at `(-1/4, -1/4)` -/

/-- A cone arc over a point `e` does not pass through a point whose plane projection differs from
that of `e` and whose height is not `2σ`. -/
theorem crossingModel_cone_ne {σ : ℝ} {e p : ℝ × ℝ × ℝ} (h1 : e.1 ≠ p.1 ∨ e.2.1 ≠ p.2.1)
    (h2 : p.2.2 ≠ 2 * σ) (v : ℝ) : cone σ e v ≠ p := by
  rcases cone_eq σ e v with ⟨z, hz, hc⟩ | ⟨l, hl, hc⟩
  · rw [hc]
    rintro rfl
    rcases h1 with h | h <;> exact h rfl
  · rw [hc]
    rintro rfl
    exact h2 rfl

/-- The six arcs of the first closed curve pass through the point `(-1/4, -1/4, -hill (-1/4))`
only once: the edge `x = -1/4` of the lower band, at the parameter `11/24`. -/
theorem crossingEdgePos_closure_eq_unique (q : ZMod 6) (v : ℝ) (_ : v ∈ Icc (0 : ℝ) 1)
    (h : closure crossingEdgePos 1 q v = (-1 / 4, -1 / 4, -hill (-1 / 4))) :
    q = 3 ∧ v = 11 / 24 := by
  have hz : ((-1 / 4, -1 / 4, -hill (-1 / 4)) : ℝ × ℝ × ℝ).2.2 ≠ 2 * 1 := by
    show -hill (-1 / 4) ≠ 2 * 1
    linarith [hill_quarter_pos.2]
  have key : ∀ q : Fin 6,
      closure crossingEdgePos 1 q v = (-1 / 4, -1 / 4, -hill (-1 / 4)) → q = 3 ∧ v = 11 / 24 := by
    intro q h
    fin_cases q
    · exfalso
      have h' : crossingEdgePos 0 v = (-1 / 4, -1 / 4, -hill (-1 / 4)) := h
      rw [crossingEdgePos_zero] at h'
      have h2 := (Prod.mk.inj (Prod.mk.inj h').2).1
      norm_num at h2
    · exfalso
      refine crossingModel_cone_ne (σ := 1) (e := crossingEdgePos 0 1) (Or.inr ?_) hz v h
      rw [crossingEdgePos_zero]
      norm_num
    · exfalso
      refine crossingModel_cone_ne (σ := 1) (e := crossingEdgePos 1 0) (Or.inr ?_) hz (1 - v) h
      rw [crossingEdgePos_one]
      norm_num
    · have h' : crossingEdgePos 1 v = (-1 / 4, -1 / 4, -hill (-1 / 4)) := h
      rw [crossingEdgePos_one] at h'
      have h2 : -3 + 6 * v = -1 / 4 := (Prod.mk.inj (Prod.mk.inj h').2).1
      exact ⟨rfl, by linarith⟩
    · exfalso
      refine crossingModel_cone_ne (σ := 1) (e := crossingEdgePos 1 1) (Or.inr ?_) hz v h
      rw [crossingEdgePos_one]
      norm_num
    · exfalso
      refine crossingModel_cone_ne (σ := 1) (e := crossingEdgePos 0 0) (Or.inr ?_) hz (1 - v) h
      rw [crossingEdgePos_zero]
      norm_num
  exact key q h

/-- The six arcs of the second closed curve pass through the point `(-1/4, -1/4, hill (-1/4))`
only once: the edge `y = -1/4` of the upper band, at the parameter `11/24`. -/
theorem crossingEdgeNeg_closure_eq_unique (q : ZMod 6) (v : ℝ) (_ : v ∈ Icc (0 : ℝ) 1)
    (h : closure crossingEdgeNeg (-1) q v = (-1 / 4, -1 / 4, hill (-1 / 4))) :
    q = 0 ∧ v = 11 / 24 := by
  have hz : ((-1 / 4, -1 / 4, hill (-1 / 4)) : ℝ × ℝ × ℝ).2.2 ≠ 2 * -1 := by
    show hill (-1 / 4) ≠ 2 * -1
    linarith [hill_quarter_pos.2]
  have key : ∀ q : Fin 6,
      closure crossingEdgeNeg (-1) q v = (-1 / 4, -1 / 4, hill (-1 / 4)) → q = 0 ∧ v = 11 / 24 := by
    intro q h
    fin_cases q
    · have h' : crossingEdgeNeg 0 v = (-1 / 4, -1 / 4, hill (-1 / 4)) := h
      rw [crossingEdgeNeg_zero] at h'
      have h1 : -3 + 6 * v = -1 / 4 := (Prod.mk.inj h').1
      exact ⟨rfl, by linarith⟩
    · exfalso
      refine crossingModel_cone_ne (σ := -1) (e := crossingEdgeNeg 0 1) (Or.inl ?_) hz v h
      rw [crossingEdgeNeg_zero]
      norm_num
    · exfalso
      refine crossingModel_cone_ne (σ := -1) (e := crossingEdgeNeg 1 0) (Or.inl ?_) hz (1 - v) h
      rw [crossingEdgeNeg_one]
      norm_num
    · exfalso
      have h' : crossingEdgeNeg 1 v = (-1 / 4, -1 / 4, hill (-1 / 4)) := h
      rw [crossingEdgeNeg_one] at h'
      have h1 := (Prod.mk.inj h').1
      norm_num at h1
    · exfalso
      refine crossingModel_cone_ne (σ := -1) (e := crossingEdgeNeg 1 1) (Or.inl ?_) hz v h
      rw [crossingEdgeNeg_one]
      norm_num
    · exfalso
      refine crossingModel_cone_ne (σ := -1) (e := crossingEdgeNeg 0 0) (Or.inl ?_) hz (1 - v) h
      rw [crossingEdgeNeg_zero]
      norm_num
  exact key q h

/-- The velocity of the edge `x = -1/4` of the lower band at the crossing: it runs in the
direction of the `y`-axis. -/
theorem deriv_crossingEdgePos_one :
    ∃ d : ℝ, deriv (crossingEdgePos 1) (11 / 24) = (0, 6, d) := by
  have e : crossingEdgePos 1 = fun v => (-1 / 4, -3 + 6 * v, -hill (-3 + 6 * v)) :=
    funext crossingEdgePos_one
  have h6 : HasDerivAt (fun v : ℝ => -3 + 6 * v) 6 (11 / 24) := by
    simpa using ((hasDerivAt_id (11 / 24 : ℝ)).const_mul 6).const_add (-3)
  have hh : HasDerivAt (fun v : ℝ => -hill (-3 + 6 * v))
      (deriv (fun v : ℝ => -hill (-3 + 6 * v)) (11 / 24)) (11 / 24) :=
    ((contDiff_hill_edgeParam.neg.differentiable (by norm_num)) _).hasDerivAt
  refine ⟨deriv (fun v : ℝ => -hill (-3 + 6 * v)) (11 / 24), ?_⟩
  rw [e]
  exact ((hasDerivAt_const (11 / 24 : ℝ) (-1 / 4 : ℝ)).prodMk (h6.prodMk hh)).deriv

/-- The velocity of the edge `y = -1/4` of the upper band at the crossing: it runs in the
direction of the `x`-axis. -/
theorem deriv_crossingEdgeNeg_zero :
    ∃ d : ℝ, deriv (crossingEdgeNeg 0) (11 / 24) = (6, 0, d) := by
  have e : crossingEdgeNeg 0 = fun v => (-3 + 6 * v, -1 / 4, hill (-3 + 6 * v)) :=
    funext crossingEdgeNeg_zero
  have h6 : HasDerivAt (fun v : ℝ => -3 + 6 * v) 6 (11 / 24) := by
    simpa using ((hasDerivAt_id (11 / 24 : ℝ)).const_mul 6).const_add (-3)
  have hh : HasDerivAt (fun v : ℝ => hill (-3 + 6 * v))
      (deriv (fun v : ℝ => hill (-3 + 6 * v)) (11 / 24)) (11 / 24) :=
    ((contDiff_hill_edgeParam.differentiable (by norm_num)) _).hasDerivAt
  refine ⟨deriv (fun v : ℝ => hill (-3 + 6 * v)) (11 / 24), ?_⟩
  rw [e]
  exact (h6.prodMk ((hasDerivAt_const (11 / 24 : ℝ) (-1 / 4 : ℝ)).prodMk hh)).deriv

/-- **The model of the crossing.**  Close up the edges `y = 1/4`, `x = -1/4` of the standard
crossing by cone arcs upwards and the edges `y = -1/4`, `x = 1/4` by cone arcs downwards.  For a
map `Φ` which is injective on the cube, with Jacobian determinant of constant sign `ε`, the
Gauss linking integral of the images of the two closed curves is `4π` times the sign of `ε`:
the curves cross once with the first below the second, at the point `(-1/4, -1/4)` of the
plane. -/
theorem gaussLinking_closure_crossingEdge {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hinj : InjOn Φ cube) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
      (fderiv ℝ Φ p (0, 0, 1))) :
    gaussLinking 1 (fun s => Φ (chain (closure crossingEdgePos 1) s))
      (fun t => Φ (chain (closure crossingEdgeNeg (-1)) t)) = 4 * Real.pi * Real.sign ε := by
  have hI := isInsidePair_crossingEdge
  have hjP : ∀ q, closure crossingEdgePos 1 q 1 = closure crossingEdgePos 1 (q + 1) 0 :=
    closure_junction 1 fun r v hv => (hI.end_pos r v hv).1
  have hjN : ∀ q, closure crossingEdgeNeg (-1) q 1 = closure crossingEdgeNeg (-1) (q + 1) 0 :=
    closure_junction (-1) fun r v hv => (hI.end_neg r v hv).1
  have h₁ : ContDiff ℝ 2 (chain (closure crossingEdgePos 1)) :=
    contDiff_chain (n := 2)
      (fun q => contDiff_closure 1 (WithTop.coe_le_coe.2 le_top) hI.contDiff_pos q) hjP
  have h₂ : ContDiff ℝ 2 (chain (closure crossingEdgeNeg (-1))) :=
    contDiff_chain (n := 2)
      (fun q => contDiff_closure (-1) (WithTop.coe_le_coe.2 le_top) hI.contDiff_neg q) hjN
  have hm₁ : ∀ s, chain (closure crossingEdgePos 1) s ∈ cube :=
    crossingModel_chain_mem_cube (Or.inl rfl) fun r v hv => (hI.mem_pos r v hv).1
  have hm₂ : ∀ t, chain (closure crossingEdgeNeg (-1)) t ∈ cube :=
    crossingModel_chain_mem_cube (Or.inr rfl) fun r v hv => (hI.mem_neg r v hv).1
  -- the two passages through the crossing
  obtain ⟨s₀, r₁, hr₁, hs₀, hd₁, hu₁⟩ := exists_chain_eq_unique (γ := closure crossingEdgePos 1)
    (fun q => contDiff_closure 1 (WithTop.coe_le_coe.2 le_top)
      (fun r => (hI.contDiff_pos r).of_le one_le_two) q) hjP
    (q₀ := 3) (v₀ := 11 / 24) (p := (-1 / 4, -1 / 4, -hill (-1 / 4)))
    ⟨by norm_num, by norm_num⟩
    (by
      show crossingEdgePos 1 (11 / 24) = (-1 / 4, -1 / 4, -hill (-1 / 4))
      rw [crossingEdgePos_one]
      norm_num)
    crossingEdgePos_closure_eq_unique
  obtain ⟨t₀, r₂, hr₂, ht₀, hd₂, hu₂⟩ := exists_chain_eq_unique (γ := closure crossingEdgeNeg (-1))
    (fun q => contDiff_closure (-1) (WithTop.coe_le_coe.2 le_top)
      (fun r => (hI.contDiff_neg r).of_le one_le_two) q) hjN
    (q₀ := 0) (v₀ := 11 / 24) (p := (-1 / 4, -1 / 4, hill (-1 / 4)))
    ⟨by norm_num, by norm_num⟩
    (by
      show crossingEdgeNeg 0 (11 / 24) = (-1 / 4, -1 / 4, hill (-1 / 4))
      rw [crossingEdgeNeg_zero]
      norm_num)
    crossingEdgeNeg_closure_eq_unique
  obtain ⟨d₁, hdP⟩ := deriv_crossingEdgePos_one
  obtain ⟨d₂, hdN⟩ := deriv_crossingEdgeNeg_zero
  have hd₁' : deriv (chain (closure crossingEdgePos 1)) s₀ = r₁ • ((0 : ℝ), (6 : ℝ), d₁) := by
    rw [hd₁]
    exact congrArg (fun w : ℝ × ℝ × ℝ => r₁ • w) hdP
  have hd₂' : deriv (chain (closure crossingEdgeNeg (-1))) t₀ = r₂ • ((6 : ℝ), (0 : ℝ), d₂) := by
    rw [hd₂]
    exact congrArg (fun w : ℝ × ℝ × ℝ => r₂ • w) hdN
  have hD : (deriv (chain (closure crossingEdgePos 1)) s₀).1 *
        (deriv (chain (closure crossingEdgeNeg (-1))) t₀).2.1 -
      (deriv (chain (closure crossingEdgePos 1)) s₀).2.1 *
        (deriv (chain (closure crossingEdgeNeg (-1))) t₀).1 = -(36 * (r₁ * r₂)) := by
    rw [hd₁', hd₂']
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hneg : -(36 * (r₁ * r₂)) < 0 := by
    have := mul_pos hr₁ hr₂
    linarith
  -- the projections meet only where the first curve is above, or at the crossing
  have honly : ∀ s t,
      (chain (closure crossingEdgePos 1) s).1 = (chain (closure crossingEdgeNeg (-1)) t).1 →
      (chain (closure crossingEdgePos 1) s).2.1 = (chain (closure crossingEdgeNeg (-1)) t).2.1 →
      (chain (closure crossingEdgeNeg (-1)) t).2.2 < (chain (closure crossingEdgePos 1) s).2.2 ∨
        ((∃ m : ℤ, s = s₀ + m) ∧ ∃ n : ℤ, t = t₀ + n) := by
    intro s t
    obtain ⟨p, hp⟩ : ∃ p, chain (closure crossingEdgePos 1) s = p := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p', chain (closure crossingEdgeNeg (-1)) t = p' := ⟨_, rfl⟩
    rw [hp, hp']
    intro h1 h2
    have b1 := hill_nonneg p.1
    have b2 := hill_le_one p.2.1
    have b3 := hill_le_one p'.1
    have b4 := hill_nonneg p'.2.1
    rcases crossingEdgePos_chain_cases s hp with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a0, a⟩ <;>
      rcases crossingEdgeNeg_chain_cases t hp' with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c0, c⟩
    · exfalso
      linarith
    · left
      have e1 : p.1 = 1 / 4 := by linarith
      have e2 : p'.2.1 = 1 / 4 := by linarith
      rw [a2, c2, e1, e2]
      linarith [hill_quarter_pos.1]
    · rcases c with c | ⟨c, c' | c'⟩ | ⟨c, c' | c'⟩ <;>
        first | (exfalso; linarith) | (left; linarith)
    · right
      have e1 : p.2.1 = -1 / 4 := by linarith
      have e2 : p'.1 = -1 / 4 := by linarith
      refine ⟨hu₁ s ?_, hu₂ t ?_⟩
      · rw [hp]
        refine Prod.ext a1 (Prod.ext e1 ?_)
        show p.2.2 = -hill (-1 / 4)
        rw [a2, e1]
      · rw [hp']
        refine Prod.ext e2 (Prod.ext c1 ?_)
        show p'.2.2 = hill (-1 / 4)
        rw [c2, e2]
    · exfalso
      linarith
    · rcases c with c | ⟨c, c' | c'⟩ | ⟨c, c' | c'⟩ <;>
        first | (exfalso; linarith) | (left; linarith)
    · rcases a with a | ⟨a, a' | a'⟩ | ⟨a, a' | a'⟩ <;>
        first | (exfalso; linarith) | (left; linarith)
    · rcases a with a | ⟨a, a' | a'⟩ | ⟨a, a' | a'⟩ <;>
        first | (exfalso; linarith) | (left; linarith)
    · rcases a with a | ⟨a, a' | a'⟩ | ⟨a, a' | a'⟩ <;>
        rcases c with c | ⟨c, c' | c'⟩ | ⟨c, c' | c'⟩ <;>
        first | (exfalso; linarith) | (left; linarith)
  have key := gaussLinking_comp_eq_of_one_below hΦ hinj hε h₁ h₂ (chain_periodic _)
    (chain_periodic _) hm₁ hm₂ (s₀ := s₀) (t₀ := t₀) (by rw [hs₀, ht₀]) (by rw [hs₀, ht₀])
    (by
      rw [hs₀, ht₀]
      show -hill (-1 / 4) < hill (-1 / 4)
      linarith [hill_quarter_pos.2])
    honly (by rw [hD]; exact hneg.ne)
  rw [key, hD, Real.sign_of_neg hneg]
  ring

end Skein
