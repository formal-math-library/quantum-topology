import Canon.Lemmas.Manifold.FlatTorusAtlas

/-!
# Tests of the translation charts of the flat torus

Values of the charts, their inverse on a point, the domains, and their change of coordinates.
-/


namespace LagrangianTorusModel

open Set

attribute [local instance] fact_period_pos

/-- In the chart cut at the origin the point `(1/4, 3/4)` has these coordinates, in this order. -/
theorem chart2_zero_quarter :
    chart2 0 0 (((1 / 4 : ℝ) : T), ((3 / 4 : ℝ) : T)) = pt (1 / 4) (3 / 4) := by
  show pt (rep 0 ((1 / 4 : ℝ) : T) - 0) (rep 0 ((3 / 4 : ℝ) : T) - 0) = _
  rw [rep_coe ⟨by norm_num, by norm_num⟩, rep_coe ⟨by norm_num, by norm_num⟩, sub_zero, sub_zero]

/-- The chart cut at `(1/2, 1/2)` puts the point `(3/4, 1)` at `(1/4, 1/2)`. -/
theorem chart2_half_value :
    chart2 (1 / 2) (1 / 2) (((3 / 4 : ℝ) : T), ((1 : ℝ) : T)) = pt (1 / 4) (1 / 2) := by
  show pt (rep (1 / 2) ((3 / 4 : ℝ) : T) - 1 / 2) (rep (1 / 2) ((1 : ℝ) : T) - 1 / 2) = _
  rw [rep_coe ⟨by norm_num, by norm_num⟩, rep_coe ⟨by norm_num, by norm_num⟩]
  norm_num

/-- The point of the torus over the centre of the square of a chart. -/
theorem chart2_symm_center (a₁ a₂ : ℝ) :
    (chart2 a₁ a₂).symm (pt (1 / 2) (1 / 2)) = (((a₁ + 1 / 2 : ℝ) : T), ((a₂ + 1 / 2 : ℝ) : T)) := by
  show (((1 / 2 + a₁ : ℝ) : T), ((1 / 2 + a₂ : ℝ) : T)) = _
  rw [add_comm a₁, add_comm a₂]

/-- Non-example. A point on either circle through the corner is outside the chart. -/
theorem chart2_corner_notMem (a₁ a₂ : ℝ) (θ : T) :
    ((a₁ : T), θ) ∉ (chart2 a₁ a₂).source ∧ (θ, (a₂ : T)) ∉ (chart2 a₁ a₂).source :=
  ⟨fun h => h.1 rfl, fun h => h.2 rfl⟩

/-- The charts cover the torus. -/
theorem exists_chart2_mem (p : Y2) : ∃ a₁ a₂, p ∈ (chart2 a₁ a₂).source :=
  ⟨ctr p.1, ctr p.2, ne_ctr _, ne_ctr _⟩

/-- The image of a chart is the open unit square. -/
theorem chart2_image (a₁ a₂ : ℝ) :
    chart2 a₁ a₂ '' (chart2 a₁ a₂).source = {q | q 0 ∈ Ioo (0 : ℝ) 1 ∧ q 1 ∈ Ioo (0 : ℝ) 1} :=
  (chart2 a₁ a₂).image_source_eq_target

end LagrangianTorusModel
