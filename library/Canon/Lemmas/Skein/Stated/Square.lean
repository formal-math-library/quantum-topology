import Canon.Skein.Surface.ThickenedOrientation

/-!
# The square `[-1,1]²`

The square as a surface with corners: its boundary, and its mirror image. For maps of the thickened
square that keep the vertical direction and the height, the determinant is the planar one.
-/

noncomputable section

open Set ThickenedOrientation
open scoped Manifold ContDiff

namespace SquareEdgeChart

/-- The square `[-1,1]²`. -/
abbrev Square : Type := Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1

/-- The model of the square, with corners. -/
abbrev model := (𝓡∂ 1).prod (𝓡∂ 1)

/-- The model vector space of the square has dimension `2`. -/
theorem fact_finrank : Fact (Module.finrank ℝ (E1 × E1) = 2) :=
  ⟨by simp [Module.finrank_prod]⟩

/-- The model vector space of the thickened square has dimension `3`. -/
theorem fact_finrank_thick : Fact (Module.finrank ℝ ((E1 × E1) × E1) = 3) :=
  ⟨finrank_thickenedSquare⟩

attribute [local instance] fact_finrank fact_finrank_thick

/-- Membership in the boundary of `[-1,1]`. -/
theorem mem_boundary_interval (a : Icc (-1 : ℝ) 1) :
    a ∈ (𝓡∂ 1).boundary (Icc (-1 : ℝ) 1) ↔ (a : ℝ) = -1 ∨ (a : ℝ) = 1 := by
  rw [boundary_Icc]
  simp only [mem_insert_iff, mem_singleton_iff]
  exact or_congr Subtype.ext_iff Subtype.ext_iff

/-- Membership in the boundary of the square. -/
theorem mem_boundary (a : Square) : a ∈ model.boundary Square ↔
    ((a.2 : ℝ) = -1 ∨ (a.2 : ℝ) = 1) ∨ ((a.1 : ℝ) = -1 ∨ (a.1 : ℝ) = 1) := by
  rw [ModelWithCorners.boundary_prod]
  change (_ ∧ a.2 ∈ (𝓡∂ 1).boundary _) ∨ (a.1 ∈ (𝓡∂ 1).boundary _ ∧ _) ↔ _
  rw [mem_boundary_interval, mem_boundary_interval]
  simp

/-- The retraction fixes the interval. -/
theorem coe_clamp {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) : (clamp a : ℝ) = a := by
  rw [clamp, projIcc_of_mem _ ha]

/-- The mirror image `x ↦ -x` of the square. -/
def mirror : C(Square, Square) :=
  ⟨fun w => (clamp (-(w.1 : ℝ)), w.2),
    (continuous_clamp.comp (continuous_subtype_val.comp continuous_fst).neg).prodMk
      continuous_snd⟩

/-- The first coordinate of the mirror image. -/
theorem coe_mirror_fst (w : Square) : ((mirror w).1 : ℝ) = -(w.1 : ℝ) :=
  coe_clamp ⟨by linarith [w.1.2.2], by linarith [w.1.2.1]⟩

/-- The mirror image is an involution. -/
theorem mirror_mirror (w : Square) : mirror (mirror w) = w :=
  Prod.ext (Subtype.ext (by rw [coe_mirror_fst, coe_mirror_fst, neg_neg])) rfl

/-- A basis of the coordinates `(x, y, z)`. -/
def tripleEquiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v.1, v.2.1, v.2.2]
  invFun f := (f 0, f 1, f 2)
  map_add' v w := by ext i; fin_cases i <;> rfl
  map_smul' r v := by ext i; fin_cases i <;> rfl
  left_inv v := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

/-- The determinant of a linear map of `ℝ³` which sends the vertical vector to a vertical one and
keeps the height is its planar determinant. -/
theorem det_of_vertical (M : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    (h1 : (M (0, 0, 1)).1 = 0) (h2 : (M (0, 0, 1)).2.1 = 0) (h3 : (M (0, 0, 1)).2.2 = 1) :
    LinearMap.det M =
      (M (1, 0, 0)).1 * (M (0, 1, 0)).2.1 - (M (1, 0, 0)).2.1 * (M (0, 1, 0)).1 := by
  rw [← LinearMap.det_conj M tripleEquiv, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  have hs : ∀ f : Fin 3 → ℝ, tripleEquiv.symm f = (f 0, f 1, f 2) := fun _ => rfl
  have ha : ∀ v, tripleEquiv v = ![v.1, v.2.1, v.2.2] := fun _ => rfl
  simp [LinearMap.toMatrix'_apply, hs, ha, mul_comm, h1, h2, h3]

end SquareEdgeChart
