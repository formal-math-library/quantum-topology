import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Chosen

namespace Manifold.InducedOrientation

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Manifold.BoundaryChart

/-- Two non-zero top forms on `ℝ^k` that are positive on the same frames lie on the same ray. -/
theorem sameRay_of_pos_iff {k : ℕ}
    {f g : EuclideanSpace ℝ (Fin k) [⋀^Fin k]→ₗ[ℝ] ℝ} (hf : f ≠ 0)
    (h : ∀ w, 0 < f w ↔ 0 < g w) : SameRay ℝ f g := by
  let b := PiLp.basisFun 2 ℝ (Fin k)
  have ef := f.eq_smul_basis_det b
  have eg := g.eq_smul_basis_det b
  have hfb : f b ≠ 0 := fun h0 => hf (by rw [ef, h0, zero_smul])
  have hf' : ∀ w, f w = f b * b.det w := fun w => by
    conv_lhs => rw [ef]
    rfl
  have hg' : ∀ w, g w = g b * b.det w := fun w => by
    conv_lhs => rw [eg]
    rfl
  have hb := h b
  by_cases hg0 : g b = 0
  · have hg : g = 0 := by rw [eg, hg0, zero_smul]
    rw [hg]
    exact SameRay.zero_right f
  rcases lt_or_gt_of_ne hfb with hneg | hpos
  · have hgb : g b < 0 :=
      lt_of_le_of_ne (not_lt.1 fun hg => absurd (hb.2 hg) (not_lt.2 hneg.le)) hg0
    refine Or.inr (Or.inr ⟨-g b, -f b, neg_pos.2 hgb, neg_pos.2 hneg, ?_⟩)
    ext w
    simp only [AlternatingMap.smul_apply, smul_eq_mul, hf' w, hg' w]
    ring
  · have hgb : 0 < g b := hb.1 hpos
    refine Or.inr (Or.inr ⟨g b, f b, hgb, hpos, ?_⟩)
    ext w
    simp only [AlternatingMap.smul_apply, smul_eq_mul, hf' w, hg' w]
    ring

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- Two orientations of `∂M` that are both induced by `o` are equal. -/
theorem inducedBy_unique
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hM : letI := cs; IsManifold (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M))
    (o : FormOrientation (𝓡∂ n) M n)
    {o₁ o₂ : letI := cs; haveI := hM; FormOrientation (𝓡 (n - 1)) ((𝓡∂ n).boundary M) (n - 1)}
    (h₁ : InducedBy cs hM o o₁) (h₂ : InducedBy cs hM o o₂) : o₁ = o₂ := by
  let := cs
  have := hM
  induction o₁ using Quotient.inductionOn with
  | h α₁ =>
  induction o₂ using Quotient.inductionOn with
  | h α₂ =>
  refine Quotient.sound fun y => ?_
  obtain ⟨β, hβ, hβo⟩ : ∃ (β : boundaryHyperplane (n - 1) [⋀^Fin (n - 1)]→ₗ[ℝ] ℝ) (hβ : β ≠ 0),
      rayOfNeZero ℝ β hβ = o.boundary y := by
    induction o.boundary y using Module.Ray.ind with
    | h β hβ => exact ⟨β, hβ, rfl⟩
  exact sameRay_of_pos_iff (α₁.ne_zero y) fun w =>
    (h₁ α₁ y β hβ rfl hβo w).trans (h₂ α₂ y β hβ rfl hβo w).symm

/-- `boundaryOrientation o` is the only orientation of `∂M`, with the restricted charts, that is
induced by `o`. -/
theorem eq_boundaryOrientation_of_inducedBy [T2Space M] [SigmaCompactSpace M]
    (o : FormOrientation (𝓡∂ n) M n)
    {o' : letI := Manifold.BoundaryChart.boundaryChartedSpace n M; haveI := isManifold_boundary n M
      FormOrientation (𝓡 (n - 1)) ((𝓡∂ n).boundary M) (n - 1)}
    (h : InducedBy (Manifold.BoundaryChart.boundaryChartedSpace n M) (isManifold_boundary n M) o
      o') :
    o' = boundaryOrientation o :=
  inducedBy_unique _ _ o h (inducedBy_boundaryOrientation o)

end Manifold.InducedOrientation

namespace Manifold.InducedOrientation

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Manifold.BoundaryChart

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- The whole build with the Hausdorff and σ-compact hypotheses on the induced orientation: the
boundary charts, the chart-change fact, the boundary manifold, the inclusion, and the induced
orientation of `∂M` for a Hausdorff σ-compact `M` (these two are asked for the partition of
unity that builds an outward field). -/
structure BuildStatementT2 : Prop where
  boundaryInChart : BoundaryInChartStatement (n := n) M
  chartChange : ChartChangeStatement (n := n) M
  boundaryManifold : BoundaryManifoldStatement (n := n) M
  inclusion : InclusionStatement (n := n) M
  boundaryOrientation : Manifold.BoundaryChartChange.BoundaryOrientationStatementT2 n M

/-- The whole build holds, with the Hausdorff and σ-compact hypotheses on its last field. -/
theorem buildT2 : BuildStatementT2 n M :=
  ⟨Manifold.BoundaryChartChange.boundaryInChart M, Manifold.BoundaryChartChange.chartChange M,
    Manifold.BoundaryChart.boundaryManifold n M,
    Manifold.BoundaryChart.inclusion M, Manifold.BoundaryForm.boundaryOrientationT2 n M⟩

/-- For a Hausdorff σ-compact `M`, the header's `BuildStatement` holds as it stands. -/
theorem build [T2Space M] [SigmaCompactSpace M] : BuildStatement n M :=
  ⟨Manifold.BoundaryChartChange.boundaryInChart M, Manifold.BoundaryChartChange.chartChange M,
    Manifold.BoundaryChart.boundaryManifold n M,
    Manifold.BoundaryChart.inclusion M, Manifold.BoundaryForm.boundaryOrientationT2 n M⟩

/-- The old `BuildStatement` gives the new one: the new one only adds hypotheses. -/
theorem buildStatementT2_of (h : BuildStatement n M) : BuildStatementT2 n M :=
  ⟨h.1, h.2, h.3, h.4, Manifold.BoundaryChartChange.boundaryOrientationStatementT2_of n M h.5⟩

/-- The new declaration gives the fifth field directly, with the restricted charts. -/
example [T2Space M] [SigmaCompactSpace M] (o : FormOrientation (𝓡∂ n) M n) :
    ∃ o', InducedBy (Manifold.BoundaryChart.boundaryChartedSpace n M) (isManifold_boundary n M) o
      o' :=
  ⟨boundaryOrientation o, inducedBy_boundaryOrientation o⟩

end Manifold.InducedOrientation
