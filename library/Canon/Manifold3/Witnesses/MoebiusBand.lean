/-
The Möbius band as a proper surface in the open solid torus.
-/
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Boundary
import Canon.TopManifold.Submanifold
import Canon.Lemmas.Manifold3.MoebiusChart
import Canon.Lemmas.TopManifold.SubmanifoldBoundary

/-!
# The Möbius band is a proper surface that is not two-sided

The Möbius band `Manifold3.moebiusBand` in the open solid torus `ℂ × Circle` is a proper
`2`-dimensional submanifold. Together with `Manifold3.moebiusBand_not_bicollared` this is a
properly embedded surface in a `3`-manifold that has no bicollar: it is not two-sided
(`not_isTwoSided_moebiusBand`). The open solid torus itself has empty boundary
(`boundary_complex_circle`), and so does the band, as a surface of its own
(`boundary_moebiusBand`).
-/

open Set

namespace Manifold3

/-- The model plane of dimension `2` in `ℝ³` is the locus where the last coordinate vanishes. -/
theorem coordPlane_three_two :
    TopManifold.coordPlane 3 2 = {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0} := by
  ext y
  constructor
  · intro h
    exact h 2 (le_refl _)
  · intro h i hi
    fin_cases i
    · simp at hi
    · simp at hi
    · exact h

/-- The Möbius band has a flat chart at every point of the open solid torus. -/
theorem hasFlatChartAt_moebiusBand (x : ℂ × Circle) :
    TopManifold.HasFlatChartAt 3 2 moebiusBand x := by
  obtain ⟨Φ, hx, hΦ⟩ := exists_flat_chart_moebiusBand x
  exact ⟨Φ, hx, by rw [coordPlane_three_two]; exact hΦ⟩

/-- The Möbius band is a proper `2`-dimensional submanifold of the open solid torus. -/
theorem isProperSubmanifold_moebiusBand : TopManifold.IsProperSubmanifold 3 2 moebiusBand :=
  ⟨by norm_num, isClosed_moebiusBand, fun x _ => Or.inl (hasFlatChartAt_moebiusBand x)⟩

/-- The Möbius band has no bicollar neighbourhood in the open solid torus, whatever subset the
boundary condition is taken relative to. -/
theorem not_isTwoSidedRel_moebiusBand (B : Set (ℂ × Circle)) : ¬ IsTwoSidedRel B moebiusBand :=
  moebiusBand_not_twoSided B

/-- The Möbius band is not two-sided in the open solid torus: it is a one-sided surface. -/
theorem not_isTwoSided_moebiusBand : ¬ IsTwoSided (moebiusBand : Set (ℂ × Circle)) :=
  not_isTwoSidedRel_moebiusBand _

/-- The open solid torus `ℂ × Circle` is a `3`-manifold without boundary: its set of boundary
points is empty. -/
theorem boundary_complex_circle : TopManifold.boundary 3 (ℂ × Circle) = ∅ :=
  eq_empty_of_forall_notMem fun x => not_exists_halfSpace_chart_complex_circle x

/-- The Möbius band in the open solid torus is a surface without boundary: the band is open,
its boundary circle lies at infinity. -/
theorem boundary_moebiusBand : TopManifold.boundary 2 moebiusBand = ∅ := by
  rw [isProperSubmanifold_moebiusBand.boundary_subtype, boundary_complex_circle, preimage_empty]

end Manifold3
