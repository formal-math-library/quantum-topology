import Canon.Lemmas.Port.Manifold.Torsion.SingularChains

/-!
# Lifts of cells and their chains

Translates and uniqueness of lifts of cells, additivity of the chain of a lifted cell in the
element of the group ring, and the comparison of the chain notions with the integral ones.
-/

noncomputable section

namespace Port

open Topology

/-- The radial parametrisation takes the boundary of the simplex to the boundary of the cube. -/
theorem norm_simplexToCube_of_eq_zero {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) {i : Fin (n + 1)}
    (h : t.1 i = 0) : ‖(simplexToCube n t : Fin n → ℝ)‖ = 1 := by
  have hg : simplexGauge n t = 1 := by
    refine le_antisymm (simplexGauge_le_one n t) ?_
    have := Finset.le_sup' (fun i : Fin (n + 1) => 1 - ((n : ℝ) + 1) * t.1 i) (Finset.mem_univ i)
    simp only [h, mul_zero, sub_zero] at this
    exact this
  have hne : simplexOffset n t ≠ 0 := fun h0 => by
    rw [simplexGauge_eq_zero h0] at hg
    exact zero_ne_one hg
  change ‖(simplexGauge n t / ‖simplexOffset n t‖) • simplexOffset n t‖ = 1
  rw [norm_smul, hg, norm_div, norm_one, norm_norm,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]

end Port

end
