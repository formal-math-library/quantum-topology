/-
The standard pointed Heegaard diagram of genus one on the unit sphere of four-space.
-/
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.PointedCliffordSphere

/-!
# The standard pointed diagram of genus one on the unit sphere of `ℝ⁴`

On the Clifford torus of the unit sphere of `EuclideanSpace ℝ (Fin 4)` the lower circle
`u ↦ (u / √2, -1 / √2)` and the upper circle `u ↦ (-1 / √2, u / √2)` with the basepoint
`(1 / √2, -i / √2)` form a pointed Heegaard diagram of genus one with one basepoint.

## Main results

* `Manifold3.exists_clifford_basepoint`: the basepoint exists.
* `Manifold3.isPointedHeegaardDiagram_clifford_sphere`: the pointed diagram.
-/

open Set Topology Metric Real

namespace Manifold3

/-- The point `(1 / √2, -i / √2)` of the unit sphere of `ℝ⁴` exists with the coordinates used
for the basepoint of the standard diagram. -/
theorem exists_clifford_basepoint : ∃ w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (w : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2] := by
  have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hn : ‖(!₂[1 / √2, 0, 0, -1 / √2] : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    change (1 / √2) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (-1 / √2) ^ 2 = 1
    rw [div_pow, div_pow, hs2]
    norm_num
  exact ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩

/-- **The standard pointed Heegaard diagram of genus one of the three-sphere.**  On the Clifford
torus of the unit sphere of `ℝ⁴`, the lower circle `u ↦ (u / √2, -1 / √2)`, the upper circle
`u ↦ (-1 / √2, u / √2)` and the basepoint `(1 / √2, -i / √2)` form a pointed Heegaard diagram of
genus one with one basepoint. -/
theorem isPointedHeegaardDiagram_clifford_sphere
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2])
    {w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hw : (w : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2]) :
    IsPointedHeegaardDiagram 1 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β ![w] := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hinv : (0 : ℝ) < 1 / √2 := by positivity
  have hneg : -1 / √2 < (0 : ℝ) := by
    rw [neg_div]
    linarith
  have hw0 : (w : EuclideanSpace ℝ (Fin 4)) 0 = 1 / √2 := by rw [hw]; rfl
  have hw1 : (w : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by rw [hw]; rfl
  have hw2 : (w : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by rw [hw]; rfl
  have hw3 : (w : EuclideanSpace ℝ (Fin 4)) 3 = -1 / √2 := by rw [hw]; rfl
  have hα3 : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) 3 = 0 := fun i u => by rw [hα]; rfl
  have hβ0 : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) 0 = -1 / √2 := fun j u => by
    rw [hβ]; rfl
  refine isPointedHeegaardDiagram_one_iff.2
    ⟨(isHeegaardCode_clifford_exp_pi hα hβ (X := Fin 1)).1,
      exists_isCrossingChart_clifford_sphere hα hβ, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · change (w : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (w : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
      (w : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (w : EuclideanSpace ℝ (Fin 4)) 3 ^ 2
    rw [hw0, hw1, hw2, hw3]
    apply le_of_eq
    ring
  · change (w : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (w : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
      (w : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (w : EuclideanSpace ℝ (Fin 4)) 1 ^ 2
    rw [hw0, hw1, hw2, hw3]
    apply le_of_eq
    ring
  · rintro (h | h)
    · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
      have h3 := hα3 i u
      have hu' : α i u = w := hu
      rw [hu', hw3] at h3
      linarith
    · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
      have h0 := hβ0 j u
      have hu' : β j u = w := hu
      rw [hu', hw0] at h0
      linarith

end Manifold3
