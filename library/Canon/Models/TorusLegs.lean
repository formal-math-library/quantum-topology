/-
The legs of the crossings of the torus diagrams of `Canon.Models.CableModels`, and the pictures
`resol c hc L` as local resolutions.
-/
import Canon.Models.CableModels
import Canon.Lemmas.Khovanov.PlaneCrossing

/-!
# Legs of the crossings of the torus diagrams

For the torus diagrams `Khovanov.PlaneDiagram.CableModelsLift.torus`:

* `torus_isCrossing_params`, `torus_legExit_over_eq`, `torus_legExit_eq`: the parameters of a
  crossing, and the rim points of the disc `trap x` at which its legs leave;
* `torus_range_subset_arc`: a path from the end of an over leg inside the two arcs of the model
  runs inside one of them;
* `torus_isSmoothingAt_resol`: the picture `resol c hc L` is a smoothing at every crossing.
-/

namespace Khovanov

namespace PlaneDiagram

open Set Real

namespace CableModelsLift

/-- In the torus diagram, the over branch of a crossing `x` passes it at the parameter
`overP c x` and the under branch half a period later, up to whole periods. -/
theorem torus_isCrossing_params {c : ℝ} (hc : c ≠ 0) {x : ℝ × ℝ} {i j : Fin (torus c hc).n}
    {p q : ℝ} (h : (torus c hc).IsCrossing x i p j q) :
    ∃ k l : ℤ, overP c x = p + k ∧ overP c x + 1 / 2 = q + l := by
  obtain ⟨h0, hcs, hpx⟩ := overP_spec hc (isCrossing_mem_crossings _ h)
  have hX := torus_isCrossing hc h0 hcs
  rw [hpx] at hX
  obtain ⟨hA, hB⟩ := isCrossing_unique h hX
  obtain ⟨-, k, hk⟩ := (torus c hc).eq i (0 : Fin 1) p _ hA
  obtain ⟨-, l, hl⟩ := (torus c hc).eq j (0 : Fin 1) q _ hB
  exact ⟨k, l, hk, hl⟩

/-- In the torus diagram with the disc `trap x` at a crossing `x`, the over leg in one direction
leaves the disc at the rim point of the model on the over branch with that direction. -/
theorem torus_legExit_over_eq {c : ℝ} (hc : c ≠ 0) {x : ℝ × ℝ} {i j : Fin (torus c hc).n}
    {p q : ℝ} (hX : (torus c hc).IsCrossing x i p j q) (eb : Bool) {y : ℝ × ℝ}
    (hy : (torus c hc).LegExit (trap x) i p (if eb then 1 else -1) y) :
    y = rimPt c (overP c x) (false, eb) := by
  obtain ⟨h0, hcs, hpx⟩ := overP_spec hc (isCrossing_mem_crossings _ hX)
  obtain ⟨k, l, hk, hl⟩ := torus_isCrossing_params hc hX
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have h1 := torus_legExit hc h0 false eb
  rw [hpx] at h1
  rw [show overP c x + hOf false = p + k by rw [← hk]; simp only [hOf, Bool.false_eq_true,
    ↓reduceIte, add_zero]] at h1
  exact hy.unique (h1.of_add_int k)

/-- In the torus diagram with the disc `trap x` at a crossing `x`, the over leg and the under leg
in one direction leave the disc at the two rim points of the model with that direction. -/
theorem torus_legExit_eq {c : ℝ} (hc : c ≠ 0) {x : ℝ × ℝ} {i j : Fin (torus c hc).n} {p q : ℝ}
    (hX : (torus c hc).IsCrossing x i p j q) (eb : Bool) {y z : ℝ × ℝ}
    (hy : (torus c hc).LegExit (trap x) i p (if eb then 1 else -1) y)
    (hz : (torus c hc).LegExit (trap x) j q (if eb then 1 else -1) z) :
    y = rimPt c (overP c x) (false, eb) ∧ z = rimPt c (overP c x) (true, eb) := by
  refine ⟨torus_legExit_over_eq hc hX eb hy, ?_⟩
  obtain ⟨h0, hcs, hpx⟩ := overP_spec hc (isCrossing_mem_crossings _ hX)
  obtain ⟨k, l, hk, hl⟩ := torus_isCrossing_params hc hX
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have h2 := torus_legExit hc h0 true eb
  rw [hpx] at h2
  rw [show overP c x + hOf true = q + l by rw [← hl]; simp only [hOf, ↓reduceIte]] at h2
  exact hz.unique (h2.of_add_int l)

/-- In the torus diagram, a path that starts where the over leg of a crossing `x` in one
direction leaves the disc `trap x` and that runs inside the two arcs of the model runs inside the
arc of the model with that direction. -/
theorem torus_range_subset_arc {c : ℝ} (hc : c ≠ 0) {x : ℝ × ℝ} {i j : Fin (torus c hc).n}
    {p q : ℝ} (hX : (torus c hc).IsCrossing x i p j q) (same eb : Bool) {y z : ℝ × ℝ}
    (γ : Path y z) (hy : (torus c hc).LegExit (trap x) i p (if eb then 1 else -1) y)
    (hsub : range γ ⊆ range (arcPath c (overP c x) same true) ∪
      range (arcPath c (overP c x) same false)) :
    range γ ⊆ range (arcPath c (overP c x) same eb) := by
  obtain ⟨h0, -, -⟩ := overP_spec hc (isCrossing_mem_crossings _ hX)
  have hy' : y ∈ range (arcPath c (overP c x) same eb) :=
    ⟨0, by rw [Path.source, torus_legExit_over_eq hc hX eb hy]⟩
  have hy0 : y ∈ range γ := ⟨0, γ.source⟩
  have hd := arc_disjoint (c := c) h0 same
  rcases range_subset_or_subset_of_disjoint γ _ _ hd hsub with h1 | h1
  · cases eb
    · exact absurd hy' (Set.disjoint_left.1 hd (h1 hy0))
    · exact h1
  · cases eb
    · exact h1
    · exact absurd (h1 hy0) (Set.disjoint_left.1 hd hy')

/-- In the torus diagram, the picture `resol c hc L` is, inside the disc `trap x` of a crossing
`x`, the resolution of `Khovanov.PlaneDiagram.IsSmoothingAt` with the bit `decide (x ∈ L)`. -/
theorem torus_isSmoothingAt_resol {c : ℝ} (hc : c ≠ 0) (L : Finset (ℝ × ℝ)) {x : ℝ × ℝ}
    (hx : x ∈ (torus c hc).crossings) :
    (torus c hc).IsSmoothingAt x (decide (x ∈ L)) (trap x) (resol c hc L) := by
  obtain ⟨h0, hcs, hpx⟩ := overP_spec hc hx
  have h := torus_isSmoothingAt hc h0 hcs (decide (x ∈ L)) (C := resol c hc L)
    (by rw [hpx]; exact resol_inter_trap hc L hx)
  rwa [hpx] at h

end CableModelsLift

end PlaneDiagram

end Khovanov
