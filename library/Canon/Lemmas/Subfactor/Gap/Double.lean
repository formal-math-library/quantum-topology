import Canon.Lemmas.Subfactor.Gap.Level

/-!
# No double edge next to a second edge

In a weighted graded graph with eigenvalue `d`, `d ^ 2 < 5`, a vertex `z` with a neighbour `x`
is joined to any other vertex `y` by at most one edge. A path `x - z = y` whose second edge is
double has norm `√5`: the local inequalities at `x`, `z` and `y` give `5 * wt z ≤ d ^ 2 * wt z`.

## Main results

* `Subfactor.Gap.WGraph.IsGraded.adj_le_one`: no double edge at a vertex with a second neighbour.
-/

open Finset

namespace Subfactor.Gap

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- The arithmetic of a path with a double edge: weights `a`, `b`, `w` of `x`, `z`, `y`, where
`z` is joined to `x` by `p ≥ 1` edges and to `y` by `q ≥ 2` edges. -/
private theorem false_of_double_edge {a b w p q : ℝ} (hd0 : 0 < d) (hd' : d ^ 2 < 5) (hb : 0 < b)
    (hw : 0 < w) (ha : 0 < a) (hp : 1 ≤ p) (hq : 2 ≤ q) (hx : p * b ≤ d * a)
    (hy : q * b ≤ d * w) (hz : p * a + q * w ≤ d * b) : False := by
  have h1 : b ≤ d * a := le_trans (le_mul_of_one_le_left hb.le hp) hx
  have h2 : 2 * b ≤ d * w := le_trans (mul_le_mul_of_nonneg_right hq hb.le) hy
  have h3 : a + 2 * w ≤ d * b := by nlinarith
  have h4 : d * (a + 2 * w) ≤ d * (d * b) := mul_le_mul_of_nonneg_left h3 hd0.le
  nlinarith

/-- No double edge at a vertex `z` with a second neighbour `x`. -/
theorem WGraph.IsGraded.adj_le_one (h : G.IsGraded d) (hd0 : 0 < d) (hd' : d ^ 2 < 5)
    {x z y : V} (hxz : G.adj x z ≠ 0) (hxy : x ≠ y) : G.adj z y ≤ 1 := by
  classical
  by_contra hzy
  have hp : (1 : ℝ) ≤ G.adj x z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hxz
  have hq : (2 : ℝ) ≤ G.adj z y := by exact_mod_cast (by omega : 2 ≤ G.adj z y)
  have ex := h.sum_adj_mul_wt_le x {z}
  have ey := h.sum_adj_mul_wt_le y {z}
  have ez := h.sum_adj_mul_wt_le z {x, y}
  rw [sum_singleton] at ex ey
  rw [sum_pair hxy, h.adj_comm z x] at ez
  rw [h.adj_comm y z] at ey
  exact false_of_double_edge hd0 hd' (h.wt_pos z) (h.wt_pos y) (h.wt_pos x) hp hq ex ey ez

end Subfactor.Gap
