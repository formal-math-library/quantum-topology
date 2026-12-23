import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Step
import Canon.Lemmas.Subfactor.Gap.Level

/-!
# The eigenvector equation on enumerated levels

Obstructions to a translate of a weed read the eigenvector equations off the rows of edge numbers
between enumerated depths. The equation at a vertex then is a sum over two lists.

## Main results

* `SmallIndexSubfactors.sum_map_add_sum_map_eq`: the equation.
* `SmallIndexSubfactors.sum_map_add_up_eq`: the equation with the weight above left open.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration

namespace SmallIndexSubfactors

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- The eigenvector equation at a vertex of depth `k + 1`, over enumerations of the depths `k`
and `k + 2`. -/
theorem sum_map_add_sum_map_eq (hG : G.IsGraded d) {k : ℕ} {below above : List V}
    (hb : IsLevelList G k below) (ha : IsLevelList G (k + 2) above) {w : V}
    (hw : G.depth w = k + 1) :
    (below.map fun p => (G.adj p w : ℝ) * G.wt p).sum +
      (above.map fun y => (G.adj w y : ℝ) * G.wt y).sum = d * G.wt w := by
  classical
  have hlev : ∀ {m : ℕ} {l : List V}, IsLevelList G m l → G.level m = l.toFinset := fun hl => by
    ext v
    rw [hG.mem_level, List.mem_toFinset, hl.2]
  have h := hG.up_add_sum_level hw
  rw [WGraph.up, hw, hlev hb, hlev ha, List.sum_toFinset _ hb.1, List.sum_toFinset _ ha.1] at h
  rw [← h, add_comm]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun p _ => by rw [hG.adj_comm w p])

/-- The eigenvector equation at a vertex of depth `k + 1`, over an enumeration of the depth `k`:
the rest is the weight one level above the vertex. -/
theorem sum_map_add_up_eq (hG : G.IsGraded d) {k : ℕ} {below : List V}
    (hb : IsLevelList G k below) {w : V} (hw : G.depth w = k + 1) :
    (below.map fun p => (G.adj p w : ℝ) * G.wt p).sum + G.up w = d * G.wt w := by
  classical
  have hlev : G.level k = below.toFinset := by
    ext v
    rw [hG.mem_level, List.mem_toFinset, hb.2]
  have h := hG.up_add_sum_level hw
  rw [hlev, List.sum_toFinset _ hb.1] at h
  rw [← h, add_comm]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun p _ => by rw [hG.adj_comm w p])

/-- A neighbour one level above is at most as heavy as the weight above, and a multiple `d` of it
is at least as heavy as the vertex. -/
theorem wt_le_up_and_wt_le_mul (hG : G.IsGraded d) {x y : V} (hy : G.depth y = G.depth x + 1)
    (hxy : G.adj x y ≠ 0) : G.wt y ≤ G.up x ∧ G.wt x ≤ d * G.wt y := by
  refine ⟨?_, ?_⟩
  · have := hG.sum_le_up x {y} fun t ht => by
      rw [Finset.mem_singleton] at ht
      exact ht ▸ ⟨hy, hxy⟩
    simpa using this
  · have := hG.sum_adj_mul_wt_le y {x}
    rw [Finset.sum_singleton, hG.adj_comm y x] at this
    exact le_trans (le_mul_of_one_le_left (hG.wt_pos x).le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hxy)) this

end SmallIndexSubfactors
