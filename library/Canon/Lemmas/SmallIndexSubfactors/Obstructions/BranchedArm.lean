import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.SmallWeights
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.TriplePointInequality
import Mathlib.Tactic.LinearCombination

/-!
# A quadruple point at depth three with one forked branch

Let a graph of squared modulus `A` in `(4, 5)` be a chain to depth `2` followed by three vertices
of which two are univalent and the third, `P`, has two simple edges up, to vertices `x`, `y`
without other edges down. Then `wt x + wt y = A ^ 2 - 5 A + 3 < 3` and each is at least
`wt P / d`, so with Jones values below `2` both are `√2`; the weight above either would then lie
strictly between `0` and `1`.

## Main results

* `SmallIndexSubfactors.false_of_branched_arm_values`: the arithmetic.
* `SmallIndexSubfactors.false_of_branched_arm`: no such graph has Jones values as small weights.
-/

open GapArithmetic Subfactor.Gap SmallIndexSubfactors.Enumeration

namespace SmallIndexSubfactors

/-- The arithmetic: `p` the forked branch, `x`, `y` the weights above it, `ux`, `uy` the weights
above these. -/
theorem false_of_branched_arm_values {d p x y ux uy : ℝ} (hd : 0 < d) (h4 : 4 < d ^ 2)
    (h5 : d ^ 2 < 5) (hp : d * p = d ^ 2 * (d ^ 2 - 1) - d ^ 2 - 2 * (d ^ 2 - 1))
    (hP : d ^ 2 - 1 + x + y = d * p) (hx : p + ux = d * x) (hy : p + uy = d * y)
    (hux : ux = 0 ∨ 1 ≤ ux) (huy : uy = 0 ∨ 1 ≤ uy)
    (jx : x = 1 ∨ x = √2 ∨ 8 / 5 ≤ x) (jy : y = 1 ∨ y = √2 ∨ 8 / 5 ≤ y) : False := by
  have hd2 : 2 < d := by nlinarith
  have hsum : x + y = d ^ 4 - 5 * d ^ 2 + 3 := by linear_combination hP + hp
  have hsum3 : x + y < 3 := by rw [hsum]; nlinarith
  have hux0 : 0 ≤ ux := by rcases hux with h | h <;> linarith
  have huy0 : 0 ≤ uy := by rcases huy with h | h <;> linarith
  have hx' : d ^ 4 - 4 * d ^ 2 + 2 ≤ d ^ 2 * x := by nlinarith [mul_nonneg hd.le hux0]
  have hy' : d ^ 4 - 4 * d ^ 2 + 2 ≤ d ^ 2 * y := by nlinarith [mul_nonneg hd.le huy0]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : 1.414 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hhi : √2 < 1.415 := by nlinarith [Real.sqrt_nonneg 2]
  have hone : ∀ {a b : ℝ}, a + b = d ^ 4 - 5 * d ^ 2 + 3 →
      d ^ 4 - 4 * d ^ 2 + 2 ≤ d ^ 2 * a → d ^ 4 - 4 * d ^ 2 + 2 ≤ d ^ 2 * b → a ≠ 1 := by
    intro a b hab ha hb h1
    subst h1
    nlinarith [mul_pos (sub_pos.2 h4) hd]
  have hxv : x = √2 := by
    rcases jx with h | h | h
    · exact absurd h (hone hsum hx' hy')
    · exact h
    · rcases jy with h' | h' | h'
      · exact absurd h' (hone (by linarith) hy' hx')
      all_goals linarith
  have hyv : y = √2 := by
    rcases jy with h | h | h
    · exact absurd h (hone (by linarith) hy' hx')
    · exact h
    · linarith
  subst hxv hyv
  rcases hux with h | h
  · subst h
    nlinarith [mul_pos hd hd]
  · nlinarith [mul_pos hd hd]

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- **No graph with a forked branch at a quadruple point of depth three.** -/
theorem false_of_branched_arm (hG : G.IsGraded d) (hd : 0 < d) (h4 : 4 < d ^ 2) (h5 : d ^ 2 < 5)
    (hj : ∀ v, G.wt v = 1 ∨ G.wt v = √2 ∨ 8 / 5 ≤ G.wt v) {c : ℕ → V}
    (hc : G.IsChainOf 3 c) {P B C x y : V} (hl : IsLevelList G 3 [P, B, C])
    (hl' : IsLevelList G 4 [x, y]) (hP : G.adj (c 2) P = 1) (hB : G.adj (c 2) B = 1)
    (hC : G.adj (c 2) C = 1) (hx : levelRow G [P, B, C] x = [1, 0, 0])
    (hy : levelRow G [P, B, C] y = [1, 0, 0]) : False := by
  classical
  have hw : ∀ w, w ∈ [P, B, C] → G.depth w = 2 + 1 := fun w h => (hl.2 w).1 h
  have h2 : IsLevelList G 2 [c 2] :=
    ⟨List.nodup_singleton _, fun v => by
      rw [List.mem_singleton]
      exact ⟨fun h => h ▸ (hc.1 2 (by norm_num)).1, (hc.1 2 (by norm_num)).2 v⟩⟩
  simp only [levelRow, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx hy
  have eP := sum_map_add_sum_map_eq hG h2 hl' (hw P (by simp))
  have eB := sum_map_add_sum_map_eq hG h2 hl' (hw B (by simp))
  have eC := sum_map_add_sum_map_eq hG h2 hl' (hw C (by simp))
  have ex := sum_map_add_up_eq hG hl (w := x) ((hl'.2 x).1 (by simp))
  have ey := sum_map_add_up_eq hG hl (w := y) ((hl'.2 y).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hP, hB, hC, hx, hy,
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at eP eB eC ex ey
  have e2 := hG.up_chain_top (n := 1) hc
  have hlev : G.level (G.depth (c 2) + 1) = [P, B, C].toFinset := by
    ext v
    rw [hG.mem_level, (hc.1 2 (by norm_num)).1, List.mem_toFinset, hl.2]
  rw [WGraph.up, hlev, List.sum_toFinset _ hl.1] at e2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hP, hB, hC, Nat.cast_one,
    one_mul, add_zero] at e2
  have w1 : G.wt (c 1) = d := by rw [hG.wt_chain_eq_cheb hc 1 (by norm_num), cheb_one]
  have w2 : G.wt (c 2) = d ^ 2 - 1 := by
    rw [hG.wt_chain_eq_cheb hc 2 (by norm_num), cheb_add_two, cheb_one, cheb_zero, sq]
  have hup : ∀ v, G.up v = 0 ∨ 1 ≤ G.up v := by
    intro v
    by_cases h : ∀ w, G.depth w = G.depth v + 1 → G.adj v w = 0
    · exact Or.inl ((hG.up_eq_zero_iff v).2 h)
    · push Not at h
      obtain ⟨w, hwd, hwa⟩ := h
      have := hG.sum_le_up v {w} fun t ht => by
        rw [Finset.mem_singleton] at ht
        exact ht ▸ ⟨hwd, hwa⟩
      rw [Finset.sum_singleton] at this
      exact Or.inr ((hG.one_le_wt w).trans this)
  rw [w1, w2] at e2
  rw [w2] at eP eB eC
  refine false_of_branched_arm_values hd h4 h5 (p := G.wt P) ?_ (by linarith) ex ey (hup x) (hup y)
    (hj x) (hj y)
  linear_combination d * e2 + eB + eC

end SmallIndexSubfactors
