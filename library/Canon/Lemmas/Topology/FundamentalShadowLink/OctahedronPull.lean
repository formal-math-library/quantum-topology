/-
An octahedron with truncated vertices and an octahedron without vertices.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Strands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Truncated octahedra and octahedra without vertices

In barycentric coordinates of a tetrahedron the octahedron on the middles of the edges is given by
`q i ≤ 1/2`.  Its vertices have two coordinates `1/2`, so it is truncated by the conditions
`q i + q j ≤ 5/6`, and it loses its vertices by `q i + q j < 1`.  A pull towards the nearest
vertex carries the truncated octahedron without its truncation squares onto the octahedron
without its vertices, by a map that commutes with the permutations of the coordinates.

## Main results

* `FundamentalShadowLink.pullHomeomorph` with `pullHomeomorph_apply_eq_zero_iff`,
  `pullHomeomorph_apply_eq_half_iff` and `pullHomeomorph_perm`.
-/

noncomputable section

open Set

namespace FundamentalShadowLink

/-- The octahedron, truncated at height `c` at each vertex, without the truncations. -/
def octBelow (c : ℝ) : Set (Fin 4 → ℝ) :=
  {q | ((∀ i, 0 ≤ q i ∧ q i ≤ 1 / 2) ∧ ∑ i, q i = 1) ∧ ∀ i j, i ≠ j → q i + q j < c}

/-- The sum of the two coordinates of a strand. -/
def pairSum (x : Fin 4 → ℝ) (n : Fin 6) : ℝ :=
  x (strandEnds n).1 + x (strandEnds n).2

/-- A pull towards the middles of the edges. -/
def pull (k : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun m => x m + ∑ n, k (pairSum x n) * ((edgeMiddle n).1 m - x m)

variable {x : Fin 4 → ℝ} {c : ℝ} {k : ℝ → ℝ}

/-- The middle of an edge in coordinates. -/
theorem edgeMiddle_apply (n : Fin 6) (m : Fin 4) :
    (edgeMiddle n).1 m = if m = (strandEnds n).1 ∨ m = (strandEnds n).2 then 1 / 2 else 0 :=
  rfl

/-- At most one pair of coordinates has a sum over three quarters. -/
theorem eq_of_three_quarters_lt (hx : x ∈ octBelow c) {n l : Fin 6} (hn : 3 / 4 < pairSum x n)
    (hl : 3 / 4 < pairSum x l) : n = l := by
  obtain ⟨⟨hb, hs⟩, -⟩ := hx
  rw [Fin.sum_univ_four] at hs
  fin_cases n <;> fin_cases l <;> simp [pairSum, strandEnds] at hn hl <;>
    first
      | rfl
      | linarith [(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2, (hb 2).1, (hb 2).2, (hb 3).1, (hb 3).2]

/-- A pull does nothing away from the vertices. -/
theorem pull_of_forall_le (hk : ∀ s, s ≤ 3 / 4 → k s = 0)
    (h : ∀ n, pairSum x n ≤ 3 / 4) : pull k x = x := by
  funext m
  simp [pull, hk _ (h _)]

/-- Near a vertex a pull moves along the segment to it. -/
theorem pull_of_lt (hk : ∀ s, s ≤ 3 / 4 → k s = 0) (hx : x ∈ octBelow c) {n : Fin 6}
    (hn : 3 / 4 < pairSum x n) (m : Fin 4) :
    pull k x m = x m + k (pairSum x n) * ((edgeMiddle n).1 m - x m) := by
  unfold pull
  rw [Finset.sum_eq_single n (fun l _ hl => ?_) (by simp)]
  rw [hk _ (le_of_not_gt fun h => hl (eq_of_three_quarters_lt hx h hn)), zero_mul]

/-- The pair sum of a pull along its segment. -/
theorem pairSum_pull (hk : ∀ s, s ≤ 3 / 4 → k s = 0) (hx : x ∈ octBelow c) {n : Fin 6}
    (hn : 3 / 4 < pairSum x n) :
    pairSum (pull k x) n = pairSum x n + k (pairSum x n) * (1 - pairSum x n) := by
  simp only [pairSum, pull_of_lt hk hx hn, edgeMiddle_apply, true_or, or_true, if_true]
  ring

/-- A pull keeps the sum of the coordinates. -/
theorem sum_pull (hx : ∑ i, x i = 1) : ∑ i, pull k x i = 1 := by
  have h : ∀ n : Fin 6, ∑ m, ((edgeMiddle n).1 m - x m) = 0 := fun n => by
    rw [Finset.sum_sub_distrib, (edgeMiddle n).2.2, hx, sub_self]
  simp only [pull, Finset.sum_add_distrib, hx]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, h]

/-- The pull which opens the truncations out to the vertices. -/
def outPull (s : ℝ) : ℝ :=
  max 0 ((2 * s - 3 / 2) / (1 - s))

/-- The pull which truncates the vertices. -/
def inPull (s : ℝ) : ℝ :=
  min 0 ((3 / 2 - 2 * s) / (3 * (1 - s)))

/-- The outward pull is still away from the vertices. -/
theorem outPull_of_le (s : ℝ) (h : s ≤ 3 / 4) : outPull s = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The inward pull is still away from the vertices. -/
theorem inPull_of_le (s : ℝ) (h : s ≤ 3 / 4) : inPull s = 0 :=
  min_eq_left (div_nonneg (by linarith) (by linarith))

/-- The outward pull near a vertex. -/
theorem outPull_of_lt {s : ℝ} (h : 3 / 4 < s) (h1 : s < 5 / 6) :
    outPull s = (2 * s - 3 / 2) / (1 - s) ∧ 0 ≤ outPull s ∧ outPull s < 1 := by
  have e : outPull s = (2 * s - 3 / 2) / (1 - s) :=
    max_eq_right (div_nonneg (by linarith) (by linarith))
  refine ⟨e, le_max_left _ _, ?_⟩
  rw [e, div_lt_one (by linarith)]
  linarith

/-- The outward pull is a weight of a segment. -/
theorem outPull_mem (hx : x ∈ octBelow (5 / 6)) (n : Fin 6) :
    0 ≤ outPull (pairSum x n) ∧ outPull (pairSum x n) < 1 := by
  rcases le_or_gt (pairSum x n) (3 / 4) with h | h
  · rw [outPull_of_le _ h]
    norm_num
  · refine (outPull_of_lt h (hx.2 _ _ ?_)).2
    fin_cases n <;> decide

/-- The pulled point lies in the octahedron without vertices. -/
theorem pull_outPull_mem (hx : x ∈ octBelow (5 / 6)) : pull outPull x ∈ octBelow 1 := by
  by_cases h : ∀ n, pairSum x n ≤ 3 / 4
  · rw [pull_of_forall_le outPull_of_le h]
    exact ⟨hx.1, fun i j hij => (hx.2 i j hij).trans (by norm_num)⟩
  push Not at h
  obtain ⟨n, hn⟩ := h
  obtain ⟨hk0, hk1⟩ := outPull_mem hx n
  set t := outPull (pairSum x n)
  have e : ∀ m, pull outPull x m = (1 - t) * x m + t * (edgeMiddle n).1 m := fun m => by
    rw [pull_of_lt outPull_of_le hx hn]
    ring
  have hm : ∀ m, 0 ≤ (edgeMiddle n).1 m ∧ (edgeMiddle n).1 m ≤ 1 / 2 := fun m => by
    rw [edgeMiddle_apply]
    split_ifs <;> norm_num
  refine ⟨⟨fun m => ?_, sum_pull hx.1.2⟩, fun i j hij => ?_⟩
  · rw [e]
    obtain ⟨h1, h2⟩ := hm m
    obtain ⟨h3, h4⟩ := hx.1.1 m
    constructor <;> nlinarith
  · rw [e, e]
    nlinarith [hx.2 i j hij, (hm i).2, (hm j).2]

/-- The inward pull near a vertex. -/
theorem inPull_of_lt {s : ℝ} (h : 3 / 4 < s) (h1 : s < 1) :
    inPull s = (3 / 2 - 2 * s) / (3 * (1 - s)) ∧
      s + inPull s * (1 - s) = (s + 3 / 2) / 3 := by
  have e : inPull s = (3 / 2 - 2 * s) / (3 * (1 - s)) :=
    min_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  refine ⟨e, ?_⟩
  have h2 : 1 - s ≠ 0 := by linarith
  rw [e]
  field_simp
  ring

/-- The inward pulled point lies in the truncated octahedron. -/
theorem pull_inPull_mem (hx : x ∈ octBelow 1) : pull inPull x ∈ octBelow (5 / 6) := by
  by_cases h : ∀ n, pairSum x n ≤ 3 / 4
  · rw [pull_of_forall_le inPull_of_le h]
    refine ⟨hx.1, fun i j hij => ?_⟩
    have := h (strandBetween i j)
    rcases strandBetween_spec hij with e | e <;> simp [pairSum, e] at this <;> linarith
  push Not at h
  obtain ⟨n, hn⟩ := h
  set t := inPull (pairSum x n) with ht
  have hs1 : pairSum x n < 1 := hx.2 _ _ (by fin_cases n <;> decide)
  obtain ⟨-, hs⟩ := inPull_of_lt hn hs1
  have ht0 : t ≤ 0 := min_le_left _ _
  have hsum : ∑ m, pull inPull x m = 1 := sum_pull hx.1.2
  rw [Fin.sum_univ_four] at hsum
  have hsn := pairSum_pull inPull_of_le hx hn
  rw [hs] at hsn
  have hd : ∀ m, (m = (strandEnds n).1 ∨ m = (strandEnds n).2 →
      pull inPull x m ≤ 1 / 2) ∧ (¬(m = (strandEnds n).1 ∨ m = (strandEnds n).2) →
      0 ≤ pull inPull x m) := fun m => by
    rw [pull_of_lt inPull_of_le hx hn, edgeMiddle_apply, ← ht]
    obtain ⟨h3, h4⟩ := hx.1.1 m
    constructor <;> intro hm
    · rw [if_pos hm]
      nlinarith
    · rw [if_neg hm]
      nlinarith
  have hb : ∀ m, 0 ≤ pull inPull x m ∧ pull inPull x m ≤ 1 / 2 := by
    have key : ∀ y : Fin 4 → ℝ, y 0 + y 1 + y 2 + y 3 = 1 → 3 / 4 ≤ pairSum y n →
        (∀ m, m = (strandEnds n).1 ∨ m = (strandEnds n).2 → y m ≤ 1 / 2) →
        (∀ m, ¬(m = (strandEnds n).1 ∨ m = (strandEnds n).2) → 0 ≤ y m) →
        ∀ m, 0 ≤ y m ∧ y m ≤ 1 / 2 := by
      intro y h1 h2 h3 h4
      fin_cases n <;> simp [pairSum, strandEnds, Fin.forall_fin_succ] at h2 h3 h4 ⊢ <;>
        (repeat' constructor) <;> linarith
    exact key _ hsum (hsn ▸ by linarith) (fun m => (hd m).1) fun m => (hd m).2
  refine ⟨⟨hb, sum_pull hx.1.2⟩, fun i j hij => ?_⟩
  by_contra hge
  push Not at hge
  have hy : pull inPull x ∈ octBelow 2 :=
    ⟨⟨hb, sum_pull hx.1.2⟩, fun a b _ => by linarith [(hb a).2, (hb b).2]⟩
  have hij' : pairSum (pull inPull x) (strandBetween i j) = pull inPull x i + pull inPull x j := by
    rcases strandBetween_spec hij with e | e <;> simp [pairSum, e, add_comm]
  have := eq_of_three_quarters_lt hy (n := strandBetween i j) (l := n) (by linarith) (by linarith)
  rw [this] at hij'
  linarith

/-- Pulling in undoes pulling out. -/
theorem pull_inPull_outPull (hx : x ∈ octBelow (5 / 6)) : pull inPull (pull outPull x) = x := by
  by_cases h : ∀ n, pairSum x n ≤ 3 / 4
  · rw [pull_of_forall_le outPull_of_le h, pull_of_forall_le inPull_of_le h]
  push Not at h
  obtain ⟨n, hn⟩ := h
  have hs1 : pairSum x n < 5 / 6 := hx.2 _ _ (by fin_cases n <;> decide)
  obtain ⟨ht, -, -⟩ := outPull_of_lt hn hs1
  have hn' : pairSum (pull outPull x) n = 3 * pairSum x n - 3 / 2 := by
    rw [pairSum_pull outPull_of_le hx hn, ht, div_mul_cancel₀ _ (by linarith)]
    ring
  have hy := pull_outPull_mem hx
  funext m
  have hk : (1 - inPull (3 * pairSum x n - 3 / 2)) * (1 - outPull (pairSum x n)) = 1 := by
    rw [ht, (inPull_of_lt (s := 3 * pairSum x n - 3 / 2) (by linarith) (by linarith)).1,
      one_sub_div (by linarith), one_sub_div (by linarith), div_mul_div_comm,
      div_eq_one_iff_eq (mul_ne_zero (by linarith) (by linarith))]
    ring
  rw [pull_of_lt inPull_of_le hy (n := n) (by linarith), hn', pull_of_lt outPull_of_le hx hn]
  linear_combination (x m - (edgeMiddle n).1 m) * hk

/-- Pulling out undoes pulling in. -/
theorem pull_outPull_inPull (hx : x ∈ octBelow 1) : pull outPull (pull inPull x) = x := by
  by_cases h : ∀ n, pairSum x n ≤ 3 / 4
  · rw [pull_of_forall_le inPull_of_le h, pull_of_forall_le outPull_of_le h]
  push Not at h
  obtain ⟨n, hn⟩ := h
  have hs1 : pairSum x n < 1 := hx.2 _ _ (by fin_cases n <;> decide)
  obtain ⟨ht, hs⟩ := inPull_of_lt hn hs1
  have hn' : pairSum (pull inPull x) n = (pairSum x n + 3 / 2) / 3 := by
    rw [pairSum_pull inPull_of_le hx hn, hs]
  have hy := pull_inPull_mem hx
  funext m
  have hk : (1 - outPull ((pairSum x n + 3 / 2) / 3)) * (1 - inPull (pairSum x n)) = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, u = (pairSum x n + 3 / 2) / 3 := ⟨_, rfl⟩
    have hsu : pairSum x n = 3 * u - 3 / 2 := by linarith
    rw [← hu, ht, (outPull_of_lt (s := u) (by linarith) (by linarith)).1, hsu,
      one_sub_div (by linarith), one_sub_div (by linarith), div_mul_div_comm,
      div_eq_one_iff_eq (mul_ne_zero (by linarith) (by linarith))]
    ring
  rw [pull_of_lt outPull_of_le hy (n := n) (by linarith), hn', pull_of_lt inPull_of_le hx hn]
  linear_combination (x m - (edgeMiddle n).1 m) * hk

/-- A pull is continuous where its weight is. -/
theorem continuous_pull {s : Set (Fin 4 → ℝ)} (h : ∀ n, Continuous fun q : s => k (pairSum q.1 n)) :
    Continuous fun q : s => pull k q.1 := by
  unfold pull
  exact continuous_pi fun m => ((continuous_apply m).comp continuous_subtype_val).add
    (continuous_finsetSum _ fun n _ => (h n).mul
      (continuous_const.sub ((continuous_apply m).comp continuous_subtype_val)))

/-- A pair sum is continuous. -/
theorem continuous_pairSum (n : Fin 6) : Continuous fun x : Fin 4 → ℝ => pairSum x n :=
  (continuous_apply _).add (continuous_apply _)

/-- **Opening the truncations out to the vertices.** -/
def pullHomeomorph : ↥(octBelow (5 / 6)) ≃ₜ ↥(octBelow 1) where
  toFun q := ⟨pull outPull q.1, pull_outPull_mem q.2⟩
  invFun q := ⟨pull inPull q.1, pull_inPull_mem q.2⟩
  left_inv q := Subtype.ext (pull_inPull_outPull q.2)
  right_inv q := Subtype.ext (pull_outPull_inPull q.2)
  continuous_toFun := by
    refine (continuous_pull fun n => ?_).subtype_mk _
    have hc := (continuous_pairSum n).comp (continuous_subtype_val (p := (· ∈ octBelow (5 / 6))))
    exact continuous_const.max (((continuous_const.mul hc).sub continuous_const).div
      (continuous_const.sub hc) fun q => by
        have : pairSum q.1 n < 5 / 6 := q.2.2 _ _ (by fin_cases n <;> decide)
        linarith)
  continuous_invFun := by
    refine (continuous_pull fun n => ?_).subtype_mk _
    have hc := (continuous_pairSum n).comp (continuous_subtype_val (p := (· ∈ octBelow 1)))
    exact continuous_const.min ((continuous_const.sub (continuous_const.mul hc)).div
      (continuous_const.mul (continuous_const.sub hc)) fun q => by
        have : pairSum q.1 n < 1 := q.2.2 _ _ (by fin_cases n <;> decide)
        linarith)

/-- The pull keeps the hexagons. -/
theorem pullHomeomorph_apply_eq_zero_iff (q : ↥(octBelow (5 / 6))) (m : Fin 4) :
    (pullHomeomorph q).1 m = 0 ↔ q.1 m = 0 := by
  show pull outPull q.1 m = 0 ↔ _
  by_cases h : ∀ n, pairSum q.1 n ≤ 3 / 4
  · rw [pull_of_forall_le outPull_of_le h]
  push Not at h
  obtain ⟨n, hn⟩ := h
  obtain ⟨h0, h1⟩ := outPull_mem q.2 n
  rw [pull_of_lt outPull_of_le q.2 hn]
  obtain ⟨h2, h3⟩ := q.2.1.1 m
  by_cases hm : m = (strandEnds n).1 ∨ m = (strandEnds n).2
  · rw [edgeMiddle_apply, if_pos hm]
    have : 1 / 4 < q.1 m := by
      unfold pairSum at hn
      rcases hm with rfl | rfl
      · linarith [(q.2.1.1 (strandEnds n).2).2]
      · linarith [(q.2.1.1 (strandEnds n).1).2]
    constructor <;> intro e <;> nlinarith
  · rw [edgeMiddle_apply, if_neg hm]
    constructor <;> intro e <;> nlinarith

/-- The pull keeps the triangles at the corners. -/
theorem pullHomeomorph_apply_eq_half_iff (q : ↥(octBelow (5 / 6))) (m : Fin 4) :
    (pullHomeomorph q).1 m = 1 / 2 ↔ q.1 m = 1 / 2 := by
  show pull outPull q.1 m = 1 / 2 ↔ _
  by_cases h : ∀ n, pairSum q.1 n ≤ 3 / 4
  · rw [pull_of_forall_le outPull_of_le h]
  push Not at h
  obtain ⟨n, hn⟩ := h
  obtain ⟨h0, h1⟩ := outPull_mem q.2 n
  rw [pull_of_lt outPull_of_le q.2 hn]
  obtain ⟨h2, h3⟩ := q.2.1.1 m
  by_cases hm : m = (strandEnds n).1 ∨ m = (strandEnds n).2
  · rw [edgeMiddle_apply, if_pos hm]
    constructor <;> intro e <;> nlinarith
  · have hlt : q.1 m < 1 / 2 := by
      have hs := q.2.1.2
      rw [Fin.sum_univ_four] at hs
      fin_cases n <;> simp [pairSum, strandEnds] at hn hm <;> fin_cases m <;> simp at hm ⊢ <;>
        linarith [(q.2.1.1 0).1, (q.2.1.1 1).1, (q.2.1.1 2).1, (q.2.1.1 3).1]
    rw [edgeMiddle_apply, if_neg hm]
    constructor <;> intro e <;> nlinarith

/-- The pull commutes with the permutations of the coordinates. -/
theorem pullHomeomorph_perm (σ : Equiv.Perm (Fin 4)) {q q' : ↥(octBelow (5 / 6))}
    (h : ∀ m, q'.1 m = q.1 (σ.symm m)) (m : Fin 4) :
    (pullHomeomorph q').1 m = (pullHomeomorph q).1 (σ.symm m) := by
  show pull outPull q'.1 m = pull outPull q.1 (σ.symm m)
  have hp : ∀ n, ∃ l, pairSum q'.1 n = pairSum q.1 l ∧
      ∀ a, (edgeMiddle n).1 a = (edgeMiddle l).1 (σ.symm a) := fun n => by
    have hne : σ.symm (strandEnds n).1 ≠ σ.symm (strandEnds n).2 :=
      σ.symm.injective.ne (by fin_cases n <;> decide)
    refine ⟨strandBetween (σ.symm (strandEnds n).1) (σ.symm (strandEnds n).2), ?_, fun a => ?_⟩
    · rcases strandBetween_spec hne with e | e <;> simp [pairSum, e, h, add_comm]
    · rcases strandBetween_spec hne with e | e <;>
        simp [edgeMiddle_apply, e, σ.symm.injective.eq_iff, or_comm]
  by_cases hq' : ∀ n, pairSum q'.1 n ≤ 3 / 4
  · have hq : ∀ n, pairSum q.1 n ≤ 3 / 4 := fun n => by
      have hne : σ (strandEnds n).1 ≠ σ (strandEnds n).2 :=
        σ.injective.ne (by fin_cases n <;> decide)
      have h1 := hq' (strandBetween (σ (strandEnds n).1) (σ (strandEnds n).2))
      unfold pairSum at h1 ⊢
      rcases strandBetween_spec hne with e | e <;> simp [e, h] at h1 <;> linarith
    rw [pull_of_forall_le outPull_of_le hq', pull_of_forall_le outPull_of_le hq, h]
  · push Not at hq'
    obtain ⟨n, hn⟩ := hq'
    obtain ⟨l, hl, hmid⟩ := hp n
    rw [pull_of_lt outPull_of_le q'.2 hn,
      pull_of_lt outPull_of_le q.2 (n := l) (hl ▸ hn), hl, hmid, h]

end FundamentalShadowLink
