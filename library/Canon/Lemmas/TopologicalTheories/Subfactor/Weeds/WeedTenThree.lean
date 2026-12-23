import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Duality.DualTwistedEdges
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.TriplePointInequality
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.WeedCBelowFive
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf
import Mathlib.Tactic.LinearCombination

/-!
# The weeds W10.3 and W10.4 above index five, from branch depth eight

In a translate of the third or the fourth weed of annular multiplicities `*10` in the list of
Afzaly, Morrison and Penneys one graph has a univalent branch at depth `n`. The two vertices `B`,
`C` above its other branch each have two children, all but one of them leaves; say `B` has the
child with a vertex above it. The two branches of the other graph have one child each, of the
weights of `B` and `C`, so the triple point inequality reads `(B - C) ^ 2 ≤ d ^ 2`. With
`X = d ^ 2` and `u` the weight of the end of the chain, positivity above `B` gives
`u ≤ (X ^ 3 - 7 X ^ 2 + 13 X - 5) (B - C)`. So `u ≤ d (X ^ 3 - 7 X ^ 2 + 13 X - 5)`, which is less
than `[8]`, against `n ≥ 8`.

## Main definitions

* `FarTopology.Subf.weedTenThreeDead`: the test.

## Main results

* `FarTopology.Subf.cheb_le_of_weedTenThree`: the bound on the end of the chain.
* `FarTopology.Subf.lt_cheb_add_seven`: the bound fails from depth seven on.
* `FarTopology.Subf.false_of_weedTenThreeDead`: soundness of the test.
-/

namespace FarTopology.Subf

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

/-- The weight `u` of the end of the chain below a branch `a` with children `B` and `C`, where
`C` carries two leaves `l`, `l'` and `B` a leaf `U` and a vertex `V` with `W` above it, if the
difference of `B` and `C` is at most `d` in absolute value. -/
theorem cheb_le_of_weedTenThree {d u a B C l l' U V W : ℝ} (hd : 0 < d) (h5 : 5 < d ^ 2)
    (ha : u + (B + C) = d * a) (hC : a + (l + l') = d * C) (hl : C = d * l) (hl' : C = d * l')
    (hB : a + (U + V) = d * B) (hU : B = d * U) (hV : B + W = d * V) (hW : V ≤ d * W)
    (hD : (B - C) ^ 2 ≤ d ^ 2) :
    u ≤ d * (d ^ 6 - 7 * d ^ 4 + 13 * d ^ 2 - 5) := by
  obtain ⟨X, hX⟩ : ∃ X, X = d ^ 2 := ⟨_, rfl⟩
  have h2 : 0 < X - 2 := by linarith
  have hc0 : 0 < X ^ 3 - 7 * X ^ 2 + 13 * X - 5 := by
    nlinarith [mul_pos (show (0 : ℝ) < X - 5 by linarith) (show (0 : ℝ) < X by linarith)]
  have eC : (X - 2) * C = d * a := by linear_combination -d * hC - hl - hl' + C * hX
  have eV : d * V = (X - 1) * B - d * a := by linear_combination d * hB + hU - B * hX
  have eW : W = (X - 2) * B - d * a := by linear_combination hV + eV
  have hpos : (X - 1) * B - d * a ≤ X * ((X - 2) * B - d * a) := by
    rw [← eV, ← eW, hX]
    nlinarith [mul_le_mul_of_nonneg_left hW hd.le]
  have eB : (X - 2) * B = (X - 3) * (d * a) - (X - 2) * u := by
    linear_combination (X - 2) * ha - eC
  have key : (X ^ 2 - 3 * X + 1) * ((X - 2) * u) ≤
      (X ^ 3 - 7 * X ^ 2 + 13 * X - 5) * (d * a) := by
    have e : (X ^ 2 - 3 * X + 1) * ((X - 3) * (d * a) - (X - 2) * u) =
        (X - 2) * ((X ^ 2 - 3 * X + 1) * B) := by rw [← eB]; ring
    nlinarith [mul_le_mul_of_nonneg_left hpos h2.le]
  have hDc : u ≤ (X ^ 3 - 7 * X ^ 2 + 13 * X - 5) * (B - C) := by
    refine le_of_mul_le_mul_left ?_ h2
    have e : (X - 2) * (B - C) = (X - 4) * (d * a) - (X - 2) * u := by
      linear_combination eB - eC
    rw [mul_left_comm (X - 2), e]
    nlinarith [mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ X - 4 by linarith)]
  have hle : B - C ≤ d := by nlinarith
  rw [show d ^ 6 - 7 * d ^ 4 + 13 * d ^ 2 - 5 = X ^ 3 - 7 * X ^ 2 + 13 * X - 5 by rw [hX]; ring,
    mul_comm d]
  exact hDc.trans (mul_le_mul_of_nonneg_left hle hc0.le)

/-- From depth seven on the weights of a chain exceed the bound of `cheb_le_of_weedTenThree`. -/
theorem lt_cheb_add_seven {d : ℝ} (hd : 0 < d) (h5 : 5 < d ^ 2) (k : ℕ) :
    d * (d ^ 6 - 7 * d ^ 4 + 13 * d ^ 2 - 5) < cheb d (k + 7) := by
  have hd2 : 2 ≤ d := by nlinarith
  have h7 : cheb d 7 = d * (d ^ 6 - 6 * d ^ 4 + 10 * d ^ 2 - 4) := by
    simp only [cheb_add_two, cheb_one, cheb_zero, zero_add]
    ring
  refine lt_of_lt_of_le ?_
    (monotone_nat_of_le_succ (fun i => (cheb_pos_and_le_succ hd2 i).2) (Nat.le_add_left 7 k))
  rw [h7]
  exact mul_lt_mul_of_pos_left (by nlinarith) hd

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **No translate of W10.3 or W10.4 with squared modulus above five and branch depth at least
eight.** The dual lattice has the graph with the univalent branch. -/
theorem not_weedTenThree_of_levels (L : LambdaLattice 𝔄) (hst : L.IsStandard)
    (h5 : 5 < L.modulus ^ 2) {n : ℕ} (hn : 8 ≤ n)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf n c) (hc' : L.dual.wgraph.IsChainOf n c')
    {A₀ A₁ B₀ B₁ : L.PrincipalVertex} {P Q R₀ R₁ S₀ S₁ S₂ S₃ W : L.dual.PrincipalVertex}
    (h₀ : IsLevelList L.wgraph n [A₀, A₁]) (h₁ : IsLevelList L.wgraph (n + 1) [B₀, B₁])
    (h₀' : IsLevelList L.dual.wgraph n [P, Q]) (h₁' : IsLevelList L.dual.wgraph (n + 1) [R₀, R₁])
    (h₂' : IsLevelList L.dual.wgraph (n + 2) [S₀, S₁, S₂, S₃])
    (h₃' : IsLevelList L.dual.wgraph (n + 3) [W])
    (r₀ : [A₀, A₁].map (levelRow L.wgraph [c (n - 1)]) = [[1], [1]])
    (r₁ : [B₀, B₁].map (levelRow L.wgraph [A₀, A₁]) = [[0, 1], [1, 0]])
    (r₀' : [P, Q].map (levelRow L.dual.wgraph [c' (n - 1)]) = [[1], [1]])
    (r₁' : [R₀, R₁].map (levelRow L.dual.wgraph [P, Q]) = [[0, 1], [0, 1]])
    (r₂' : [S₀, S₁, S₂, S₃].map (levelRow L.dual.wgraph [R₀, R₁]) =
      [[0, 1], [0, 1], [1, 0], [1, 0]])
    (r₃' : [W].map (levelRow L.dual.wgraph [S₀, S₁, S₂, S₃]) = [[0, 1, 0, 0]] ∨
      [W].map (levelRow L.dual.wgraph [S₀, S₁, S₂, S₃]) = [[0, 0, 0, 1]])
    (hB₀ : L.dual.wgraph.wt R₀ = L.wgraph.wt B₀) (hB₁ : L.dual.wgraph.wt R₁ = L.wgraph.wt B₁) :
    False := by
  classical
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  rw [show k + 8 - 1 = k + 7 from rfl] at r₀ r₀'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at r₀ r₁ r₀' r₁' r₂' r₃'
  have hA : A₀ ≠ A₁ := by simpa using h₀.1
  have hPQ : P ≠ Q := by simpa using h₀'.1
  have hlev : ∀ w, L.wgraph.depth w = k + 8 ↔ w = A₀ ∨ w = A₁ := fun w => by simp [← h₀.2]
  have hlev' : ∀ w, L.dual.wgraph.depth w = k + 8 ↔ w = P ∨ w = Q := fun w => by simp [← h₀'.2]
  have hb : IsLevelList L.wgraph (k + 7) [c (k + 7)] :=
    ⟨List.nodup_singleton _, fun v => by
      rw [List.mem_singleton]
      exact ⟨fun hv => hv ▸ (hc.1 (k + 7) (by omega)).1,
        fun hv => (hc.1 (k + 7) (by omega)).2 v hv⟩⟩
  have hb' : IsLevelList L.dual.wgraph (k + 7) [c' (k + 7)] :=
    ⟨List.nodup_singleton _, fun v => by
      rw [List.mem_singleton]
      exact ⟨fun hv => hv ▸ (hc'.1 (k + 7) (by omega)).1,
        fun hv => (hc'.1 (k + 7) (by omega)).2 v hv⟩⟩
  have dS : ∀ {w}, w ∈ [S₀, S₁, S₂, S₃] → L.dual.wgraph.depth w = k + 8 + 2 := fun hw =>
    (h₂'.2 _).1 hw
  have hA₀ := sum_map_add_sum_map_eq hG hb (above := [B₀, B₁]) h₁ (w := A₀)
    ((hlev A₀).2 (Or.inl rfl))
  have hA₁ := sum_map_add_sum_map_eq hG hb (above := [B₀, B₁]) h₁ (w := A₁)
    ((hlev A₁).2 (Or.inr rfl))
  have hQ := sum_map_add_sum_map_eq hG' hb' (above := [R₀, R₁]) h₁' (w := Q)
    ((hlev' Q).2 (Or.inr rfl))
  have hR₀ := sum_map_add_sum_map_eq hG' h₀' (above := [S₀, S₁, S₂, S₃]) h₂' (w := R₀)
    ((h₁'.2 R₀).1 (by simp))
  have hR₁ := sum_map_add_sum_map_eq hG' h₀' (above := [S₀, S₁, S₂, S₃]) h₂' (w := R₁)
    ((h₁'.2 R₁).1 (by simp))
  have hS₀ := sum_map_add_sum_map_eq hG' h₁' (above := [W]) h₃' (dS (w := S₀) (by simp))
  have hS₁ := sum_map_add_sum_map_eq hG' h₁' (above := [W]) h₃' (dS (w := S₁) (by simp))
  have hS₂ := sum_map_add_sum_map_eq hG' h₁' (above := [W]) h₃' (dS (w := S₂) (by simp))
  have hS₃ := sum_map_add_sum_map_eq hG' h₁' (above := [W]) h₃' (dS (w := S₃) (by simp))
  have dW : L.dual.wgraph.depth W = k + 8 + 3 := (h₃'.2 W).1 (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r₀, r₁, r₀', r₁', r₂',
    hB₀, hB₁, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at hA₀ hA₁ hQ hR₀ hR₁ hS₀ hS₁ hS₂ hS₃
  rw [hG.wt_chain_eq_cheb hc (k + 7) (by omega)] at hA₀ hA₁
  rw [hG'.wt_chain_eq_cheb hc' (k + 7) (by omega)] at hQ
  have htpo := sq_wt_sub_wt_le_one_of_univalent L hst (by omega) hc hc' hA hlev r₀.1 r₀.2 hPQ
    hlev' r₀'.1 r₀'.2 fun y hy => by
      rcases List.mem_pair.1 ((h₁'.2 y).2 hy) with rfl | rfl
      · exact r₁'.1.1
      · exact r₁'.2.1
  have hD : (L.wgraph.wt B₁ - L.wgraph.wt B₀) ^ 2 ≤ L.modulus ^ 2 := by
    rw [show L.wgraph.wt B₁ - L.wgraph.wt B₀ =
        L.modulus * (L.wgraph.wt A₀ - L.wgraph.wt A₁) by linear_combination hA₀ - hA₁, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) htpo
  have hlt := lt_cheb_add_seven L.modulus_pos h5 k
  rcases r₃' with r₃' | r₃'
  · simp only [r₃', Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at hS₀ hS₁ hS₂ hS₃
    have hW := (wt_le_up_and_wt_le_mul hG' (x := S₁) (y := W) (by rw [dW, dS (by simp)])
      (by simp [r₃'])).2
    exact hlt.not_ge (cheb_le_of_weedTenThree L.modulus_pos h5
      (ha := by linear_combination hQ) hR₀ hS₂ hS₃ hR₁ hS₀ hS₁ hW hD)
  · simp only [r₃', Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at hS₀ hS₁ hS₂ hS₃
    have hW := (wt_le_up_and_wt_le_mul hG' (x := S₃) (y := W) (by rw [dW, dS (by simp)])
      (by simp [r₃'])).2
    exact hlt.not_ge (cheb_le_of_weedTenThree L.modulus_pos h5 hQ hR₁ hS₀ hS₁ hR₀ hS₂ hS₃ hW
      (by rw [sub_sq_comm]; exact hD))

/-- The four depths of W10.3 or W10.4, by two of the units two above the branches and the rows of
the top vertices, the graph with the univalent branch second. -/
def weedTenThreeTail (above : List (List ℕ ⊕ List ℕ × List ℕ)) (row' row : List ℕ) :
    List LevelUnits :=
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([0, 1], [0, 1]), ([1, 0], [0, 1])],
    .even [Sum.inl [0, 1], Sum.inl [1, 0], Sum.inl [1, 1]]
      (Sum.inl [0, 1] :: Sum.inl [0, 1] :: above),
    .odd [(row', row)]]

/-- The tails of the two weeds, each in the two orientations. -/
def weedTenThreeTails : List (List LevelUnits) :=
  [weedTenThreeTail [Sum.inr ([1, 0], [1, 0])] [1, 0, 0] [0, 1, 0, 0],
    weedTenThreeTail [Sum.inl [1, 0], Sum.inl [1, 0]] [0, 1, 0] [0, 0, 0, 1]]

/-- The test on a state that begins at depth `m`, with `r` chain edges. -/
def weedTenThreeDead (m r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 7 (m + r) &&
    weedTenThreeTails.any fun t => hasTail r t s || hasTail r (t.map LevelUnits.exchange) s

/-- Either weed in the graph of a standard λ-lattice and a graph with a bijection onto that of
its dual. -/
theorem false_of_weedTenThreeTail {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (M : LambdaLattice 𝔄) (hst : M.IsStandard) (h5 : 5 < M.modulus ^ 2)
    {V' : Type*} {G' : WGraph V'} (σ : V' ≃ M.dual.PrincipalVertex)
    (hσ : ∀ v, M.dual.wgraph.depth (σ v) = G'.depth v ∧ M.dual.wgraph.wt (σ v) = G'.wt v ∧
      ∀ w, M.dual.wgraph.adj (σ v) (σ w) = G'.adj v w)
    {D : DepthMatching M.wgraph G'}
    (hacr : ∀ n (hn : Odd n) (v : {v // M.wgraph.depth v = n}),
      G'.wt (D.across n hn v).1 = M.wgraph.wt v.1)
    {m r : ℕ} (hmr : 7 ≤ m + r) {above : List (List ℕ ⊕ List ℕ × List ℕ)} {row' row : List ℕ}
    (habove : above.flatMap unitRows = [[1, 0], [1, 0]])
    (hrow : row = [0, 1, 0, 0] ∨ row = [0, 0, 0, 1])
    {kv : ℕ → List M.PrincipalVertex} {kv' : ℕ → List V'}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedTenThreeTail above row' row))
    {c : ℕ → M.PrincipalVertex} {c' : ℕ → V'} (hc : M.wgraph.IsChainOf (m + r + 1) c)
    (hc' : G'.IsChainOf (m + r + 1) c') : False := by
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))
  have hb' := levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  have heven : Even (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, weedTenThreeTail])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, weedTenThreeTail, List.getElem_cons_zero] at this
    exact this.1
  have he : Even (r + 1) := h.even_add_iff.1 heven
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [weedTenThreeTail])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [weedTenThreeTail])
  obtain ⟨-, g₂', -, p₂'⟩ := h.rows_tail (i := 2) (by simp [weedTenThreeTail])
  obtain ⟨-, g₃', -, p₃'⟩ := h.rows_tail (i := 3) (by simp [weedTenThreeTail])
  have m₁ := h.matched_tail (i := 1) (by simp [weedTenThreeTail]) he.add_one
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, weedTenThreeTail, List.getElem_cons_zero,
    List.getElem_cons_succ, LevelUnits.leftRows, LevelUnits.rightRows, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, habove, unitRows, List.cons_append,
    List.nil_append, List.append_nil] at g₀ g₀' g₁ g₁' g₂' g₃' p₀ p₀' p₁ p₁' p₂' p₃' m₁
  obtain ⟨A₀, A₁, hA⟩ := List.length_eq_two.1
    (show (kv (r + 1)).length = 2 by simpa using congrArg List.length p₀)
  obtain ⟨P, Q, hP⟩ := List.length_eq_two.1
    (show (kv' (r + 1)).length = 2 by simpa using congrArg List.length p₀')
  obtain ⟨B₀, B₁, hB⟩ := List.length_eq_two.1
    (show (kv (r + 2)).length = 2 by simpa using congrArg List.length p₁)
  obtain ⟨R₀, R₁, hR⟩ := List.length_eq_two.1
    (show (kv' (r + 2)).length = 2 by simpa using congrArg List.length p₁')
  obtain ⟨S₀, S₁, S₂, S₃, hS⟩ : ∃ S₀ S₁ S₂ S₃, kv' (r + 3) = [S₀, S₁, S₂, S₃] := by
    have : (kv' (r + 3)).length = 4 := by simpa using congrArg List.length p₂'
    match hl : kv' (r + 3), this with
    | [a, b, e, f], _ => exact ⟨a, b, e, f, rfl⟩
  obtain ⟨W, hW⟩ := List.length_eq_one_iff.1
    (show (kv' (r + 4)).length = 1 by simpa using congrArg List.length p₃')
  rw [hA] at g₀ p₀ p₁
  rw [hP] at g₀' p₀' p₁'
  rw [hB] at g₁ p₁ m₁
  rw [hR] at g₁' p₁' p₂' m₁
  rw [hS] at g₂' p₂' p₃'
  rw [hW] at g₃' p₃'
  rw [hb] at p₀
  rw [hb'] at p₀'
  rw [show m + (r + 1) = m + r + 1 from rfl] at g₀ g₀'
  rw [show m + (r + 2) = m + r + 1 + 1 from rfl] at g₁ g₁'
  rw [show m + (r + 3) = m + r + 1 + 2 from rfl] at g₂'
  rw [show m + (r + 4) = m + r + 1 + 3 from rfl] at g₃'
  have hwt : ∀ {z : M.PrincipalVertex} {z' : V'}, D.Matched z z' →
      M.dual.wgraph.wt (σ z') = M.wgraph.wt z := fun {z z'} hm =>
    (hσ z').2.1.trans (hm.wt_eq hacr)
  have p₃'' := (map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [S₀, S₁, S₂, S₃] [W]).trans p₃'
  exact not_weedTenThree_of_levels M hst h5 (n := m + r + 1) (by omega) hc
    (isChainOf_comp_of_equiv σ (fun v => (hσ v).1) (fun v => (hσ v).2.2) hc')
    g₀ g₁
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₀' :
      IsLevelList M.dual.wgraph _ [σ P, σ Q])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₁' :
      IsLevelList M.dual.wgraph _ [σ R₀, σ R₁])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₂' :
      IsLevelList M.dual.wgraph _ [σ S₀, σ S₁, σ S₂, σ S₃])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₃' :
      IsLevelList M.dual.wgraph _ [σ W])
    p₀ p₁
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [c' (m + r)] [P, Q]).trans p₀')
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [P, Q] [R₀, R₁]).trans p₁')
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [R₀, R₁] [S₀, S₁, S₂, S₃]).trans p₂')
    (hrow.imp (fun e => p₃''.trans (by rw [e])) (fun e => p₃''.trans (by rw [e])))
    (hwt (m₁ (B₀, R₀) (by simp))) (hwt (m₁ (B₁, R₁) (by simp)))

variable {L : LambdaLattice 𝔄}

/-- **Soundness of the test.** -/
theorem false_of_weedTenThreeDead (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    {m r : ℕ} {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weedTenThreeDead m r s = true) : False := by
  simp only [weedTenThreeDead, weedTenThreeTails, List.any_cons, List.any_nil, Bool.or_false,
    Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hmr, hs⟩ := hdead
  obtain ⟨above, row', row, habove, hrow, hs⟩ : ∃ above row' row,
      above.flatMap unitRows = [[1, 0], [1, 0]] ∧
      (row = [0, 1, 0, 0] ∨ row = [0, 0, 0, 1]) ∧
      (hasTail r (weedTenThreeTail above row' row) s = true ∨
        hasTail r ((weedTenThreeTail above row' row).map LevelUnits.exchange) s = true) :=
    hs.elim (fun e => ⟨_, _, _, rfl, Or.inl rfl, e⟩) (fun e => ⟨_, _, _, rfl, Or.inr rfl, e⟩)
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    exact false_of_weedTenThreeTail L hst h5 (Equiv.refl _) (fun v => ⟨rfl, rfl, fun _ => rfl⟩)
      (fun _ hn => wt_depthMatching_across hst hn) hmr habove hrow hkv hc hc'
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨σ, -, hσ⟩ := exists_wgraph_dual_dual_equiv L
    refine false_of_weedTenThreeTail L.dual (L.dual_isStandard hst) (by rwa [L.dual_modulus])
      σ hσ (fun n hn v => ?_) hmr habove hrow hkv hc' hc
    have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

end FarTopology.Subf
