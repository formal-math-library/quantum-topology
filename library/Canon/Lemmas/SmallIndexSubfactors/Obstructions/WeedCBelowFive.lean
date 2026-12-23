import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.TriplePointInequality
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.WeightOneVertex
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.SmallWeights
import Mathlib.Tactic.LinearCombination

/-!
# The weed C at indices above four up to `21 / 4`

Let both graphs be a translate of the weed C (the truncation W10.2 of AMP p. 80) over chains up to
the branch depth `n`, with modulus `d`, `X = d ^ 2 ≤ 21 / 4`. The eigenvector equations express
every weight in `X` and the last two weights of the chain; the difference `D` of the branches of the
graph without a univalent one is `u / X`, where `u` is the one vertex of depth `n + 2` of the other
graph. For `n ≥ 6` a vertex above `n + 3` would have negative weight unless `D > 1`, against the
triple point inequality. For `n = 4` the inequality gives `X ≤ 3 + √3`, and then a vertex of depth
`8` would have a weight in `(0, 1)`, `(1, √2)` or a weight one at a wrong place.

## Main results

* `SmallIndexSubfactors.weedC_values`: the weights.
* `SmallIndexSubfactors.not_weedC_of_six_le`: the translates with `n ≥ 6`.
* `SmallIndexSubfactors.not_weedC_of_levels_of_lt`: no translate of C with
  `4 < d ^ 2 ≤ 21 / 4`.
-/

open GapArithmetic Subfactor.Gap SmallIndexSubfactors.Enumeration

namespace SmallIndexSubfactors

/-- The weights of a translate of the weed C. In the graph with the univalent branch: `q'` it,
`p'` the other one, `a₁`, `a₂` above `p'` of which `a₂` is a leaf, `u` above `a₁` with the two
children `e₁`, `e₂`. In the other graph: the branches `p`, `q`, and `x₁`, `x₂`, `x₃` of which `x₁`
has the child `e₁`, `x₂` over `a₂` the child `e₂`, and the leaf `x₃` over `a₁` has the weight of
`x₂`. -/
theorem weedC_values {d s t p q p' q' a₁ a₂ u x₁ x₂ e₁ e₂ : ℝ} (hpq : p + q = s)
    (hpq' : p' + q' = s) (hq' : d * q' = t) (ha₂ : d * a₂ = p') (hp' : d * p' = t + a₁ + a₂)
    (ha₁ : d * a₁ = p' + u) (hq : d * q = t + a₂) (hx₃ : d * x₂ = a₁) (hx₂ : d * x₂ = a₂ + e₂)
    (hu : d * u = a₁ + e₁ + e₂) (hx₁ : d * x₁ = a₁ + e₁) :
    d * p' = d * s - t ∧ u = (d ^ 2 - 2) * p' - d * t ∧ d ^ 2 * (p - q) = u ∧
      d * e₂ = u ∧ d * e₁ = u * (d ^ 2 - 2) - p' ∧ d ^ 2 * x₁ = u * (d ^ 2 - 1) := by
  have h1 : d * p' = d * s - t := by linear_combination d * hpq' - hq'
  have h2 : u = (d ^ 2 - 2) * p' - d * t := by linear_combination -ha₁ - d * hp' - ha₂
  have h3 : d * e₂ = u := by linear_combination -d * hx₂ + d * hx₃ - ha₂ + ha₁
  have h4 : d * e₁ = u * (d ^ 2 - 2) - p' := by linear_combination -d * hu - ha₁ - h3
  refine ⟨h1, h2, ?_, h3, h4, ?_⟩
  · linear_combination d ^ 2 * hpq - 2 * d * hq - 2 * ha₂ - h2 - d * h1
  · linear_combination d * hx₁ + ha₁ + h4

/-- The weights along a chain grow while `2 ≤ d`. -/
theorem cheb_pos_and_le_succ {d : ℝ} (hd : 2 ≤ d) (k : ℕ) :
    0 < cheb d k ∧ cheb d k ≤ cheb d (k + 1) := by
  induction k with
  | zero => rw [cheb_zero, cheb_one]; exact ⟨one_pos, by linarith⟩
  | succ k ih =>
    refine ⟨lt_of_lt_of_le ih.1 ih.2, ?_⟩
    rw [cheb_add_two]
    nlinarith

/-- No translate of the weed C to a depth `n ≥ 6` with `4 < d ^ 2 ≤ 21 / 4`: the vertex above
`e₁` in the graph with the univalent branch has a nonnegative weight only if the branches of the
other graph differ by more than one. -/
theorem not_weedC_of_six_le {d : ℝ} (hd : 0 < d) (h4 : 4 < d ^ 2) (h5 : d ^ 2 ≤ 21 / 4) {n : ℕ}
    (hn : 6 ≤ n) {p' u D : ℝ} (hp' : d * p' = d * cheb d n - cheb d (n - 1))
    (hu : u = (d ^ 2 - 2) * p' - d * cheb d (n - 1)) (hD : d ^ 2 * D = u) (htpo : D ^ 2 ≤ 1)
    (hup : p' ≤ u * (d ^ 2 - 3)) : False := by
  have hd2 : 2 < d := by nlinarith
  have hd5 : d < 23 / 10 := by nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hp' hu
  have hpos := fun k => cheb_pos_and_le_succ hd2.le k
  have hmono : Monotone (cheb d) := monotone_nat_of_le_succ fun k => (hpos k).2
  have e2 : cheb d 2 = d ^ 2 - 1 := cheb_two d
  have e3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, e2, cheb_one]; ring
  have e4 : cheb d 4 = d ^ 4 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, e3, e2]; ring
  have e5 : cheb d 5 = d * (d ^ 4 - 4 * d ^ 2 + 3) := by rw [cheb_add_two, e4, e3]; ring
  have e6 : cheb d 6 = d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1 := by rw [cheb_add_two, e5, e4]; ring
  -- the ratio of consecutive weights decreases
  have hratio : ∀ j, 5 ≤ j → cheb d (j + 1) * cheb d 5 ≤ cheb d j * cheb d 6 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rw [mul_comm]
    | succ j hj ih =>
      have hc := cheb_cassini d j
      have h1 : cheb d (j + 2) * cheb d j ≤ cheb d (j + 1) ^ 2 := by
        rw [cheb_add_two]
        nlinarith
      refine le_of_mul_le_mul_right ?_ (hpos j).1
      calc cheb d (j + 1 + 1) * cheb d 5 * cheb d j
          = cheb d (j + 2) * cheb d j * cheb d 5 := by ring
        _ ≤ cheb d (j + 1) ^ 2 * cheb d 5 := mul_le_mul_of_nonneg_right h1 (hpos 5).1.le
        _ = cheb d (j + 1) * cheb d 5 * cheb d (j + 1) := by ring
        _ ≤ cheb d j * cheb d 6 * cheb d (j + 1) :=
            mul_le_mul_of_nonneg_right ih (hpos _).1.le
        _ = cheb d (j + 1) * cheb d 6 * cheb d j := by ring
  have hrat := hratio m (by omega)
  set t := cheb d m with ht
  set s := cheb d (m + 1) with hs
  have htpos : 0 < t := (hpos m).1
  rw [e5, e6] at hrat
  have h45 : 9 / 2 ≤ d ^ 2 := by
    by_contra hlt
    rw [not_le] at hlt
    have hq : 0 < d ^ 4 - 5 * d ^ 2 + 5 := by nlinarith
    have hM : 0 < d ^ 4 - 4 * d ^ 2 + 3 := by nlinarith
    have h1 : d ^ 2 * t * (d ^ 2 - 3) ≤ (d * s - t) * (d ^ 4 - 5 * d ^ 2 + 5) := by
      have hdu : d * u = (d ^ 2 - 2) * (d * s - t) - d ^ 2 * t := by
        linear_combination d * hu + (d ^ 2 - 2) * hp'
      have h := mul_le_mul_of_nonneg_left hup hd.le
      rw [hp', ← mul_assoc, hdu] at h
      linear_combination h
    have h2 : (d * s - t) * (d ^ 4 - 4 * d ^ 2 + 3) ≤
        t * ((d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1) - (d ^ 4 - 4 * d ^ 2 + 3)) := by
      linear_combination hrat
    have h3 := (mul_le_mul_of_nonneg_right h1 hM.le).trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right h2 hq.le))
    obtain ⟨e, he⟩ : ∃ e, d ^ 2 = 4 + e := ⟨d ^ 2 - 4, by ring⟩
    have he0 : 0 < e := by linarith
    have he2 : e ^ 2 ≤ e / 2 := by nlinarith only [he0, hlt, he]
    have he3 : e ^ 3 ≤ e / 4 := by nlinarith only [he0, hlt, he, he2]
    have he4 : e ^ 4 ≤ e / 8 := by nlinarith only [he0, hlt, he, he3]
    have he5 : e ^ 5 ≤ e / 16 := by nlinarith only [he0, hlt, he, he4]
    have hg : 0 < 8 + 9 * e - 13 * e ^ 2 - 20 * e ^ 3 - 8 * e ^ 4 - e ^ 5 := by linarith
    simp only [show d ^ 4 = (d ^ 2) ^ 2 by ring, show d ^ 6 = (d ^ 2) ^ 3 by ring, he] at h3
    nlinarith only [h3, mul_pos htpos hg]
  have h212 : 53 / 25 ≤ d := by nlinarith
  have hthree : ∀ k, 4 * cheb d k ≤ 3 * cheb d (k + 1) := by
    intro k
    induction k with
    | zero => rw [cheb_zero, cheb_one]; linarith
    | succ k ih =>
      rw [cheb_add_two]
      nlinarith [(hpos k).1, (hpos k).2, mul_le_mul_of_nonneg_right h212
        ((hpos (k + 1)).1.le)]
  have hs6 : 127 / 8 ≤ s := by
    refine le_trans ?_ (hmono hn)
    rw [e6]
    obtain ⟨e, he, he0⟩ : ∃ e, d ^ 2 = 9 / 2 + e ∧ 0 ≤ e := ⟨d ^ 2 - 9 / 2, by ring, by linarith⟩
    rw [show d ^ 6 = (d ^ 2) ^ 3 by ring, show d ^ 4 = (d ^ 2) ^ 2 by ring, he]
    nlinarith only [he0, pow_nonneg he0 2, pow_nonneg he0 3]
  have hD1 : D ≤ 1 := le_of_sq_le_sq (by rwa [one_pow]) one_pos.le
  have hux : u ≤ d ^ 2 := hD ▸ mul_le_of_le_one_right (sq_nonneg d) hD1
  have hp10 : 16 / 25 * s ≤ p' := by
    have h1 := hthree m
    rw [← ht, ← hs] at h1
    nlinarith [mul_le_mul_of_nonneg_right h212 (show (0 : ℝ) ≤ s by linarith)]
  rcases le_or_gt (d ^ 2) 5 with h | h
  · nlinarith only [hup, hux, hp10, hs6, h, h4]
  · have hs7 : 29 ≤ s := by
      refine le_trans ?_ (hmono hn)
      rw [e6]
      nlinarith only [h, mul_pos (sub_pos.2 h) (show (0 : ℝ) < d ^ 4 + 6 by positivity)]
    nlinarith only [hup, hux, hp10, hs7, h, h5]

/-- The bounds for the weed C at `n = 4`: with `k` the value of `X³ - 7 X² + 12 X - 5` at
`X = d ^ 2` the weight above `F₁` is `(X - 3) k`, and `0 ≤ k ≤ 1`, `X ≤ 474 / 100`. -/
theorem weedC_bounds_of_four {d p' u D w : ℝ} (hd : 0 < d) (h4 : 4 < d ^ 2)
    (hp' : d * p' = d * cheb d 4 - cheb d 3) (hu : u = (d ^ 2 - 2) * p' - d * cheb d 3)
    (hD : d ^ 2 * D = u) (htpo : D ^ 2 ≤ 1) (hw0 : 0 ≤ w) (hw : w = u * (d ^ 2 - 3) - p') :
    ∃ k, u = k + (d ^ 2 - 1) ∧ p' = (d ^ 2 - 1) * (d ^ 2 - 3) ∧ w = (d ^ 2 - 3) * k ∧ 0 ≤ k ∧
      k ≤ 1 ∧ d ^ 2 ≤ 474 / 100 := by
  have c3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, cheb_two, cheb_one]; ring
  have c4 : cheb d 4 = d ^ 4 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, c3, cheb_two]; ring
  rw [c3, c4] at hp'
  rw [c3] at hu
  have hp : p' = (d ^ 2 - 1) * (d ^ 2 - 3) :=
    mul_left_cancel₀ hd.ne' (by linear_combination hp')
  refine ⟨d ^ 6 - 7 * d ^ 4 + 12 * d ^ 2 - 5, by rw [hu, hp]; ring, hp, by rw [hw, hu, hp]; ring,
    ?_, ?_, ?_⟩
  · rw [hw, hu, hp] at hw0
    by_contra hneg
    nlinarith only [hw0, mul_neg_of_pos_of_neg (sub_pos.2 (show (3 : ℝ) < d ^ 2 by linarith))
      (not_le.1 hneg)]
  all_goals
    have hD1 : D ≤ 1 := le_of_sq_le_sq (by rwa [one_pow]) one_pos.le
    have huX : u ≤ d ^ 2 := hD ▸ mul_le_of_le_one_right (sq_nonneg d) hD1
    rw [hu, hp] at huX
  · linear_combination huX
  · by_contra hlt
    rw [not_le] at hlt
    have h6 : 0 < d ^ 4 - 6 * d ^ 2 + 6 := by nlinarith only [hlt]
    nlinarith only [huX, mul_pos (show (0 : ℝ) < d ^ 2 - 1 by linarith) h6]

/-- A weight above between `0` and `2` is that of a single vertex joined by one edge. -/
theorem exists_eq_up_of_lt_two {V : Type*} {G : WGraph V} {d : ℝ} (h : G.IsGraded d) {x : V}
    (h0 : 0 < G.up x) (h2 : G.up x < 2) :
    1 ≤ G.up x ∧ ∃ y, G.depth y = G.depth x + 1 ∧ G.adj x y = 1 ∧ G.wt y = G.up x := by
  classical
  refine ⟨(h.up_eq_zero_or_one_le x).resolve_left h0.ne', ?_⟩
  obtain ⟨y, hy, hxy⟩ : ∃ y, G.depth y = G.depth x + 1 ∧ G.adj x y ≠ 0 := by
    by_contra hno
    push Not at hno
    exact h0.ne' ((h.up_eq_zero_iff x).2 hno)
  have hy1 := h.one_le_wt y
  have hle : (G.adj x y : ℝ) * G.wt y ≤ G.up x :=
    Finset.single_le_sum (f := fun z => (G.adj x z : ℝ) * G.wt z)
      (fun z _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos z).le) (h.mem_level.2 hy)
  have hone : G.adj x y = 1 := by
    by_contra hne
    have h22 : (2 : ℝ) ≤ G.adj x y := by exact_mod_cast (by omega : 2 ≤ G.adj x y)
    nlinarith
  refine ⟨y, hy, hone, ?_⟩
  rw [WGraph.up, Finset.sum_eq_single_of_mem y (h.mem_level.2 hy), hone, Nat.cast_one, one_mul]
  intro z hz hzy
  by_contra hne
  have hxz : G.adj x z ≠ 0 := fun h' => hne (by rw [h', Nat.cast_zero, zero_mul])
  have hsum := h.sum_le_up x {y, z} fun a ha => by
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact ⟨hy, hxy⟩
    · rw [Finset.mem_singleton.1 ha]
      exact ⟨h.mem_level.1 hz, hxz⟩
  rw [Finset.sum_pair (Ne.symm hzy)] at hsum
  linarith [h.one_le_wt z]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **No translate of the weed C with squared modulus in `(4, 21 / 4]`.** The lattice has the graph
without a univalent branch, duality matches the depths `2 j + 1` and `2 j + 3` of the two graphs
in the order given and exchanges `X₂`, `X₃`. -/
theorem not_weedC_of_levels_of_lt (L : LambdaLattice 𝔄) (hst : L.IsStandard)
    (h4 : 4 < L.modulus ^ 2) (h5 : L.modulus ^ 2 ≤ 21 / 4) {j : ℕ} (hj : 2 ≤ j)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (2 * j) c) (hc' : L.dual.wgraph.IsChainOf (2 * j) c')
    {P Q A B X₁ X₂ X₃ E₁ E₂ : L.PrincipalVertex}
    {P' Q' A' B' U F₁ F₂ : L.dual.PrincipalVertex}
    (h₀ : IsLevelList L.wgraph (2 * j) [P, Q]) (h₁ : IsLevelList L.wgraph (2 * j + 1) [B, A])
    (h₂ : IsLevelList L.wgraph (2 * j + 2) [X₁, X₂, X₃])
    (h₃ : IsLevelList L.wgraph (2 * j + 3) [E₁, E₂])
    (h₀' : IsLevelList L.dual.wgraph (2 * j) [P', Q'])
    (h₁' : IsLevelList L.dual.wgraph (2 * j + 1) [B', A'])
    (h₂' : IsLevelList L.dual.wgraph (2 * j + 2) [U])
    (h₃' : IsLevelList L.dual.wgraph (2 * j + 3) [F₁, F₂])
    (r₀ : [P, Q].map (levelRow L.wgraph [c (2 * j - 1)]) = [[1], [1]])
    (r₁ : [B, A].map (levelRow L.wgraph [P, Q]) = [[1, 0], [0, 1]])
    (r₂ : [X₁, X₂, X₃].map (levelRow L.wgraph [B, A]) = [[1, 0], [0, 1], [1, 0]])
    (r₃ : [E₁, E₂].map (levelRow L.wgraph [X₁, X₂, X₃]) = [[1, 0, 0], [0, 1, 0]])
    (r₀' : [P', Q'].map (levelRow L.dual.wgraph [c' (2 * j - 1)]) = [[1], [1]])
    (r₁' : [B', A'].map (levelRow L.dual.wgraph [P', Q']) = [[1, 0], [1, 0]])
    (r₂' : [U].map (levelRow L.dual.wgraph [B', A']) = [[1, 0]])
    (r₃' : [F₁, F₂].map (levelRow L.dual.wgraph [U]) = [[1], [1]])
    (hA : L.dual.wgraph.wt A' = L.wgraph.wt A) (hB : L.dual.wgraph.wt B' = L.wgraph.wt B)
    (hX : L.wgraph.wt X₃ = L.wgraph.wt X₂) (hE₁ : L.dual.wgraph.wt F₁ = L.wgraph.wt E₁)
    (hE₂ : L.dual.wgraph.wt F₂ = L.wgraph.wt E₂) : False := by
  classical
  have hst' := L.dual_isStandard hst
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph hst'
    rwa [L.dual_modulus] at this
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have e1 : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
  rw [e1] at r₀ r₀'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at r₀ r₁ r₂ r₃ r₀' r₁' r₂' r₃'
  have hPQ : P ≠ Q := by simpa using h₀.1
  have hPQ' : P' ≠ Q' := by simpa using h₀'.1
  have hlev : ∀ w, L.wgraph.depth w = 2 * (i + 1) ↔ w = P ∨ w = Q := fun w => by simp [← h₀.2]
  have hlev' : ∀ w, L.dual.wgraph.depth w = 2 * (i + 1) ↔ w = Q' ∨ w = P' := fun w => by
    rw [or_comm]
    simp [← h₀'.2]
  have hb : IsLevelList L.wgraph (2 * i + 1) [c (2 * i + 1)] :=
    ⟨List.nodup_singleton _, fun v => by
      rw [List.mem_singleton]
      exact ⟨fun hv => hv ▸ (hc.1 (2 * i + 1) (by omega)).1,
        fun hv => (hc.1 (2 * i + 1) (by omega)).2 v hv⟩⟩
  have hb' : IsLevelList L.dual.wgraph (2 * i + 1) [c' (2 * i + 1)] :=
    ⟨List.nodup_singleton _, fun v => by
      rw [List.mem_singleton]
      exact ⟨fun hv => hv ▸ (hc'.1 (2 * i + 1) (by omega)).1,
        fun hv => (hc'.1 (2 * i + 1) (by omega)).2 v hv⟩⟩
  have hQ := sum_map_add_sum_map_eq hG hb (above := [B, A]) h₁ (w := Q)
    ((hlev Q).2 (Or.inr rfl))
  have hP' := sum_map_add_sum_map_eq hG' hb' (above := [B', A']) h₁' (w := P')
    ((hlev' P').2 (Or.inr rfl))
  have hQ' := sum_map_add_sum_map_eq hG' hb' (above := [B', A']) h₁' (w := Q')
    ((hlev' Q').2 (Or.inl rfl))
  have hB' := sum_map_add_sum_map_eq hG' h₀' h₂' (w := B') ((h₁'.2 B').1 (by simp))
  have hA' := sum_map_add_sum_map_eq hG' h₀' h₂' (w := A') ((h₁'.2 A').1 (by simp))
  have hU := sum_map_add_sum_map_eq hG' h₁' (above := [F₁, F₂]) h₃' (w := U)
    ((h₂'.2 U).1 (by simp))
  have hX₁ := sum_map_add_sum_map_eq hG h₁ (above := [E₁, E₂]) h₃ (w := X₁)
    ((h₂.2 X₁).1 (by simp))
  have hX₂ := sum_map_add_sum_map_eq hG h₁ (above := [E₁, E₂]) h₃ (w := X₂)
    ((h₂.2 X₂).1 (by simp))
  have hX₃ := sum_map_add_sum_map_eq hG h₁ (above := [E₁, E₂]) h₃ (w := X₃)
    ((h₂.2 X₃).1 (by simp))
  have hupF₁ := sum_map_add_up_eq hG' h₂' (w := F₁) ((h₃'.2 F₁).1 (by simp))
  have hupF₂ := sum_map_add_up_eq hG' h₂' (w := F₂) ((h₃'.2 F₂).1 (by simp))
  have hupE₁ := sum_map_add_up_eq hG h₂ (w := E₁) ((h₃.2 E₁).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r₀, r₁, r₂, r₃, r₀', r₁',
    r₂', r₃', hA, hB, hE₁, hE₂, hX, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add,
    add_zero]
    at hQ hP' hQ' hB' hA' hU hX₁ hX₂ hX₃ hupF₁ hupF₂ hupE₁
  rw [hG.wt_chain_eq_cheb hc (2 * i + 1) (by omega)] at hQ
  rw [hG'.wt_chain_eq_cheb hc' (2 * i + 1) (by omega)] at hP' hQ'
  have hsum := wt_add_wt_eq_cheb hG (by omega) hc hPQ hlev (by rw [e1]; exact r₀.1)
    (by rw [e1]; exact r₀.2)
  have hsum' := wt_add_wt_eq_cheb hG' (by omega) hc' hPQ'.symm hlev' (by rw [e1]; exact r₀'.2)
    (by rw [e1]; exact r₀'.1)
  have htpo := sq_wt_sub_wt_le_one_of_univalent L hst (by omega) hc hc' hPQ hlev
    (by rw [e1]; exact r₀.1) (by rw [e1]; exact r₀.2) hPQ'.symm hlev' (by rw [e1]; exact r₀'.2)
    (by rw [e1]; exact r₀'.1) fun y hy => by
      rcases List.mem_pair.1 ((h₁'.2 y).2 hy) with rfl | rfl
      · exact r₁'.1.2
      · exact r₁'.2.2
  obtain ⟨hp', hu, hD, he₂, he₁, hx₁⟩ := weedC_values hsum (by rw [add_comm]; exact hsum')
    hQ'.symm hA'.symm (by linear_combination -hP') hB'.symm hQ.symm hX₃.symm hX₂.symm
    (by linear_combination -hU) hX₁.symm
  set d := L.modulus
  set p' := L.dual.wgraph.wt P'
  set u := L.dual.wgraph.wt U
  set D := L.wgraph.wt P - L.wgraph.wt Q
  have hd : 0 < d := L.modulus_pos
  have hupnn := hG'.up_nonneg F₁
  have hw : L.dual.wgraph.up F₁ = u * (d ^ 2 - 3) - p' := by linear_combination hupF₁ + he₁
  rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | hi
  swap
  · exact not_weedC_of_six_le hd h4 h5 (n := 2 * (i + 1)) (by omega) (by rwa [e1])
      (by rwa [e1]) hD htpo (by linarith)
  -- `n = 4`
  norm_num at hp' hu
  obtain ⟨k, huk, hp, hwk, hk0, hk1, hXu⟩ := weedC_bounds_of_four hd h4 hp' hu hD htpo
    (by linarith) hw
  rcases eq_or_lt_of_le hk0 with hk' | hk'
  · -- nothing above `F₁`: then `E₁` has a weight above in `(0, 1)`
    have hg : d ^ 2 * L.wgraph.up E₁ = d ^ 2 - 1 := by
      linear_combination d ^ 2 * hupE₁ + d ^ 2 * he₁ - hx₁ + d ^ 2 * (-hp) +
        (d ^ 4 - 3 * d ^ 2 + 1) * (huk - hk')
    rcases hG.up_eq_zero_or_one_le E₁ with h0 | h1
    · rw [h0, mul_zero] at hg
      linarith
    · nlinarith only [hg, mul_le_mul_of_nonneg_left h1 (sq_nonneg d)]
  have hwpos : 0 < L.dual.wgraph.up F₁ := by rw [hwk]; exact mul_pos (by linarith) hk'
  have hwle : L.dual.wgraph.up F₁ ≤ d ^ 2 - 3 := by
    rw [hwk]
    exact mul_le_of_le_one_right (by linarith) hk1
  obtain ⟨hw1, y, hy, hFy, hywt⟩ := exists_eq_up_of_lt_two hG' hwpos
    (by linarith only [hwle, hXu])
  have hF₁d : L.dual.wgraph.depth F₁ = 7 := by
    rw [(h₃'.2 F₁).1 (by simp)]
  rw [hF₁d] at hy
  have hd5 : d < 23 / 10 := by nlinarith only [h5, hd]
  have h2 : 2 < d := by nlinarith only [h4, hd]
  have hs2 : (7 : ℝ) / 5 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  rcases wt_eq_one_or_sqrt_two_le hst' y with hy1 | hy2
  · -- a weight one next to a weight that is not `d`
    have hadj := (wt_eq_modulus_of_adj_of_wt_eq_one hst' (by rw [L.dual_modulus]; exact h2)
      (by rw [L.dual_modulus]; linarith only [hd5, hs2]) hy1 (u := F₁)
      (by rw [hG'.adj_comm, hFy]; exact one_ne_zero)).2
    rw [L.dual_modulus, hE₁] at hadj
    rw [hywt] at hy1
    rw [hadj] at hupF₁
    exact hk'.ne (by linear_combination -hupF₁ + hy1 + huk)
  -- the weight above `y` is in `(0, 1)`
  have hF₂up : L.dual.wgraph.up F₂ = 0 := by linear_combination hupF₂ + he₂
  have hye : L.dual.wgraph.up y + L.wgraph.wt E₁ = d * L.dual.wgraph.wt y := by
    have h := hG'.up_add_sum_level (k := 7) hy
    rw [Finset.sum_eq_single_of_mem F₁ (hG'.mem_level.2 hF₁d), hG'.adj_comm y F₁, hFy,
      Nat.cast_one, one_mul, hE₁] at h
    · exact h
    · intro z hz hne
      have hz' := (h₃'.2 z).2 (by rw [hG'.mem_level.1 hz])
      rcases List.mem_pair.1 hz' with hz1 | hz2
      · exact absurd hz1 hne
      · rw [hz2, hG'.adj_comm, (hG'.up_eq_zero_iff F₂).1 hF₂up y
          (by rw [hy, (h₃'.2 F₂).1 (by simp)]), Nat.cast_zero, zero_mul]
  rw [hywt] at hye hy2
  have hyy : d * L.dual.wgraph.up y = (d ^ 2 - 1) * L.dual.wgraph.up F₁ - u := by
    linear_combination d * hye + hupF₁
  have hupb : d * L.dual.wgraph.up y < d := by
    rw [hyy, huk, hwk]
    nlinarith only [h4, h2, hXu, mul_le_mul_of_nonneg_right hk1
      (show (0 : ℝ) ≤ (d ^ 2 - 1) * (d ^ 2 - 3) - 1 by nlinarith only [h4])]
  rcases hG'.up_eq_zero_or_one_le y with h0 | h1
  · rw [h0, mul_zero] at hyy
    nlinarith only [hyy, h4, huk, hk1,
      mul_le_mul_of_nonneg_left (hs2.trans hy2) (show (0 : ℝ) ≤ d ^ 2 - 1 by linarith)]
  · nlinarith only [hupb, mul_le_mul_of_nonneg_left h1 hd.le]

end SmallIndexSubfactors
