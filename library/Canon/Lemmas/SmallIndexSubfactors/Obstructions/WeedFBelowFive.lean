import Canon.Lemmas.SmallIndexSubfactors.Obstructions.TriplePointInequality
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.WeedFArithmetic
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.WeedGraphs
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.SmallWeights

/-!
# The weed F at indices above four up to `21 / 4`

Both graphs cannot be a translate of the weed F cut off at depth `n + 3` (the truncation W10.7 of
AMP p. 80) over chains up to the branch depth `n` when the modulus squared is in `(4, 5)`: the
weights are those of `Obstructions/WeedFArithmetic`, and for `n = 4, 6` the single path above
`V₃` carries an impossible weight. The same holds with modulus squared in `(5, 21 / 4]` for
`n ≥ 6`; the case `n = 4` above five is not treated.

## Main results

* `SmallIndexSubfactors.exists_tail_step`: one step along a path above a light vertex.
* `SmallIndexSubfactors.not_weedF_of_levels_of_le`: no translate of F with `4 < d ^ 2 < 5`, none
  with `n ≥ 6` and `5 < d ^ 2 ≤ 21 / 4`.
-/

open GapArithmetic Subfactor.Gap SmallIndexSubfactors.Enumeration Real

namespace SmallIndexSubfactors

section Graded

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- If `d` times the weight above `v` is below twice the weight of `v`, that weight above is the
weight of a single vertex joined to `v` by one edge. -/
theorem exists_single_up (h : G.IsGraded d) (hd : 0 < d) {v : V} (h0 : 0 < G.up v)
    (hlt : d * G.up v < 2 * G.wt v) :
    ∃ x, G.depth x = G.depth v + 1 ∧ G.adj v x = 1 ∧ G.wt x = G.up v ∧
      ∀ y, G.depth y = G.depth v + 1 → G.adj v y ≠ 0 → y = x := by
  classical
  obtain ⟨x, hx, hvx⟩ : ∃ x, G.depth x = G.depth v + 1 ∧ G.adj v x ≠ 0 := by
    by_contra hno
    push Not at hno
    exact h0.ne' ((h.up_eq_zero_iff v).2 hno)
  have huniq : ∀ y, G.depth y = G.depth v + 1 → G.adj v y ≠ 0 → y = x := by
    intro y hy hvy
    by_contra hne
    have hsum := h.sum_le_up v {x, y} fun a ha => by
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact ⟨hx, hvx⟩
      · rw [Finset.mem_singleton.1 ha]
        exact ⟨hy, hvy⟩
    rw [Finset.sum_pair (Ne.symm hne)] at hsum
    nlinarith [(wt_le_up_and_wt_le_mul h hx hvx).2, (wt_le_up_and_wt_le_mul h hy hvy).2]
  have hup : G.up v = (G.adj v x : ℝ) * G.wt x := by
    rw [WGraph.up]
    refine Finset.sum_eq_single_of_mem x (h.mem_level.2 hx) fun y hy hne => ?_
    rw [not_ne_iff.1 (mt (huniq y (h.mem_level.1 hy)) hne), Nat.cast_zero, zero_mul]
  have hone : G.adj v x = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ G.adj v x := by exact_mod_cast (by omega : 2 ≤ G.adj v x)
    nlinarith [(wt_le_up_and_wt_le_mul h hx hvx).2, h.wt_pos x,
      mul_nonneg (sub_nonneg.2 h2) (h.wt_pos x).le]
  exact ⟨x, hx, hone, by rw [hup, hone, Nat.cast_one, one_mul], huniq⟩

/-- **One step along a path.** In the situation of `exists_single_up`, if the other vertices at
the depth of `v` are too heavy to be below the vertex `x` above `v`, then `v` is all that is
below `x`, and the other vertices at the depth of `x` are bounded below. -/
theorem exists_tail_step (h : G.IsGraded d) (hd : 0 < d) {v : V} (h0 : 0 < G.up v)
    (hlt : d * G.up v < 2 * G.wt v) {M : ℝ} (hM : d * G.up v - G.wt v < M)
    (hother : ∀ u, G.depth u = G.depth v → u ≠ v → M ≤ G.wt u) :
    ∃ x, G.depth x = G.depth v + 1 ∧ G.wt x = G.up v ∧ G.up x = d * G.up v - G.wt v ∧
      ∀ y, G.depth y = G.depth x → y ≠ x → M ≤ d * G.wt y := by
  classical
  obtain ⟨x, hx, hone, hwx, huniq⟩ := exists_single_up h hd h0 hlt
  refine ⟨x, hx, hwx, ?_, fun y hy hne => ?_⟩
  · have heq := h.up_add_sum_level hx
    rw [hwx] at heq
    have hzero : ∀ u ∈ G.level (G.depth v), u ≠ v → G.adj x u = 0 := by
      intro u hu hne
      by_contra hxu
      have h2 : (G.adj x v : ℝ) * G.wt v + (G.adj x u : ℝ) * G.wt u ≤
          ∑ z ∈ G.level (G.depth v), (G.adj x z : ℝ) * G.wt z := by
        rw [← Finset.sum_pair (f := fun z => (G.adj x z : ℝ) * G.wt z) (Ne.symm hne)]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
          fun z _ _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos z).le
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact h.mem_level.2 rfl
        · rwa [Finset.mem_singleton.1 hz]
      rw [h.adj_comm x v, hone, Nat.cast_one, one_mul] at h2
      have h3 : G.wt u ≤ (G.adj x u : ℝ) * G.wt u := le_mul_of_one_le_left (h.wt_pos u).le
        (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hxu)
      linarith [hother u (h.mem_level.1 hu) hne, h.up_nonneg x]
    rw [Finset.sum_eq_single_of_mem v (h.mem_level.2 rfl) fun u hu hne => by
      rw [hzero u hu hne, Nat.cast_zero, zero_mul], h.adj_comm x v, hone, Nat.cast_one,
      one_mul] at heq
    linarith
  · obtain ⟨u, hu, huy⟩ := h.exists_parent y (by omega)
    have hne' : u ≠ v := fun huv => hne (huniq y (by omega) (huv ▸ huy))
    exact (hother u (by omega) hne').trans (wt_le_up_and_wt_le_mul h hu.symm huy).2

end Graded

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- In a standard λ-lattice no weight lies in `(37 / 20, 1873 / 1000)`, between `2 cos (π / 8)`
and `2 cos (π / 9)`. -/
theorem false_of_wt_mem_gap {L : LambdaLattice 𝔄} (hst : L.IsStandard) {v : L.PrincipalVertex}
    (hlo : 37 / 20 < L.wgraph.wt v) (hhi : L.wgraph.wt v < 1873 / 1000) : False := by
  obtain ⟨k, hk, hw⟩ := exists_wt_eq_two_cos hst v (by linarith)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rcases le_or_gt k 8 with h8 | h8
  · have hle : π / 8 ≤ π / k :=
      div_le_div_of_nonneg_left pi_pos.le hk0 (by exact_mod_cast h8)
    have := cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (div_le_self pi_pos.le (by exact_mod_cast (by omega : 1 ≤ k))) hle
    rw [cos_pi_div_eight] at this
    have h2 : √2 ≤ 142 / 100 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h3 : √(2 + √2) ≤ 37 / 20 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    linarith
  · have h9 : 3 * (π / k) ≤ π / 3 := by
      rw [show 3 * (π / k) = 3 * π / k by ring, div_le_div_iff₀ hk0 (by norm_num)]
      nlinarith [pi_pos, show (9 : ℝ) ≤ k by exact_mod_cast h8]
    have := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) h9
    rw [cos_pi_div_three, cos_three_mul] at this
    set c := cos (π / k)
    have hc1 : c < 1873 / 2000 := by linarith
    have hc0 : 37 / 40 < c := by linarith
    nlinarith [mul_pos (sub_pos.2 hc1) (show (0 : ℝ) <
      4 * (c ^ 2 + c * (1873 / 2000) + (1873 / 2000) ^ 2) - 3 by nlinarith)]

/-- **No translate of the weed F with squared modulus in `(4, 5)`, none to a depth `2 j ≥ 6` with
squared modulus in `(5, 21 / 4]`.** The translate is given by the rows of its edge numbers up to
the depth `2 j + 3`, three equalities of weights and four numbers of twisted edges; nothing
is assumed above that depth. -/
theorem not_weedF_of_levels_of_le (L : LambdaLattice 𝔄) (hst : L.IsStandard)
    (h4 : 4 < L.modulus ^ 2)
    {j : ℕ} (hj : 2 ≤ j)
    (hX : L.modulus ^ 2 < 5 ∨ 5 < L.modulus ^ 2 ∧ L.modulus ^ 2 ≤ 21 / 4 ∧ 3 ≤ j)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (2 * j) c) (hc' : L.dual.wgraph.IsChainOf (2 * j) c')
    {P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃ : L.PrincipalVertex}
    {P' Q' B₁ B₂ X₁ X₂ Y₁ Y₂ Y₃ : L.dual.PrincipalVertex}
    (h₀ : IsLevelList L.wgraph (2 * j) [P, Q]) (h₁ : IsLevelList L.wgraph (2 * j + 1) [A₁, A₂])
    (h₂ : IsLevelList L.wgraph (2 * j + 2) [U₁, U₂, U₃, U₄])
    (h₃ : IsLevelList L.wgraph (2 * j + 3) [V₁, V₂, V₃])
    (h₀' : IsLevelList L.dual.wgraph (2 * j) [P', Q'])
    (h₁' : IsLevelList L.dual.wgraph (2 * j + 1) [B₁, B₂])
    (h₂' : IsLevelList L.dual.wgraph (2 * j + 2) [X₁, X₂])
    (h₃' : IsLevelList L.dual.wgraph (2 * j + 3) [Y₁, Y₂, Y₃])
    (r₀ : [P, Q].map (levelRow L.wgraph [c (2 * j - 1)]) = [[1], [1]])
    (r₁ : [A₁, A₂].map (levelRow L.wgraph [P, Q]) = [[1, 0], [0, 1]])
    (r₂ : [U₁, U₂, U₃, U₄].map (levelRow L.wgraph [A₁, A₂]) = [[1, 0], [1, 0], [0, 1], [0, 1]])
    (r₃ : [V₁, V₂, V₃].map (levelRow L.wgraph [U₁, U₂, U₃, U₄]) =
      [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    (r₀' : [P', Q'].map (levelRow L.dual.wgraph [c' (2 * j - 1)]) = [[1], [1]])
    (r₁' : [B₁, B₂].map (levelRow L.dual.wgraph [P', Q']) = [[1, 0], [1, 0]])
    (r₂' : [X₁, X₂].map (levelRow L.dual.wgraph [B₁, B₂]) = [[1, 0], [0, 1]])
    (r₃' : [Y₁, Y₂, Y₃].map (levelRow L.dual.wgraph [X₁, X₂]) = [[0, 1], [1, 0], [0, 1]])
    (hA : L.dual.wgraph.wt B₂ = L.wgraph.wt A₂) (hU : L.wgraph.wt U₃ = L.wgraph.wt U₂)
    (hY : L.dual.wgraph.wt Y₃ = L.wgraph.wt V₃) (tPA : twistedAdj L P' A₁ = 1)
    (tBP : twistedAdj L B₂ P = 0) (tB₁ : twistedAdj L B₂ U₁ = 0)
    (tB₂ : twistedAdj L B₂ U₂ ≠ 0) : False := by
  classical
  have hG := L.isGraded_wgraph hst
  have hG' := L.dual.isGraded_wgraph (L.dual_isStandard hst)
  rw [L.dual_modulus] at hG'
  have hone := weedF_oneByOne L hj hc h₀ h₁ h₂ h₀' h₁' r₁ r₂ r₁' tPA tBP tB₁ tB₂
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have e1 : 2 * (i + 2) - 1 = 2 * i + 3 := by omega
  rw [e1] at r₀ r₀'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at r₀ r₁ r₂ r₃ r₀' r₁' r₂' r₃'
  have hPQ : P ≠ Q := by simpa using h₀.1
  have hPQ' : Q' ≠ P' := by
    have := h₀'.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_self, and_true] at this
    exact Ne.symm this
  have hlev : ∀ w, L.wgraph.depth w = 2 * (i + 2) ↔ w = P ∨ w = Q := fun w => by
    simp [← h₀.2]
  have hlev' : ∀ w, L.dual.wgraph.depth w = 2 * (i + 2) ↔ w = Q' ∨ w = P' := fun w => by
    rw [or_comm]
    simp [← h₀'.2]
  have h₁i : IsLevelList L.wgraph (2 * i + 3 + 2) [A₁, A₂] := by
    rwa [show 2 * i + 3 + 2 = 2 * (i + 2) + 1 by omega]
  have hP := sum_map_add_sum_map_eq hG (isLevelList_chain hc (by omega)) h₁i (w := P)
    ((hlev P).2 (Or.inl rfl))
  have hQ := sum_map_add_sum_map_eq hG (isLevelList_chain hc (by omega)) h₁i (w := Q)
    ((hlev Q).2 (Or.inr rfl))
  have hA₁ := sum_map_add_sum_map_eq hG h₀ h₂ (w := A₁) ((h₁.2 A₁).1 (by simp))
  have hA₂ := sum_map_add_sum_map_eq hG h₀ h₂ (w := A₂) ((h₁.2 A₂).1 (by simp))
  have hU₁ := sum_map_add_sum_map_eq hG h₁ h₃ (w := U₁) ((h₂.2 U₁).1 (by simp))
  have hU₂ := sum_map_add_sum_map_eq hG h₁ h₃ (w := U₂) ((h₂.2 U₂).1 (by simp))
  have hU₃ := sum_map_add_sum_map_eq hG h₁ h₃ (w := U₃) ((h₂.2 U₃).1 (by simp))
  have hU₄ := sum_map_add_sum_map_eq hG h₁ h₃ (w := U₄) ((h₂.2 U₄).1 (by simp))
  have hB₂ := sum_map_add_sum_map_eq hG' h₀' h₂' (w := B₂) ((h₁'.2 B₂).1 (by simp))
  have hV₃ := sum_map_add_up_eq hG h₂ (w := V₃) ((h₃.2 V₃).1 (by simp))
  have hY₃ := sum_map_add_up_eq hG' h₂' (w := Y₃) ((h₃'.2 Y₃).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r₀, r₁, r₂, r₃, r₁',
    r₂', r₃', hA, hY, hU, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at hP hQ hA₁ hA₂ hU₁ hU₂ hU₃ hU₄ hB₂ hV₃ hY₃
  have huni : ∀ y, L.dual.wgraph.depth y = 2 * (i + 2) + 1 → L.dual.wgraph.adj Q' y = 0 := by
    intro y hy
    rcases List.mem_pair.1 ((h₁'.2 y).2 hy) with rfl | rfl
    · exact r₁'.1.2
    · exact r₁'.2.2
  have hq' := (modulus_mul_wt_of_isLeaf hG' hc' (by omega) ((hlev' Q').2 (Or.inl rfl))
    (by rw [e1]; exact r₀'.2) huni).trans (hG'.wt_chain_eq_cheb hc' _ (by omega))
  have htpo := sq_wt_sub_wt_le_one_of_univalent L hst (by omega) hc hc' hPQ hlev
    (by rw [e1]; exact r₀.1) (by rw [e1]; exact r₀.2) hPQ' hlev' (by rw [e1]; exact r₀'.2)
    (by rw [e1]; exact r₀'.1) huni
  have hsum := wt_add_wt_eq_cheb hG (by omega) hc hPQ hlev (by rw [e1]; exact r₀.1)
    (by rw [e1]; exact r₀.2)
  have hsum' := wt_add_wt_eq_cheb hG' (by omega) hc' hPQ' hlev' (by rw [e1]; exact r₀'.2)
    (by rw [e1]; exact r₀'.1)
  rw [hG.wt_chain_eq_cheb hc (2 * i + 3) (by omega)] at hP hQ
  rw [e1] at hq'
  rw [hA] at hone
  set d := L.modulus with hdm
  have hd : 0 < d := L.modulus_pos
  have hτ : cheb d (2 * i + 3) = d * (cheb d (2 * i + 3) / d) :=
    (mul_div_cancel₀ _ hd.ne').symm
  have hP'eq : L.dual.wgraph.wt P' = cheb d (2 * (i + 2)) - cheb d (2 * i + 3) / d := by
    rw [← hsum', ← hq', mul_div_cancel_left₀ _ hd.ne']
    ring
  obtain ⟨ha₁, ha₂, hQr, hu₂, hv₁, hv₂, hdv, he, hw⟩ := weedF_values hd
    (u₂ := L.wgraph.wt U₂) (u₄ := L.wgraph.wt U₄) (v₁ := L.wgraph.wt V₁)
    (v₂ := L.wgraph.wt V₂) (v₃ := L.wgraph.wt V₃) (e := L.dual.wgraph.up Y₃)
    (w := L.wgraph.up V₃) (a₁ := L.wgraph.wt A₁) (a₂ := L.wgraph.wt A₂) hsum hP'eq
    (by linear_combination -hP + hτ) (by linear_combination -hQ + hτ)
    hU₁.symm (by linear_combination -hA₁) (by linear_combination -hA₂) hB₂.symm
    (by linear_combination -hU₂) (by linear_combination -hU₃) (by linear_combination -hU₄)
    (by linear_combination -hY₃) (by linear_combination -hV₃)
  set τ := cheb d (2 * i + 3) / d
  set r := L.wgraph.wt P - τ
  set qr := L.wgraph.wt Q - τ
  set R := L.dual.wgraph.wt P'
  rw [hu₂, ha₁, ha₂] at hone
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  rotate_left 2
  · obtain ⟨l, rfl⟩ : ∃ l, i = l + 2 := ⟨i - 2, by omega⟩
    have eT : cheb d (2 * l + 7) / d = τ := by
      change _ = cheb d (2 * (l + 2) + 3) / d
      rw [show 2 * (l + 2) + 3 = 2 * l + 7 by ring]
    refine false_of_weedF_eight_le hd h4
      (by rcases hX with h | h <;> linarith) (i := l) (r := r) (Q := qr) (P := R) ?_ ?_
      (by linear_combination htpo) ?_ ?_
    · rw [eT, hP'eq, show 2 * (l + 2 + 2) = 2 * l + 8 by ring]
    · rw [eT, hQr]
    · rw [eT]
      exact he ▸ hG'.up_nonneg Y₃
    · rw [eT]
      exact pos_of_mul_pos_right (hv₂ ▸ hG.wt_pos V₂) hd.le
  all_goals
    have hr : 0 < r := pos_of_mul_pos_right (ha₁ ▸ hG.wt_pos A₁) hd.le
    have he0 := hG'.up_eq_zero_or_one_le Y₃
    have c3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, cheb_two, cheb_one]; ring
    have c4 : cheb d 4 = d ^ 4 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, c3, cheb_two]; ring
  · have h5 : d ^ 2 < 5 := hX.resolve_right fun h => absurd h.2.2 (by omega)
    have hτ' : τ = d ^ 2 - 2 := by
      change cheb d 3 / d = _
      rw [c3, mul_div_cancel_left₀ _ hd.ne']
    obtain ⟨hw0, hlt, hc0, hc1⟩ := weedF_four h4 h5 (P := R)
      (by rw [hP'eq, hτ', show 2 * (0 + 2) = 4 from rfl, c4]; ring) hτ' hr hQr
      (by linear_combination hone) (by rw [he]; ring) he0 hdv hw
    have hcd := (abs_lt.1 ((sq_lt_sq₀ (abs_nonneg _) hd.le).1 (by rwa [sq_abs]))).2
    obtain ⟨x, -, -, hupx, -⟩ := exists_tail_step hG hd (v := V₃) hw0
      (lt_of_mul_lt_mul_left (by linear_combination hlt) hd.le) (M := 1)
      (lt_of_mul_lt_mul_left (by linear_combination hcd) hd.le)
      fun u _ _ => hG.one_le_wt u
    have hc0' : 0 < d * L.wgraph.up x := by rw [hupx]; linear_combination hc0
    have hc1' : d * L.wgraph.up x < d * 1 := by rw [hupx]; linear_combination hcd
    rcases hG.up_eq_zero_or_one_le x with h | h
    · rw [h, mul_zero] at hc0'
      exact lt_irrefl _ hc0'
    · exact absurd (lt_of_mul_lt_mul_left hc1' hd.le) h.not_gt
  · have c5 : cheb d 5 = d * (d ^ 4 - 4 * d ^ 2 + 3) := by rw [cheb_add_two, c4, c3]; ring
    have c6 : cheb d 6 = d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1 := by
      rw [cheb_add_two, c5, c4]; ring
    have hτ' : τ = (d ^ 2) ^ 2 - 4 * d ^ 2 + 3 := by
      change cheb d 5 / d = _
      rw [c5, mul_div_cancel_left₀ _ hd.ne']
      ring
    rcases hX with h5 | ⟨h5, -, -⟩
    swap
    · exact false_of_weedF_six_five_lt h5 (P := R)
        (by rw [hP'eq, hτ', show 2 * (1 + 2) = 6 from rfl, c6]; ring) hτ' hr hQr
        (by linear_combination hone) (by linear_combination htpo)
    obtain ⟨⟨hw0, hlt, hcM⟩, ⟨hc0, hclt⟩, ⟨hylt, hy0, hy1⟩, hm₂, hm₁⟩ := weedF_six h4 h5
      (P := R) (by rw [hP'eq, hτ', show 2 * (1 + 2) = 6 from rfl, c6]; ring) hτ' hr hQr
      (by linear_combination hone) (by rw [he]; ring) he0 hdv hw
    have hd2 : 2 < d := by nlinarith only [h4, hd]
    have hd224 : d < 56 / 25 := by nlinarith only [h5, hd]
    obtain ⟨x, hx, hwx, hupx, hxo⟩ := exists_tail_step hG hd (v := V₃) hw0
      (lt_of_mul_lt_mul_left (by linear_combination hlt) hd.le) (M := 21 / 5)
      (lt_of_mul_lt_mul_left (by linear_combination hcM + 21 / 5 * hd2) hd.le)
      fun u hu hne => by
        rw [(h₃.2 V₃).1 (by simp)] at hu
        rcases List.mem_cons.1 ((h₃.2 u).2 hu) with rfl | h
        · rw [hv₁]
          nlinarith only [hm₁, hd2]
        rcases List.mem_pair.1 h with rfl | rfl
        · rw [hv₂]
          nlinarith only [hm₂, hd2]
        · exact absurd rfl hne
    obtain ⟨t, ht, hwt, hupt, -⟩ := exists_tail_step hG hd (v := x)
      (pos_of_mul_pos_right (by rw [hupx]; linear_combination hc0) hd.le)
      (by rw [hupx, hwx]; linear_combination hclt) (M := 21 / 5 / d)
      (by
        rw [hupx, hwx, lt_div_iff₀ hd]
        nlinarith only [hy1, hd224, hy0, hdv, hd])
      fun u hu hne => by
        rw [div_le_iff₀' hd]
        exact hxo u hu hne
    have hupt' : L.wgraph.up t = (d ^ 2 - 1) * L.wgraph.up V₃ - d * L.wgraph.wt V₃ := by
      rw [hupt, hupx, hwx]; ring
    obtain ⟨y, -, -, hwy, -⟩ := exists_single_up hG hd (v := t) (by linarith)
      (lt_of_mul_lt_mul_left (by rw [hupt', hwt, hupx]; linear_combination hylt) hd.le)
    exact false_of_wt_mem_gap hst (v := y) (by linarith) (by linarith)

end SmallIndexSubfactors
