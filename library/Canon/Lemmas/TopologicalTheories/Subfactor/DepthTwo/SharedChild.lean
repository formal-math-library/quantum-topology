import Canon.Lemmas.TopologicalTheories.Subfactor.DepthTwo.JonesGaps
import Canon.Lemmas.TopologicalTheories.Subfactor.DepthTwo.Levels
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SuTwoFiveSquare

/-!
# Two heavy branches with a common child

Let the squared modulus of a standard λ-lattice lie in `(5, 21 / 4]` and let depth `2` consist of
two branches `P`, `Q` of weights `a ≤ b`, neither of weight `1`. The lighter branch has a single
child `T`, of weight `d (a - 1)`. If `Q` is joined to `T` as well, then `Q` has one further child,
of weight `1`, and the graph is the one of the even part of `su(2)` at level five.

## Main definitions

* `FarTopology.Subfactor.HasSuTwoFiveGraph`: that graph, with its weights and modulus.

## Main results

* `FarTopology.Subfactor.exists_only_child_of_le`: the child of the lighter branch.
* `FarTopology.Subfactor.hasSuTwoFiveGraph_of_shared_child`: the graph.
-/

open LambdaLattice SmallIndexSubfactors

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {c : ℕ → L.PrincipalVertex}

/-- The principal graph of the even part of `su(2)` at level five from depth `2` on: branches `P`
and `Q` of weights `d - 1 / d` and `d`, a child `T` of both and a child `y` of weight `1` of `Q`
alone, all edges simple, and nothing of depth `4`. -/
def HasSuTwoFiveGraph (L : LambdaLattice 𝔄) : Prop :=
  L.modulus = suTwoFiveD ∧ ∃ P Q T y : L.PrincipalVertex, P ≠ Q ∧ T ≠ y ∧
    (∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = P ∨ w = Q) ∧
    (∀ w : L.PrincipalVertex, w.1 = 3 ↔ w = T ∨ w = y) ∧
    (∀ w : L.PrincipalVertex, w.1 ≠ 4) ∧
    L.wgraph.adj P T = 1 ∧ L.wgraph.adj P y = 0 ∧
    L.wgraph.adj Q T = 1 ∧ L.wgraph.adj Q y = 1 ∧
    L.wgraph.wt Q = L.modulus ∧ L.wgraph.wt P = L.modulus - L.modulus⁻¹ ∧ L.wgraph.wt y = 1

/-- A branch of weight in `[φ, 17 / 8]` at depth `2` has a single child, joined by one edge, of
weight `d (a - 1) ≥ √2`. -/
theorem exists_only_child_of_le (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c)
    {P : L.PrincipalVertex} (hP : P.1 = 2) (hlo : (1 + √5) / 2 ≤ L.wgraph.wt P)
    (hhi : L.wgraph.wt P ≤ 17 / 8) :
    ∃ T : L.PrincipalVertex, T.1 = 3 ∧ L.wgraph.adj P T = 1 ∧
      (∀ y : L.PrincipalVertex, y.1 = 3 → L.wgraph.adj P y ≠ 0 → y = T) ∧
      L.wgraph.wt T = L.modulus * (L.wgraph.wt P - 1) ∧ √2 ≤ L.wgraph.wt T := by
  classical
  obtain ⟨hd1, hd2, hd'⟩ := modulus_bounds h5 h21
  set G := L.wgraph
  have h := L.isGraded_wgraph hst
  have hup := up_eq_of_depth_two hst h01 hc hP
  rw [adj_level_two_eq_one hst h01 h5 h21 hc hP, Nat.cast_one] at hup
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have b2 : 141 / 100 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have b5 : 11 / 5 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have hsmall : L.modulus * (G.wt P - 1) ≤ 2292 / 1000 * (9 / 8) :=
    mul_le_mul hd2.le (by linarith) (by linarith) (by norm_num)
  have hbig : ∀ y : L.PrincipalVertex, G.adj P y ≠ 0 → √2 ≤ G.wt y := fun y hPy =>
    (wt_eq_one_or_sqrt_two_le hst y).resolve_left fun hy => by
      have := (wt_eq_modulus_of_adj_of_wt_eq_one hst (by linarith) hd' hy
        (by rwa [h.adj_comm] : G.adj y P ≠ 0)).2
      linarith
  obtain ⟨T, hT, hPT⟩ : ∃ T : L.PrincipalVertex, T.1 = 3 ∧ G.adj P T ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : G.up P = 0 := (h.up_eq_zero_iff P).2 fun y hy =>
      hcon y (show y.1 = 3 by have : y.1 = P.1 + 1 := hy; omega)
    rw [hup] at h0
    nlinarith
  have huniq : ∀ y : L.PrincipalVertex, y.1 = 3 → G.adj P y ≠ 0 → y = T := fun y hy hPy => by
    by_contra hne
    have hpair := h.sum_le_up P {y, T} fun t ht => by
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨show _ = P.1 + 1 by rw [hP]; exact hy, hPy⟩
      · exact ⟨show _ = P.1 + 1 by rw [hP]; exact hT, hPT⟩
    rw [Finset.sum_pair hne, hup] at hpair
    linarith [hbig y hPy, hbig T hPT]
  have hsingle : G.up P = (G.adj P T : ℝ) * G.wt T := by
    rw [WGraph.up]
    refine Finset.sum_eq_single_of_mem T (h.mem_level.2 (show T.1 = P.1 + 1 by omega))
      fun y hy hne => ?_
    have hy' : y.1 = P.1 + 1 := h.mem_level.1 hy
    by_cases hPy : G.adj P y = 0
    · rw [hPy, Nat.cast_zero, zero_mul]
    · exact absurd (huniq y (by omega) hPy) hne
  have hone : G.adj P T = 1 := by
    by_contra hne
    have : (2 : ℝ) ≤ (G.adj P T : ℝ) := by exact_mod_cast (by omega : 2 ≤ G.adj P T)
    rw [hup] at hsingle
    nlinarith [hbig T hPT]
  rw [hone, Nat.cast_one, one_mul, hup] at hsingle
  exact ⟨T, hT, hone, huniq, hsingle.symm, hbig T hPT⟩

/-- No weight is above a lone child `T` of two branches of equal weight `a = (d ^ 2 - 1) / 2`. -/
theorem false_of_lone_shared_child (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {T : L.PrincipalVertex} (hT : T.1 = 3)
    (honly : ∀ w : L.PrincipalVertex, w.1 = 3 → w = T) {a : ℝ} (hx : 2 * a = L.modulus ^ 2 - 1)
    (hwT : L.wgraph.wt T = L.modulus * (a - 1))
    (hupT : L.wgraph.up T = L.modulus ^ 2 * (a - 2) + 1) : False := by
  classical
  obtain ⟨hd1, hd2, hd'⟩ := modulus_bounds h5 h21
  set G := L.wgraph with hG
  set d := L.modulus with hd
  have h := L.isGraded_wgraph hst
  have hd0 : 0 < d := by linarith
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have b2 : 141 / 100 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hT1 : 1 < G.up T := by rw [hupT]; nlinarith
  have hT2 : G.up T ≤ 167 / 100 := by rw [hupT]; nlinarith
  obtain ⟨U, hU, hTU⟩ : ∃ U : L.PrincipalVertex, U.1 = 4 ∧ G.adj T U ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := (h.up_eq_zero_iff T).2 fun y hy =>
      hcon y (show y.1 = 4 by have : y.1 = T.1 + 1 := hy; omega)
    linarith
  have hdT : G.wt T ≠ d := by
    rw [hwT]
    intro h1
    nlinarith
  have hUbig : √2 ≤ G.wt U := (wt_eq_one_or_sqrt_two_le hst U).resolve_left fun h1 =>
    hdT (wt_eq_modulus_of_adj_of_wt_eq_one hst (by linarith) hd' h1
      (by rwa [h.adj_comm] : G.adj U T ≠ 0)).2
  have hTU1 : (G.adj T U : ℝ) * G.wt U ≤ G.up T :=
    Finset.single_le_sum (f := fun w => (G.adj T w : ℝ) * G.wt w)
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos w).le)
      (h.mem_level.2 (show U.1 = T.1 + 1 by omega))
  have honeU : G.adj T U = 1 := by
    by_contra hne
    have : (2 : ℝ) ≤ (G.adj T U : ℝ) := by exact_mod_cast (by omega : 2 ≤ G.adj T U)
    nlinarith
  have hUonly : G.up T = G.wt U := by
    rw [WGraph.up, Finset.sum_eq_single_of_mem U
      (h.mem_level.2 (show G.depth U = G.depth T + 1 by change U.1 = T.1 + 1; omega)),
      honeU, Nat.cast_one, one_mul]
    intro w hw hne
    by_contra hne0
    have hs := h.sum_le_up T {w, U} fun t ht => by
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨h.mem_level.1 hw, fun h0 => hne0 (by rw [h0, Nat.cast_zero, zero_mul])⟩
      · exact ⟨show _ = T.1 + 1 by rw [hT]; exact hU, hTU⟩
    rw [Finset.sum_pair hne] at hs
    linarith [h.one_le_wt w]
  have hl3 : G.level 3 = {T} := by
    ext w
    rw [h.mem_level, Finset.mem_singleton]
    exact ⟨honly w, fun hw => hw ▸ hT⟩
  have hU' := h.up_add_sum_level (x := U) (k := 3) hU
  rw [hl3, Finset.sum_singleton, h.adj_comm, honeU, Nat.cast_one, one_mul, hwT] at hU'
  have hU3 : G.wt U ^ 2 < 3 := by nlinarith only [h.wt_pos U, hUonly, hT2]
  have hUd : G.wt U ≠ d := by
    intro h1
    linarith
  have hs5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have b5 : 2236 / 1000 < √5 ∧ √5 < 2237 / 1000 :=
    ⟨by nlinarith only [hs5, Real.sqrt_nonneg 5], by nlinarith only [hs5, Real.sqrt_nonneg 5]⟩
  have b2' : √2 < 14143 / 10000 := by nlinarith only [hs2, Real.sqrt_nonneg 2]
  rcases wt_cases_of_sq_lt_three hst U hU3 with hu | hu | hu
  · linarith
  · -- `√2`: the weight above `U` lies strictly between `0` and `1`
    rw [hu] at hU'
    rw [hUonly, hu] at hupT
    have hb2 : 14142 / 10000 < √2 := by nlinarith only [hs2, Real.sqrt_nonneg 2]
    have hq : (d ^ 2) ^ 2 - 5 * d ^ 2 + 2 = 2 * √2 := by linear_combination -2 * hupT - d ^ 2 * hx
    have hx1 : 516 / 100 < d ^ 2 := by nlinarith only [hq, hb2, h5]
    have hx2 : d ^ 2 < 5163 / 1000 := by nlinarith only [hq, b2', h5]
    have hlow : 0 < √2 - (a - 1) := by linarith
    have hhigh : √2 - (a - 1) < 35 / 100 := by linarith
    have e1 : 0 < d * (√2 - (a - 1)) := mul_pos hd0 hlow
    have e2 : d * (√2 - (a - 1)) < 23 / 10 * (35 / 100) :=
      mul_lt_mul'' (by linarith) hhigh hd0.le hlow.le
    rcases h.up_eq_zero_or_one_le U with h0 | h0 <;> linarith
  · -- the golden ratio: it lies strictly between `1` and `√2`
    rw [hu] at hU'
    rw [hUonly, hu] at hupT
    have hq : (d ^ 2) ^ 2 - 5 * d ^ 2 + 2 = 1 + √5 := by linear_combination -2 * hupT - d ^ 2 * hx
    have hx1 : 5234 / 1000 < d ^ 2 := by nlinarith only [hq, b5.1, h5]
    have hx2 : d ^ 2 < 5238 / 1000 := by nlinarith only [hq, b5.2, h5]
    have hlow : 49 / 100 < (1 + √5) / 2 - (a - 1) := by linarith
    have hhigh : (1 + √5) / 2 - (a - 1) < 51 / 100 := by linarith
    have hd3 : 22 / 10 < d := by linarith
    have e1 : 22 / 10 * (49 / 100) < d * ((1 + √5) / 2 - (a - 1)) :=
      mul_lt_mul'' hd3 hlow (by norm_num) (by norm_num)
    have e2 : d * ((1 + √5) / 2 - (a - 1)) < 23 / 10 * (51 / 100) :=
      mul_lt_mul'' (by linarith) hhigh hd0.le (by linarith)
    have h1 : 1 < G.up U := by linarith
    have h2 : G.up U < √2 := by linarith
    linarith [up_eq_zero_of_lt_sqrt_two hst (by linarith) hd' hUd h2]

/-- **A shared child forces the graph of the even part of `su(2)` at level five.** -/
theorem hasSuTwoFiveGraph_of_shared_child (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c)
    {P Q T : L.PrincipalVertex} (hPQ : P ≠ Q)
    (hlev : ∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = P ∨ w = Q)
    (hlo : (1 + √5) / 2 ≤ L.wgraph.wt P) (hle : L.wgraph.wt P ≤ L.wgraph.wt Q)
    (hsum : L.wgraph.wt P + L.wgraph.wt Q = L.modulus ^ 2 - 1) (hT : T.1 = 3)
    (hPT : L.wgraph.adj P T = 1)
    (hTuniq : ∀ y : L.PrincipalVertex, y.1 = 3 → L.wgraph.adj P y ≠ 0 → y = T)
    (hwT : L.wgraph.wt T = L.modulus * (L.wgraph.wt P - 1))
    (hQT : L.wgraph.adj Q T ≠ 0) : HasSuTwoFiveGraph L := by
  classical
  obtain ⟨hd1, hd2, hd'⟩ := modulus_bounds h5 h21
  set G := L.wgraph with hG
  set d := L.modulus with hd
  set a := G.wt P with ha
  set b := G.wt Q with hb
  have h := L.isGraded_wgraph hst
  have hP : P.1 = 2 := (hlev P).2 (Or.inl rfl)
  have hQ : Q.1 = 2 := (hlev Q).2 (Or.inr rfl)
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have b2 : 141 / 100 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hd0 : 0 < d := by linarith
  have hahi : a ≤ 17 / 8 := by linarith
  have hl : G.level 2 = {P, Q} := by
    ext w
    rw [h.mem_level, Finset.mem_insert, Finset.mem_singleton]
    exact hlev w
  have he := h.up_add_sum_level (x := T) (k := 2) hT
  rw [hl, Finset.sum_pair hPQ, h.adj_comm T P, h.adj_comm T Q, hPT, Nat.cast_one, one_mul, hwT,
    ← mul_assoc, ← pow_two, ← ha, ← hb] at he
  have hupT0 : 0 ≤ G.up T := by
    rcases h.up_eq_zero_or_one_le T with h0 | h0 <;> linarith
  -- the edge from `Q` is simple
  have hQ1 : G.adj Q T = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ (G.adj Q T : ℝ) := by exact_mod_cast (by omega : 2 ≤ G.adj Q T)
    have hb0 : 0 ≤ b := (h.wt_pos Q).le
    nlinarith [mul_le_mul_of_nonneg_right h2 hb0]
  rw [hQ1, Nat.cast_one, one_mul] at he
  have hupT : G.up T = d ^ 2 * (a - 2) + 1 := by linarith
  -- what is left above `Q`
  have hupQ := up_eq_of_depth_two hst h01 hc hQ
  rw [adj_level_two_eq_one hst h01 h5 h21 hc hQ, Nat.cast_one, ← hb] at hupQ
  have hgap : b - a ≤ 632 / 1000 := by nlinarith
  have hrest : d * (b - a) ≤ 145 / 100 := by nlinarith
  have hle' : 0 ≤ b - a := by linarith
  have hTmem : T ∈ G.level 3 := h.mem_level.2 hT
  have hupQ' : ∑ w ∈ G.level 3, (G.adj Q w : ℝ) * G.wt w = d * (b - 1) := by
    rw [← hupQ, WGraph.up, show G.depth Q + 1 = 3 from congrArg (· + 1) hQ]
  rw [← Finset.add_sum_erase _ _ hTmem, hQ1, Nat.cast_one, one_mul, hwT] at hupQ'
  have hsumrest : ∑ w ∈ (G.level 3).erase T, (G.adj Q w : ℝ) * G.wt w = d * (b - a) := by
    linarith
  -- the children of `Q` are `T` and at most one more
  set R := ((G.level 3).erase T).filter fun w => G.adj Q w ≠ 0 with hR
  have hRsum : ∑ w ∈ R, (G.adj Q w : ℝ) * G.wt w = d * (b - a) := by
    rw [← hsumrest, hR]
    refine Finset.sum_filter_of_ne fun w _ hw h0 => hw ?_
    rw [h0, Nat.cast_zero, zero_mul]
  have hone : ∀ w ∈ R, 1 ≤ (G.adj Q w : ℝ) * G.wt w := fun w hw =>
    one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hw).2) (h.one_le_wt w)
  have hcard : R.card ≤ 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ R.card)
    have := Finset.card_nsmul_le_sum R _ 1 hone
    rw [nsmul_eq_mul, mul_one, hRsum] at this
    linarith
  have hlev3 : ∀ w : L.PrincipalVertex, w.1 = 3 → w ≠ T → w ∈ R := fun w hw hne => by
    obtain ⟨u, hu, huw⟩ := h.exists_parent w (show w.1 ≠ 0 by omega)
    rcases (hlev u).1 (show u.1 = 2 by have : u.1 + 1 = w.1 := hu; omega) with rfl | rfl
    · exact absurd (hTuniq w hw huw) hne
    · exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, h.mem_level.2 hw⟩, huw⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with hR0 | hR1
  · -- no other child: equal weights, which leaves no weight above `T`
    exfalso
    rw [Finset.card_eq_zero.1 hR0, Finset.sum_empty, eq_comm, mul_eq_zero] at hRsum
    refine false_of_lone_shared_child hst h5 h21 hT (fun w hw => ?_) (a := a)
      (by linarith [hRsum.resolve_left hd0.ne']) hwT hupT
    by_contra hne
    have := hlev3 w hw hne
    rw [Finset.card_eq_zero.1 hR0] at this
    exact Finset.notMem_empty _ this
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hR1
  have hyR : y ∈ R := hy ▸ Finset.mem_singleton_self y
  have hyT : y ≠ T := (Finset.mem_erase.1 (Finset.mem_filter.1 hyR).1).1
  have hy3 : y.1 = 3 := h.mem_level.1 (Finset.mem_erase.1 (Finset.mem_filter.1 hyR).1).2
  have hQy : G.adj Q y ≠ 0 := (Finset.mem_filter.1 hyR).2
  rw [hy, Finset.sum_singleton] at hRsum
  have hQy1 : G.adj Q y = 1 := by
    by_contra hne
    have : (2 : ℝ) ≤ (G.adj Q y : ℝ) := by exact_mod_cast (by omega : 2 ≤ G.adj Q y)
    nlinarith only [h.one_le_wt y, this, hRsum, hrest]
  rw [hQy1, Nat.cast_one, one_mul] at hRsum
  have hPy : G.adj P y = 0 := by
    by_contra hne
    exact hyT (hTuniq y hy3 hne)
  have hy1 : G.wt y = 1 := by
    rcases wt_cases_of_sq_lt_three hst y (by
      nlinarith only [h.wt_pos y, hRsum, hrest]) with h1 | h1 | h1
    · exact h1
    · -- `√2`: then `a` falls into a gap
      exfalso
      rw [h1] at hRsum
      have hb2 : 1414 / 1000 < √2 := by nlinarith only [hs2, Real.sqrt_nonneg 2]
      have hgap' : 614 / 1000 ≤ b - a := by nlinarith only [hRsum, hb2, hd2, hle']
      have ha2 : d ^ 2 * (2 - a) ≤ 1 := by linarith
      have h2a : d ^ 2 * (2 * a) ≤ d ^ 2 * (d ^ 2 - 1614 / 1000) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg d)
      have hx1 : 521 / 100 < d ^ 2 := by nlinarith only [ha2, h2a, h5]
      refine not_wt_mem_Ioo_seven hst P ?_ ?_
      · nlinarith only [ha2, hx1]
      · linarith
    · have hs5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have b5 : 22 / 10 < √5 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
      linarith
  have hQd : b = d := (wt_eq_modulus_of_adj_of_wt_eq_one hst (by linarith) hd' hy1 (u := Q)
    (by rwa [h.adj_comm])).2
  rw [hy1, hQd] at hRsum
  have had : a = d - d⁻¹ := by
    field_simp
    linarith
  have hcubic : d ^ 3 - 2 * d ^ 2 - d + 1 = 0 := by
    rw [hQd] at hsum
    linear_combination -d * hsum + hRsum
  have hda : d * a = d ^ 2 - 1 := by linarith
  have hupT' : G.up T = 0 := by
    rw [hupT]
    linear_combination d * hda + hcubic
  have hupy : G.up y = 0 := by
    have he' := h.up_add_sum_level (x := y) (k := 2) hy3
    rw [hl, Finset.sum_pair hPQ, h.adj_comm y P, h.adj_comm y Q, hPy, hQy1, Nat.cast_zero,
      zero_mul, zero_add, Nat.cast_one, one_mul, hy1, ← hb, hQd] at he'
    linarith
  have hlev3' : ∀ w : L.PrincipalVertex, w.1 = 3 ↔ w = T ∨ w = y := fun w => by
    refine ⟨fun hw => ?_, fun hw => by rcases hw with rfl | rfl <;> assumption⟩
    by_cases hwT' : w = T
    · exact Or.inl hwT'
    · have := hlev3 w hw hwT'
      rw [hy, Finset.mem_singleton] at this
      exact Or.inr this
  refine ⟨eq_suTwoFiveD (by linarith) hcubic, P, Q, T, y, hPQ, hyT.symm, hlev, hlev3', ?_, hPT,
    hPy, hQ1, hQy1, hQd, had, hy1⟩
  intro w hw
  obtain ⟨u, hu, huw⟩ := h.exists_parent w (show w.1 ≠ 0 by omega)
  rcases (hlev3' u).1 (show u.1 = 3 by have : u.1 + 1 = w.1 := hu; omega) with rfl | rfl
  · exact huw ((h.up_eq_zero_iff _).1 hupT' w hu.symm)
  · exact huw ((h.up_eq_zero_iff _).1 hupy w hu.symm)

end FarTopology.Subfactor
