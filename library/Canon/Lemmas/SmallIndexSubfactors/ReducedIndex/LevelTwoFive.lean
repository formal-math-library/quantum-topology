import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.SmallWeights
import Canon.Lemmas.Subfactor.Gap.Level

/-!
# The second level at index five

Let the principal graph of a standard λ-lattice of modulus `√5` be a chain up to depth `2`. The
weights of depth `2`, counted with edges, add up to `4`. A vertex of depth `2` with `m` edges down
has weight `m` when nothing is joined to it from above; otherwise it has one edge down and weight
at least the golden ratio, since its squared weight is a Jones value. So the level is four leaves,
two leaves beside a vertex of weight `2`, two simple vertices, or one vertex.

## Main results

* `SmallIndexSubfactors.sum_level_two_eq_four`: the weights of depth `2` add up to `4`.
* `SmallIndexSubfactors.level_two_vertex_cases`: a vertex of depth `2`.
* `SmallIndexSubfactors.level_two_cases`: the four shapes of the level.
-/

namespace SmallIndexSubfactors

open Subfactor.Gap

variable {V : Type*} {G : WGraph V} {c : ℕ → V}

/-- With eigenvalue `√5`, after a chain up to depth `2` the weights of depth `2`, counted with
the edges to the end of the chain, add up to `4`. -/
theorem sum_level_two_eq_four (h : G.IsGraded √5) (hc : G.IsChainOf 2 c) :
    ∑ w ∈ G.level 2, (G.adj (c 1) w : ℝ) * G.wt w = 4 := by
  obtain ⟨hd1, -⟩ := hc.1 1 (by norm_num)
  obtain ⟨hd0, hu0⟩ := hc.1 0 (by norm_num)
  have hb : c 0 = G.base := h.eq_base _ hd0
  have hadj : G.adj (c 0) (c 1) = 1 := hc.2 0 (by norm_num)
  have hlevel0 : G.level 0 = {c 0} := by
    ext w
    rw [h.mem_level, Finset.mem_singleton]
    exact ⟨hu0 w, fun hw => hw ▸ hd0⟩
  have hlevel1 : G.level 1 = {c 1} := by
    ext w
    rw [h.mem_level, Finset.mem_singleton]
    exact ⟨(hc.1 1 (by norm_num)).2 w, fun hw => hw ▸ hd1⟩
  have e1 := h.eigen (c 0) (G.level 1) fun w hw => h.mem_level.2 (by omega)
  rw [hlevel1, Finset.sum_singleton, hadj, Nat.cast_one, one_mul, hb, h.wt_base, mul_one] at e1
  have e2 := h.up_add_sum_level (x := c 1) (k := 0) hd1
  rw [hlevel0, Finset.sum_singleton, h.adj_comm, hadj, Nat.cast_one, one_mul, hb, h.wt_base, e1,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at e2
  have hup : G.up (c 1) = ∑ w ∈ G.level 2, (G.adj (c 1) w : ℝ) * G.wt w := by
    rw [WGraph.up, hd1]
  linarith

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- At modulus `√5`, a vertex of depth `2` after a chain either is a leaf whose weight is its
number of edges down, at most `2`, or has one edge down and weight at least the golden ratio. -/
theorem level_two_vertex_cases (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c) {v : L.PrincipalVertex}
    (hv : L.wgraph.depth v = 2) :
    1 ≤ L.wgraph.adj (c 1) v ∧
      ((L.wgraph.up v = 0 ∧ L.wgraph.adj (c 1) v ≤ 2 ∧
          L.wgraph.wt v = L.wgraph.adj (c 1) v) ∨
        (L.wgraph.up v ≠ 0 ∧ L.wgraph.adj (c 1) v = 1 ∧ (1 + √5) / 2 ≤ L.wgraph.wt v)) := by
  set G := L.wgraph
  have h : G.IsGraded √5 := hd ▸ L.isGraded_wgraph hst
  obtain ⟨hd1, hu1⟩ := hc.1 1 (by norm_num)
  obtain ⟨hd0, -⟩ := hc.1 0 (by norm_num)
  have hm : 1 ≤ G.adj (c 1) v := by
    obtain ⟨u, hu, hadj⟩ := h.exists_parent v (by omega)
    rw [hu1 u (by omega)] at hadj
    omega
  have hlevel1 : G.level 1 = {c 1} := by
    ext w
    rw [h.mem_level, Finset.mem_singleton]
    exact ⟨hu1 w, fun hw => hw ▸ hd1⟩
  have e1 := h.eigen (c 0) (G.level 1) fun w hw => h.mem_level.2 (by omega)
  rw [hlevel1, Finset.sum_singleton, hc.2 0 (by norm_num), Nat.cast_one, one_mul,
    h.eq_base _ hd0, h.wt_base, mul_one] at e1
  have e2 := h.up_add_sum_level (x := v) (k := 1) hv
  rw [hlevel1, Finset.sum_singleton, h.adj_comm, e1] at e2
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
  have hle : (G.adj (c 1) v : ℝ) * G.wt v ≤ 4 := by
    rw [← sum_level_two_eq_four h hc]
    exact Finset.single_le_sum
      (f := fun w => (G.adj (c 1) w : ℝ) * G.wt w)
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos w).le) (h.mem_level.2 hv)
  have hm1 : (1 : ℝ) ≤ (G.adj (c 1) v : ℝ) := by exact_mod_cast hm
  refine ⟨hm, ?_⟩
  rcases h.up_eq_zero_or_one_le v with hup | hup
  · left
    rw [hup, zero_add, mul_comm √5] at e2
    have hw : G.wt v = G.adj (c 1) v := (mul_right_cancel₀ h50.ne' e2).symm
    refine ⟨hup, ?_, hw⟩
    rw [hw] at hle
    have h2 : (G.adj (c 1) v : ℝ) < 3 := by nlinarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h2)
  · right
    have hs : √5 < 9 / 4 := by nlinarith
    have hgap : (G.adj (c 1) v : ℝ) + 4 / 9 < G.wt v := by nlinarith
    have hm2 : G.adj (c 1) v = 1 := by
      by_contra hne
      have h2 : (2 : ℝ) ≤ (G.adj (c 1) v : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ G.adj (c 1) v)
      nlinarith
    refine ⟨by linarith, hm2, ?_⟩
    rw [hm2, Nat.cast_one] at hgap
    by_contra hlt
    rw [not_le] at hlt
    rcases wt_cases_of_sq_lt_three hst v (by nlinarith) with hw | hw | hw
    · linarith
    · have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    · linarith

/-- At modulus `√5`, after a chain up to depth `2` the next level is one vertex, two vertices
with one edge down each, three vertices of weights `1, 1, 2` of which exactly that of weight `2`
has a neighbour above, or four leaves of weight `1`. -/
theorem level_two_cases (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c) :
    (L.wgraph.level 2).card = 1 ∨
      ((L.wgraph.level 2).card = 2 ∧ ∀ v ∈ L.wgraph.level 2, L.wgraph.adj (c 1) v = 1) ∨
      ((L.wgraph.level 2).card = 3 ∧ (∀ v ∈ L.wgraph.level 2, L.wgraph.adj (c 1) v = 1) ∧
        ∃ x ∈ L.wgraph.level 2, L.wgraph.wt x = 2 ∧ L.wgraph.up x ≠ 0 ∧
          ∀ v ∈ L.wgraph.level 2, v ≠ x → L.wgraph.wt v = 1 ∧ L.wgraph.up v = 0) ∨
      ((L.wgraph.level 2).card = 4 ∧ ∀ v ∈ L.wgraph.level 2,
        L.wgraph.adj (c 1) v = 1 ∧ L.wgraph.wt v = 1 ∧ L.wgraph.up v = 0) := by
  classical
  set G := L.wgraph
  have h : G.IsGraded √5 := hd ▸ L.isGraded_wgraph hst
  have hsum := sum_level_two_eq_four h hc
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h52 : 2 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have hcase := fun v (hv : v ∈ G.level 2) => level_two_vertex_cases hst hd hc (h.mem_level.1 hv)
  by_cases hdouble : ∃ v ∈ G.level 2, G.adj (c 1) v ≠ 1
  · obtain ⟨v, hv, hne⟩ := hdouble
    left
    obtain ⟨hm, ⟨-, hle, hw⟩ | ⟨-, hm1, -⟩⟩ := hcase v hv
    · refine Finset.card_eq_one.2 ⟨v, Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw' => ?_⟩⟩
      by_contra hwv
      have hpair : (G.adj (c 1) v : ℝ) * G.wt v + (G.adj (c 1) w : ℝ) * G.wt w ≤ 4 := by
        rw [← hsum, ← Finset.sum_pair (f := fun u => (G.adj (c 1) u : ℝ) * G.wt u)
          (Ne.symm hwv)]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw'))
          fun u _ _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos u).le
      have h2 : G.adj (c 1) v = 2 := le_antisymm hle (Nat.lt_of_le_of_ne hm (Ne.symm hne))
      have h1 : (1 : ℝ) ≤ (G.adj (c 1) w : ℝ) := by exact_mod_cast (hcase w hw').1
      rw [hw, h2] at hpair
      push_cast at hpair
      nlinarith [h.one_le_wt w]
    · exact absurd hm1 hne
  push Not at hdouble
  have hS : ∑ w ∈ G.level 2, G.wt w = 4 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun w hw => by rw [hdouble w hw, Nat.cast_one, one_mul]
  set T := (G.level 2).filter fun w => G.up w ≠ 0 with hT
  set U := (G.level 2).filter fun w => ¬G.up w ≠ 0 with hU
  have hcard : T.card + U.card = (G.level 2).card :=
    Finset.card_filter_add_card_filter_not _
  have hleaf : ∀ w ∈ U, G.wt w = 1 := fun w hw => by
    rw [hU, Finset.mem_filter, not_not] at hw
    obtain ⟨-, ⟨-, -, hw'⟩ | ⟨hne, -, -⟩⟩ := hcase w hw.1
    · rw [hw', hdouble w hw.1, Nat.cast_one]
    · exact absurd hw.2 hne
  have hbig : ∀ w ∈ T, (1 + √5) / 2 ≤ G.wt w := fun w hw => by
    rw [hT, Finset.mem_filter] at hw
    obtain ⟨-, ⟨hz, -, -⟩ | ⟨-, -, hge⟩⟩ := hcase w hw.1
    · exact absurd hz hw.2
    · exact hge
  have hsplit : ∑ w ∈ T, G.wt w + (U.card : ℝ) = 4 := by
    have hU1 : ∑ w ∈ U, G.wt w = (U.card : ℝ) := by
      rw [Finset.sum_congr rfl hleaf, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hU1, hT, hU, Finset.sum_filter_add_sum_filter_not, hS]
  have hTle : (T.card : ℝ) * ((1 + √5) / 2) ≤ ∑ w ∈ T, G.wt w := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hbig
  have hT2 : T.card ≤ 2 := by
    by_contra h3
    have : (3 : ℝ) ≤ T.card := by exact_mod_cast (by omega : 3 ≤ T.card)
    nlinarith
  rcases (by omega : T.card = 0 ∨ T.card = 1 ∨ T.card = 2) with hT0 | hT1 | hT2'
  · have hTe := Finset.card_eq_zero.1 hT0
    rw [hTe, Finset.sum_empty, zero_add] at hsplit
    have hU4 : U.card = 4 := by exact_mod_cast hsplit
    refine Or.inr (Or.inr (Or.inr ⟨by omega, fun v hv => ?_⟩))
    have hup : G.up v = 0 := by
      by_contra hne
      exact Finset.eq_empty_iff_forall_notMem.1 hTe v (Finset.mem_filter.2 ⟨hv, hne⟩)
    exact ⟨hdouble v hv, hleaf v (Finset.mem_filter.2 ⟨hv, not_not.2 hup⟩), hup⟩
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hT1
    rw [hx, Finset.sum_singleton] at hsplit
    have hxT : x ∈ T := by rw [hx]; exact Finset.mem_singleton_self x
    have hU3 : U.card < 3 := by
      have : (U.card : ℝ) < 3 := by linarith [hbig x hxT]
      exact_mod_cast this
    rcases (by omega : U.card = 0 ∨ U.card = 1 ∨ U.card = 2) with hU0 | hU1 | hU2
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, hdouble⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨by omega, hdouble, x, (Finset.mem_filter.1 hxT).1, ?_,
        (Finset.mem_filter.1 hxT).2, fun v hv hvx => ?_⟩))
      · rw [hU2] at hsplit
        push_cast at hsplit
        linarith
      · have hup : G.up v = 0 := by
          by_contra hne
          have hvT : v ∈ T := Finset.mem_filter.2 ⟨hv, hne⟩
          rw [hx, Finset.mem_singleton] at hvT
          exact hvx hvT
        exact ⟨hleaf v (Finset.mem_filter.2 ⟨hv, not_not.2 hup⟩), hup⟩
  · rw [hT2'] at hTle
    push_cast at hTle
    have hU1 : U.card < 1 := by
      have : (U.card : ℝ) < 1 := by linarith
      exact_mod_cast this
    exact Or.inr (Or.inl ⟨by omega, hdouble⟩)

end SmallIndexSubfactors
