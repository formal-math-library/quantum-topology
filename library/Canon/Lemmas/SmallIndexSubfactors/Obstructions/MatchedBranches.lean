import Canon.Lemmas.SmallIndexSubfactors.Obstructions.BranchRows
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleSpokeArm
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Block

/-!
# The parts of the branches off the ideal at a stable quadruple point

Let both principal graphs be chains up to depth `n - 1` with three simple branches at depth `n`,
one of them univalent on each side, and let the graph be stable at `n`. Each of the other two
branches has one child, which spans the part of the branch off the ideal of the next level, and
the univalent branch has none. The parts of the dual branches are orthogonal projections in the
algebra of these two lines, so they are the same two projections: the branches of the two graphs
correspond with equal weights.

## Main results

* `SmallIndexSubfactors.exists_child_of_stable`: the child of a branch.
* `SmallIndexSubfactors.exists_matched_branches`: the correspondence.
-/

open LambdaLattice Subfactor.Gap GapArithmetic

namespace SmallIndexSubfactors

/-- A simple branch behind a chain with an edge up at a stable depth has one child, by one edge. -/
theorem exists_child_of_stable {V : Type*} {G : WGraph V} {d : ℝ} (g : G.IsGraded d) {k : ℕ}
    {c : ℕ → V} (hc : G.IsChainOf (k + 1) c) (hs : IsStableDepth G (k + 1)) {P : V}
    (hP : G.depth P = k + 1) (hadj : G.adj (c k) P = 1)
    (hup : ∃ y, G.depth y = k + 1 + 1 ∧ G.adj P y ≠ 0) :
    ∃ X, G.depth X = k + 1 + 1 ∧ G.adj P X = 1 ∧
      (∀ W, G.depth W = k + 1 + 1 → G.adj P W ≠ 0 → W = X) ∧
      G.wt X = d * G.wt P - cheb d k := by
  classical
  obtain ⟨X, hX, hPX⟩ := hup
  have hone := (hs P P X X hP hP hX hX hPX hPX).2
  have huniq : ∀ W, G.depth W = k + 1 + 1 → G.adj P W ≠ 0 → W = X := fun W hW hPW =>
    (hs P P W X hP hP hW hX hPW hPX).1.1 rfl
  refine ⟨X, hX, hone, huniq, ?_⟩
  rw [← up_spoke_vertex g (k := k) hP (a := cheb d k) ?_, WGraph.up, hP,
    Finset.sum_eq_single_of_mem X (g.mem_level.2 hX), hone, Nat.cast_one, one_mul]
  · intro W hW hWX
    by_contra h0
    exact hWX (huniq W (g.mem_level.1 hW) fun h1 => h0 (by rw [h1, Nat.cast_zero, zero_mul]))
  · rw [g.level_eq_of_isChainOf hc (by omega), Finset.sum_singleton, g.adj_comm, hadj,
      Nat.cast_one, one_mul, g.wt_chain_eq_cheb hc k (by omega)]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The part of a branch off the ideal of the next level, with the trace of a graph weight. -/
theorem sub_wenzlCorner {n : ℕ} {ν r π : 𝔄} (hr : IsStarProjection r)
    (h : L.IsWenzlCorner n ν r π) {k : ℕ} {v w : ℝ}
    (tν : L.tr ν = ((v / L.modulus ^ (k + 1) : ℝ) : ℂ))
    (tr : L.tr r = ((w / L.modulus ^ (k + 2) : ℝ) : ℂ)) :
    IsStarProjection (r - π) ∧ r * (r - π) = r - π ∧ (r - π) * r = r - π ∧
      L.tr (r - π) = (((L.modulus * w - v) / L.modulus ^ (k + 3) : ℝ) : ℂ) := by
  refine ⟨h.minimal.2.1.sub_of_mul_eq_left hr h.mul_right, ?_, ?_, ?_⟩
  · rw [mul_sub, hr.isIdempotentElem.eq, h.mul_left]
  · rw [sub_mul, hr.isIdempotentElem.eq, h.mul_right]
  · have hd : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
    rw [map_sub, h.tr_eq, tν, tr]
    push_cast
    field_simp
    ring

/-- **The branches of the two graphs correspond.** Up to order of the two branches with children
the parts off the ideal agree, so the weights do and the parts pair diagonally. -/
theorem exists_matched_branches (hst : L.IsStandard) {k : ℕ} {c₁ : ℕ → L.PrincipalVertex}
    {c₂ : ℕ → L.dual.PrincipalVertex} (hc₁ : L.wgraph.IsChainOf (k + 2) c₁)
    (hc₂ : L.dual.wgraph.IsChainOf (k + 2) c₂) {V : Fin 3 → L.PrincipalVertex}
    {V' : Fin 3 → L.dual.PrincipalVertex} (hV : Function.Injective V)
    (hV' : Function.Injective V') (hlev : ∀ w, L.wgraph.depth w = k + 2 ↔ ∃ i, V i = w)
    (hlev' : ∀ w, L.dual.wgraph.depth w = k + 2 ↔ ∃ i, V' i = w)
    (hdown : ∀ i, L.wgraph.adj (c₁ (k + 1)) (V i) = 1)
    (hdown' : ∀ i, L.dual.wgraph.adj (c₂ (k + 1)) (V' i) = 1)
    (hB : ∀ y, L.wgraph.depth y = k + 2 + 1 → L.wgraph.adj (V 0) y = 0)
    (hB' : ∀ y, L.dual.wgraph.depth y = k + 2 + 1 → L.dual.wgraph.adj (V' 0) y = 0)
    (hup : ∀ i, i ≠ 0 → ∃ y, L.wgraph.depth y = k + 2 + 1 ∧ L.wgraph.adj (V i) y ≠ 0)
    (hup' : ∀ i, i ≠ 0 → ∃ y, L.dual.wgraph.depth y = k + 2 + 1 ∧ L.dual.wgraph.adj (V' i) y ≠ 0)
    (hs : IsStableDepth L.wgraph (k + 2)) :
    ∃ σ : Equiv.Perm (Fin 3), (∀ j, L.dual.wgraph.wt (V' (σ j)) = L.wgraph.wt (V j)) ∧
      ∀ i j, L.tr (((V i).2.out.1 - L.wenzl (k + 2) (c₁ (k + 1)).2.out.1 (V i).2.out.1) *
          ((V' (σ j)).2.out.1 - L.wenzl 1 (c₁ (k + 1)).2.out.1 ((V' (σ j)).2.out.1 : 𝔄))) =
        (((if i = j then L.modulus * L.wgraph.wt (V i) - cheb L.modulus (k + 1) else 0) /
          L.modulus ^ (k + 3) : ℝ) : ℂ) := by
  classical
  have g := L.isGraded_wgraph hst
  have g' : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  have hd := L.modulus_pos
  have hV1 : ∀ i, (V i).1 = k + 2 := fun i => (hlev _).2 ⟨i, rfl⟩
  have hV1' : ∀ i, (V' i).1 = k + 2 := fun i => (hlev' _).2 ⟨i, rfl⟩
  have hPf := isBranchFamily_out hc₁ hV hlev hdown
  have hQf := isBranchFamily_coe_out hc₂ hV' hlev' hdown'
  set ν := (c₁ (k + 1)).2.out.1 with hνdef
  have hν : L.IsChainTop (k + 2 - 1) ν := L.isChainTop_of_isChainOf hc₁ (by omega)
  have hpair := IsBranchFamily.isBranchPair hν (IsChainTop.isDualChainTop L
    (L.dual.isChainTop_of_isChainOf hc₂ (by omega : k + 1 < k + 2))) hPf hQf
  have tν : L.tr ν = ((cheb L.modulus (k + 1) / L.modulus ^ (k + 1) : ℝ) : ℂ) := by
    rw [hνdef, L.tr_out_of_isChainOf g hc₁ (by omega)]
  have tp : ∀ i, L.tr (V i).2.out.1 =
      ((L.wgraph.wt (V i) / L.modulus ^ (k + 2) : ℝ) : ℂ) := fun i => by
    rw [L.tr_out_eq_traceWeight, hV1]
    rfl
  have ts : ∀ i, L.tr ((V' i).2.out.1 : 𝔄) =
      ((L.dual.wgraph.wt (V' i) / L.modulus ^ (k + 2) : ℝ) : ℂ) := fun i => by
    rw [L.tr_coe_out_eq_traceWeight, hV1']
    rfl
  set x : Fin 3 → 𝔄 := fun i => (V i).2.out.1 - L.wenzl (k + 2) ν (V i).2.out.1 with hxdef
  set y : Fin 3 → 𝔄 := fun j => ((V' j).2.out.1 : 𝔄) - L.wenzl 1 ν ((V' j).2.out.1 : 𝔄) with hydef
  have hx := fun i => sub_wenzlCorner L (hPf.minimal i).2.1
    ((hpair i 0).wenzlCorner (n := k + 2) (by omega)) tν (tp i)
  have hy := fun j => sub_wenzlCorner L (hQf.minimal j).2.1
    ((hpair 0 j).wenzlCorner_left (n := k + 2) (by omega)) tν (ts j)
  -- the children
  choose X hX hX1 hXu hXw using fun i hi => exists_child_of_stable g (k := k + 1) hc₁ hs
    ((hlev _).2 ⟨i, rfl⟩) (hdown i) (hup i hi)
  have hxne : ∀ i, i ≠ 0 → x i ≠ 0 := fun i hi h0 => by
    have h := (hx i).2.2.2
    rw [show (V i).2.out.1 - L.wenzl (k + 2) ν (V i).2.out.1 = 0 from h0, map_zero, eq_comm,
      Complex.ofReal_eq_zero, div_eq_zero_iff, ← hXw i hi] at h
    exact h.elim (g.wt_pos _).ne' (pow_pos hd _).ne'
  have wB : L.modulus * L.wgraph.wt (V 0) = cheb L.modulus (k + 1) := by
    have := g.up_add_sum_level ((hlev _).2 ⟨0, rfl⟩ : L.wgraph.depth (V 0) = k + 1 + 1)
    rw [(g.up_eq_zero_iff _).2 fun z hz => hB z (by
        rw [hz, (hlev _).2 ⟨0, rfl⟩]), g.level_eq_of_isChainOf hc₁ (by omega),
      Finset.sum_singleton, g.adj_comm, hdown, Nat.cast_one, one_mul, zero_add,
      g.wt_chain_eq_cheb hc₁ (k + 1) (by omega)] at this
    exact this.symm
  have wB' : L.modulus * L.dual.wgraph.wt (V' 0) = cheb L.modulus (k + 1) := by
    have := g'.up_add_sum_level ((hlev' _).2 ⟨0, rfl⟩ : L.dual.wgraph.depth (V' 0) = k + 1 + 1)
    rw [(g'.up_eq_zero_iff _).2 fun z hz => hB' z (by
        rw [hz, (hlev' _).2 ⟨0, rfl⟩]), g'.level_eq_of_isChainOf hc₂ (by omega),
      Finset.sum_singleton, g'.adj_comm, hdown', Nat.cast_one, one_mul, zero_add,
      g'.wt_chain_eq_cheb hc₂ (k + 1) (by omega)] at this
    exact this.symm
  have hx0 : x 0 = 0 := L.eq_zero_of_tr_star_mul_self <| by
    rw [(hx 0).1.isSelfAdjoint.star_eq, (hx 0).1.isIdempotentElem.eq, (hx 0).2.2.2, wB, sub_self,
      zero_div, Complex.ofReal_zero]
  have hy0 : y 0 = 0 := L.eq_zero_of_tr_star_mul_self <| by
    rw [(hy 0).1.isSelfAdjoint.star_eq, (hy 0).1.isIdempotentElem.eq, (hy 0).2.2.2, wB', sub_self,
      zero_div, Complex.ofReal_zero]
  have hyne : ∀ j, j ≠ 0 → y j ≠ 0 := fun j hj h0 => by
    obtain ⟨z, hz, hjz⟩ := hup' j hj
    have h := (hy j).2.2.2
    rw [show ((V' j).2.out.1 : 𝔄) - L.wenzl 1 ν ((V' j).2.out.1 : 𝔄) = 0 from h0, map_zero,
      eq_comm, Complex.ofReal_eq_zero, div_eq_zero_iff,
      ← up_spoke_vertex g' (k := k + 1) ((hlev' _).2 ⟨j, rfl⟩) (a := cheb L.modulus (k + 1)) (by
        rw [g'.level_eq_of_isChainOf hc₂ (by omega), Finset.sum_singleton, g'.adj_comm, hdown',
          Nat.cast_one, one_mul, g'.wt_chain_eq_cheb hc₂ (k + 1) (by omega)])] at h
    refine hjz ((g'.up_eq_zero_iff _).1 (h.resolve_right (pow_pos hd _).ne') z ?_)
    rw [hz, (hlev' _).2 ⟨j, rfl⟩]
  have hxm : ∀ i, x i ∈ L.alg 0 (k + 2 + 1) := fun i =>
    sub_mem (L.mem_alg_zero_of_le (by omega) (hPf.minimal i).1)
      ((hpair i 0).wenzlCorner (n := k + 2) (by omega)).minimal.1
  have hym : ∀ j, y j ∈ L.alg 0 (k + 2 + 1) := fun j =>
    sub_mem (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (hQf.minimal j).1)
      ((hpair 0 j).wenzlCorner_left (n := k + 2) (by omega)).minimal.1
  have habs : ∀ i, i ≠ 0 → ∀ z ∈ L.alg 0 (k + 2 + 1), ∃ r : ℂ, z * x i = r • x i := fun i hi => by
    refine exists_mul_sub_wenzl_eq_smul hV1 hPf.one_sub_sum_mem (X := X i hi) (hX1 i hi)
      (fun u hu => ?_) (fun W hW hadj => hXu i hi W hW hadj) (hxm i) (hx i).1 (hx i).2.1
      ((hpair i 0).r_sub_mul (by omega)) (hxne i hi) ?_
    · by_contra h0
      exact hu (hV ((hs (V u) (V i) (X i hi) (X i hi) ((hlev _).2 ⟨u, rfl⟩)
        ((hlev _).2 ⟨i, rfl⟩) (hX i hi) (hX i hi) h0 (fun h1 => by
          rw [hX1 i hi] at h1
          exact one_ne_zero h1)).1.2 rfl))
    · rw [(hx i).2.2.2, L.tr_out_eq_traceWeight, show (X i hi).1 = k + 3 from hX i hi, ← hXw i hi]
      rfl
  have hrest : 1 - (x 1 + x 2) ∈ L.basicIdeal (k + 2 + 1) := by
    have e : 1 - (x 1 + x 2) = (1 - ∑ i, (V i).2.out.1) +
        ∑ i, L.wenzl (k + 2) ν (V i).2.out.1 + x 0 := by
      simp only [hxdef, Fin.sum_univ_three]
      abel
    rw [e, hx0, add_zero]
    exact add_mem (L.basicIdeal_le_succ _ hPf.one_sub_sum_mem)
      (sum_mem fun i _ => ((hpair i 0).wenzlCorner (n := k + 2) (by omega)).mem_ideal)
  have hyy : y 1 * y 2 = 0 := by
    simp only [hydef]
    rw [← (hy 1).2.2.1, ← (hy 2).2.1]
    simp only [mul_assoc]
    rw [← mul_assoc ((V' 1).2.out.1 : 𝔄), hQf.orth 1 2 (by decide), zero_mul, mul_zero]
  -- the order of the dual branches
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 3), ∀ j, y (σ j) = x j := by
    rcases exists_perm_of_absorbing_pair (B := L.alg 0 (k + 2 + 1)) (x := ![x 1, x 2])
      (y := ![y 1, y 2]) (Fin.forall_fin_two.2 ⟨habs 1 (by decide), habs 2 (by decide)⟩)
      (Fin.forall_fin_two.2 ⟨(hy 1).1, (hy 2).1⟩) (Fin.forall_fin_two.2 ⟨hym 1, hym 2⟩) hyy
      (Fin.forall_fin_two.2 ⟨(hpair 0 1).s_sub_mul (by omega) _ hrest,
        (hpair 0 2).s_sub_mul (by omega) _ hrest⟩)
      (Fin.forall_fin_two.2 ⟨hyne 1 (by decide), hyne 2 (by decide)⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, fun j => by fin_cases j; exacts [hy0.trans hx0.symm, h1, h2]⟩
    · refine ⟨Equiv.swap 1 2, fun j => ?_⟩
      fin_cases j
      exacts [(congrArg y (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))).trans
        (hy0.trans hx0.symm), (congrArg y (Equiv.swap_apply_left _ _)).trans h2,
        (congrArg y (Equiv.swap_apply_right _ _)).trans h1]
  refine ⟨σ, fun j => ?_, fun i j => ?_⟩
  · have h := congrArg L.tr (hσ j)
    rw [hxdef, hydef, (hx j).2.2.2, (hy (σ j)).2.2.2, Complex.ofReal_inj,
      div_left_inj' (pow_pos hd _).ne', sub_left_inj] at h
    exact mul_left_cancel₀ hd.ne' h
  · rw [show ((V' (σ j)).2.out.1 : 𝔄) - L.wenzl 1 ν ((V' (σ j)).2.out.1 : 𝔄) = x j from hσ j]
    show L.tr (x i * x j) = _
    split_ifs with hij
    · subst hij
      rw [(hx i).1.isIdempotentElem.eq]
      exact (hx i).2.2.2
    · simp only [hxdef]
      rw [zero_div, Complex.ofReal_zero, ← (hx i).2.2.1, ← (hx j).2.1]
      simp only [mul_assoc]
      rw [← mul_assoc (V i).2.out.1, hPf.orth i j hij, zero_mul, mul_zero, map_zero]

end SmallIndexSubfactors
