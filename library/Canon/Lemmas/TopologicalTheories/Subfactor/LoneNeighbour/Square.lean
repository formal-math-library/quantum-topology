import Canon.Lemmas.SmallIndexSubfactors.Obstructions.CrossedNeighbours
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.MatchedBranches
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.NoInfiniteTail

/-!
# A branch with neighbours in common with one dual branch only

Let the principal graphs of a standard λ-lattice and of its dual be chains up to depth `n - 1`
with simple branches at depth `n`, and let a branch `P` of the first graph have no common
neighbour one depth up, through a twisted edge, with a dual branch other than `Q`. Then the part
of `P` off its Wenzl corner lies below that of `Q`, so all of it counts in the overlap of the two
branches, and what is left for the two corners is not negative: with `v` the weight of the end of
the chain and `a`, `b` those of `P` and `Q` this reads `v * (d * a - v) ≤ a * b`.

## Main results

* `FarTopology.Subf.mul_sub_le_of_forall_mul_twistedAdj_eq_zero`: the inequality.
-/

open LambdaLattice Subfactor.Gap GapArithmetic SmallIndexSubfactors Module

namespace FarTopology.Subf

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **A branch that sees one dual branch.** If among simple branches of a common branch point the
branch `P i` has no common neighbour one depth up with a dual branch other than `Q j₀`, then
`v * (d * wt (P i) - v) ≤ wt (P i) * wt (Q j₀)`, with `v` the weight of the end of the chain. -/
theorem mul_sub_le_of_forall_mul_twistedAdj_eq_zero (L : LambdaLattice 𝔄) (hst : L.IsStandard)
    {k : ℕ} {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    (hc₁ : L.wgraph.IsChainOf (k + 2) c₁) (hc₂ : L.dual.wgraph.IsChainOf (k + 2) c₂)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {P : ι → L.PrincipalVertex}
    {Q : κ → L.dual.PrincipalVertex} (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hlev : ∀ w, L.wgraph.depth w = k + 2 ↔ ∃ i, P i = w)
    (hlev' : ∀ w, L.dual.wgraph.depth w = k + 2 ↔ ∃ j, Q j = w)
    (hadj : ∀ i, L.wgraph.adj (c₁ (k + 1)) (P i) = 1)
    (hadj' : ∀ j, L.dual.wgraph.adj (c₂ (k + 1)) (Q j) = 1) (i : ι) (j₀ : κ)
    (hno : ∀ j, j ≠ j₀ → ∀ y, L.wgraph.depth y = k + 3 →
      L.wgraph.adj (P i) y * twistedAdj L (Q j) y = 0) :
    cheb L.modulus (k + 1) * (L.modulus * L.wgraph.wt (P i) - cheb L.modulus (k + 1)) ≤
      L.wgraph.wt (P i) * L.dual.wgraph.wt (Q j₀) := by
  classical
  have g := L.isGraded_wgraph hst
  have g' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  have hd := L.modulus_pos
  have hPn : (P i).1 = k + 2 := (hlev _).2 ⟨i, rfl⟩
  have hQn : ∀ j, (Q j).1 = k + 2 := fun j => (hlev' _).2 ⟨j, rfl⟩
  have hPf := isBranchFamily_out hc₁ hP hlev hadj
  have hQf := isBranchFamily_coe_out hc₂ hQ hlev' hadj'
  set ν := (c₁ (k + 1)).2.out.1 with hνdef
  set F : 𝔄 := ((c₂ (k + 1)).2.out.1 : 𝔄) with hFdef
  have hν : L.IsChainTop (k + 2 - 1) ν := L.isChainTop_of_isChainOf hc₁ (by omega)
  have hF : L.dual.IsChainTop (k + 1) (c₂ (k + 1)).2.out.1 :=
    L.dual.isChainTop_of_isChainOf hc₂ (by omega)
  have hFd : L.IsDualChainTop (k + 2 - 1) F := IsChainTop.isDualChainTop L hF
  have hpair := IsBranchFamily.isBranchPair hν hFd hPf hQf i
  have hn : 2 ≤ k + 2 := by omega
  set x := (P i).2.out.1 - L.wenzl (k + 2) ν (P i).2.out.1 with hxdef
  set y : κ → 𝔄 := fun j => ((Q j).2.out.1 : 𝔄) - L.wenzl 1 ν ((Q j).2.out.1 : 𝔄) with hydef
  -- the part of `P i` meets one part of a dual branch only
  have hxy : ∀ j, j ≠ j₀ → x * y j = 0 := by
    intro j hj
    by_contra hne
    have hb := hpair j
    have W := hb.wenzlCorner hn
    have W' := hb.wenzlCorner_left hn
    have hp1 := L.alg_mono 0 (k + 2) 0 (k + 2 + 1) le_rfl (Nat.le_succ _) hb.r_mem
    have hs1 := L.alg_mono 1 (k + 2 + 1) 0 (k + 2 + 1) (Nat.zero_le 1) le_rfl hb.s_mem
    obtain ⟨z, hz, e1, e2⟩ := L.exists_vertex_of_mul_ne_zero hp1 hs1
      (sub_mem hp1 W.minimal.1) (sub_mem hs1 W'.minimal.1)
      (W'.minimal.2.1.sub_of_mul_eq_right hb.s_proj W'.mul_left)
      (by rw [mul_sub, hb.r_proj.isIdempotentElem.eq, W.mul_left])
      (by rw [mul_sub, hb.s_proj.isIdempotentElem.eq, W'.mul_left]) (hb.s_sub_mul hn) hne
    refine Nat.mul_ne_zero e1 e2 ?_
    rw [← twistedAdj_eq_of_succ L (hQn j) hz, ← L.adj_eq_finrank_corner hPn hz]
    exact hno j hj z hz
  -- so it lies below that part
  have hxx : x * y j₀ = x := by
    have hsum : x * (1 - ∑ j, ((Q j).2.out.1 : 𝔄)) = 0 := (hpair j₀).r_sub_mul hn _
      (L.dualIdeal_le_basicIdeal_succ _ hQf.one_sub_sum_mem)
    have hys : ∀ j, x * y j = x * ((Q j).2.out.1 : 𝔄) := fun j => by
      rw [hydef, mul_sub, (hpair j).r_sub_mul hn _ ((hpair j).wenzlCorner_left hn).mem_ideal,
        sub_zero]
    rw [mul_sub, mul_one, sub_eq_zero, Finset.mul_sum, Finset.sum_eq_single j₀
      (fun j _ hj => by rw [← hys, hxy j hj]) (fun h => absurd (Finset.mem_univ _) h)] at hsum
    rw [hys, ← hsum]
  -- the traces
  have tν : L.tr ν = ((cheb L.modulus (k + 1) / L.modulus ^ (k + 1) : ℝ) : ℂ) := by
    rw [hνdef, L.tr_out_of_isChainOf g hc₁ (by omega)]
  have tF : L.tr F = ((cheb L.modulus (k + 1) / L.modulus ^ (k + 1) : ℝ) : ℂ) := by
    rw [hFdef, L.tr_coe_out_of_isChainOf g' hc₂ (by omega)]
  have tp : L.tr (P i).2.out.1 = ((L.wgraph.wt (P i) / L.modulus ^ (k + 2) : ℝ) : ℂ) := by
    rw [L.tr_out_eq_traceWeight, hPn]
    rfl
  have ts : L.tr ((Q j₀).2.out.1 : 𝔄) =
      ((L.dual.wgraph.wt (Q j₀) / L.modulus ^ (k + 2) : ℝ) : ℂ) := by
    rw [L.tr_coe_out_eq_traceWeight, hQn]
    rfl
  have tx := (sub_wenzlCorner L (hPf.minimal i).2.1 ((hpair j₀).wenzlCorner hn) tν tp).2.2.2
  obtain ⟨t, ht, htr⟩ := exists_tr_mul_eq_of_isStarProjection (L := L)
    ((hpair j₀).wenzlCorner hn).minimal.2.1 ((hpair j₀).wenzlCorner_left hn).minimal.2.1
  rw [tr_wenzl_mul_wenzl hn (hpair j₀), tp, ts, tF] at htr
  have hv : 0 < cheb L.modulus (k + 1) :=
    (g.wt_pos (c₁ (k + 1))).trans_eq (g.wt_chain_eq_cheb hc₁ (k + 1) (by omega))
  have key : L.tr (x * y j₀) = _ := congrArg L.tr hxx |>.trans tx
  rw [key, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.ofReal_inj] at htr
  have h0 : 0 ≤ t := ht
  rw [← htr, show ∀ a b v : ℝ, a / L.modulus ^ (k + 2) * (b / L.modulus ^ (k + 2)) /
      (v / L.modulus ^ (k + 1)) - (L.modulus * a - v) / L.modulus ^ (k + 3) =
      (a * b / v - (L.modulus * a - v)) / L.modulus ^ (k + 3) from fun a b v => by
    field_simp
    ring, le_div_iff₀ (pow_pos hd _), zero_mul, sub_nonneg, le_div_iff₀ hv] at h0
  linarith

end FarTopology.Subf
