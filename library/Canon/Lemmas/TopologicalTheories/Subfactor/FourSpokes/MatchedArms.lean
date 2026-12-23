import Canon.Lemmas.SmallIndexSubfactors.Obstructions.MatchedBranches

/-!
# The parts of the branches off the ideal at a stable quadruple point with three children

Let both principal graphs be chains up to depth `n - 1` with three simple branches at depth `n`,
each with an edge up on both sides, and let the graph be stable at `n`. The part of a branch off
the ideal of the next level spans the line of its child, and the parts of the dual branches are
orthogonal projections in the algebra of these three lines. So they are the same projections: the
branches of the two graphs correspond with equal weights.

## Main results

* `FarTopology.Subf.exists_perm_of_absorbing`: orthogonal projections in an algebra of lines.
* `FarTopology.Subf.exists_matched_arms`: the correspondence.
-/

open LambdaLattice Subfactor.Gap GapArithmetic SmallIndexSubfactors

namespace FarTopology.Subf

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- Let the lines of the nonzero `x i` absorb `B` from the left. Nonzero orthogonal projections
`y j` of `B`, as many as the lines and killing `1 - ∑ x i`, are the `x i` in some order. -/
theorem exists_perm_of_absorbing {ι : Type*} [Fintype ι] {B : StarSubalgebra ℂ 𝔄}
    {x y : ι → 𝔄} (hx0 : ∀ i, x i ≠ 0) (hxB : ∀ i, ∀ z ∈ B, ∃ c : ℂ, z * x i = c • x i)
    (hy : ∀ j, IsStarProjection (y j)) (hyB : ∀ j, y j ∈ B)
    (hyy : ∀ i j, i ≠ j → y i * y j = 0) (hker : ∀ j, y j * (1 - ∑ i, x i) = 0)
    (hy0 : ∀ j, y j ≠ 0) : ∃ σ : Equiv.Perm ι, ∀ i, y (σ i) = x i := by
  classical
  have key : ∀ j i, y j * x i = 0 ∨ y j * x i = x i := fun j i => by
    obtain ⟨c, hc⟩ := hxB i (y j) (hyB j)
    have h1 : (c * c - c) • x i = 0 := by
      rw [sub_smul, mul_smul, ← hc, ← mul_smul_comm, ← hc, ← mul_assoc,
        (hy j).isIdempotentElem.eq, sub_self]
    rcases mul_eq_zero.1 (show c * (c - 1) = 0 by
      linear_combination (smul_eq_zero.1 h1).resolve_right (hx0 i)) with h | h
    · exact .inl (by rw [hc, h, zero_smul])
    · exact .inr (by rw [hc, sub_eq_zero.1 h, one_smul])
  have hsum : ∀ j, y j = ∑ i, y j * x i := fun j => by
    rw [← Finset.mul_sum]
    exact sub_eq_zero.1 (by simpa [mul_sub] using hker j)
  have hex : ∀ j, ∃ i, y j * x i = x i := fun j => by
    by_contra h
    push Not at h
    exact hy0 j ((hsum j).trans (Finset.sum_eq_zero fun i _ => (key j i).resolve_right (h i)))
  choose f hf using hex
  have hone : ∀ j l i, y j * x i = x i → y l * x i = x i → j = l := fun j l i hj hl => by
    by_contra hjl
    refine hx0 i ?_
    rw [← hj, ← hl, ← mul_assoc, hyy j l hjl, zero_mul]
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.1 fun j l h =>
    hone j l (f j) (hf j) (h ▸ hf l)
  have hline : ∀ j, y j = x (f j) := fun j => by
    rw [hsum j, Finset.sum_eq_single (f j) (fun i _ hne => (key j i).resolve_right fun h => ?_)
      (fun h => absurd (Finset.mem_univ _) h), hf]
    obtain ⟨l, rfl⟩ := hbij.2 i
    exact hne (congrArg f (hone l j (f l) (hf l) h))
  exact ⟨(Equiv.ofBijective f hbij).symm, fun i => by
    rw [hline, Equiv.ofBijective_apply_symm_apply f hbij i]⟩

variable (L : LambdaLattice 𝔄)

/-- **The branches of the two graphs correspond.** Up to their order the parts off the ideal
agree, so the weights do and the parts pair diagonally. -/
theorem exists_matched_arms (hst : L.IsStandard) {k : ℕ} {c₁ : ℕ → L.PrincipalVertex}
    {c₂ : ℕ → L.dual.PrincipalVertex} (hc₁ : L.wgraph.IsChainOf (k + 2) c₁)
    (hc₂ : L.dual.wgraph.IsChainOf (k + 2) c₂) {V : Fin 3 → L.PrincipalVertex}
    {V' : Fin 3 → L.dual.PrincipalVertex} (hV : Function.Injective V)
    (hV' : Function.Injective V') (hlev : ∀ w, L.wgraph.depth w = k + 2 ↔ ∃ i, V i = w)
    (hlev' : ∀ w, L.dual.wgraph.depth w = k + 2 ↔ ∃ i, V' i = w)
    (hdown : ∀ i, L.wgraph.adj (c₁ (k + 1)) (V i) = 1)
    (hdown' : ∀ i, L.dual.wgraph.adj (c₂ (k + 1)) (V' i) = 1)
    (hup : ∀ i, ∃ y, L.wgraph.depth y = k + 2 + 1 ∧ L.wgraph.adj (V i) y ≠ 0)
    (hup' : ∀ i, ∃ y, L.dual.wgraph.depth y = k + 2 + 1 ∧ L.dual.wgraph.adj (V' i) y ≠ 0)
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
  choose X hX hX1 hXu hXw using fun i => exists_child_of_stable g (k := k + 1) hc₁ hs
    ((hlev _).2 ⟨i, rfl⟩) (hdown i) (hup i)
  have hxne : ∀ i, x i ≠ 0 := fun i h0 => by
    have h := (hx i).2.2.2
    rw [show (V i).2.out.1 - L.wenzl (k + 2) ν (V i).2.out.1 = 0 from h0, map_zero, eq_comm,
      Complex.ofReal_eq_zero, div_eq_zero_iff, ← hXw i] at h
    exact h.elim (g.wt_pos _).ne' (pow_pos hd _).ne'
  have hyne : ∀ j, y j ≠ 0 := fun j h0 => by
    obtain ⟨z, hz, hjz⟩ := hup' j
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
  have habs : ∀ i, ∀ z ∈ L.alg 0 (k + 2 + 1), ∃ r : ℂ, z * x i = r • x i := fun i => by
    refine exists_mul_sub_wenzl_eq_smul hV1 hPf.one_sub_sum_mem (X := X i) (hX1 i)
      (fun u hu => ?_) (fun W hW hadj => hXu i W hW hadj) (hxm i) (hx i).1 (hx i).2.1
      ((hpair i 0).r_sub_mul (by omega)) (hxne i) ?_
    · by_contra h0
      exact hu (hV ((hs (V u) (V i) (X i) (X i) ((hlev _).2 ⟨u, rfl⟩)
        ((hlev _).2 ⟨i, rfl⟩) (hX i) (hX i) h0 (fun h1 => by
          rw [hX1 i] at h1
          exact one_ne_zero h1)).1.2 rfl))
    · rw [(hx i).2.2.2, L.tr_out_eq_traceWeight, show (X i).1 = k + 3 from hX i, ← hXw i]
      rfl
  have hrest : 1 - ∑ i, x i ∈ L.basicIdeal (k + 2 + 1) := by
    have e : 1 - ∑ i, x i = (1 - ∑ i, (V i).2.out.1) +
        ∑ i, L.wenzl (k + 2) ν (V i).2.out.1 := by
      simp only [hxdef, Finset.sum_sub_distrib]
      abel
    rw [e]
    exact add_mem (L.basicIdeal_le_succ _ hPf.one_sub_sum_mem)
      (sum_mem fun i _ => ((hpair i 0).wenzlCorner (n := k + 2) (by omega)).mem_ideal)
  have hyy : ∀ i j, i ≠ j → y i * y j = 0 := fun i j hij => by
    simp only [hydef]
    rw [← (hy i).2.2.1, ← (hy j).2.1]
    simp only [mul_assoc]
    rw [← mul_assoc ((V' i).2.out.1 : 𝔄), hQf.orth i j hij, zero_mul, mul_zero]
  obtain ⟨σ, hσ⟩ := exists_perm_of_absorbing (B := L.alg 0 (k + 2 + 1)) hxne habs
    (fun j => (hy j).1) hym hyy (fun j => (hpair 0 j).s_sub_mul (by omega) _ hrest) hyne
  refine ⟨σ, fun j => ?_, fun i j => ?_⟩
  · have h : L.tr (((V' (σ j)).2.out.1 : 𝔄) - L.wenzl 1 ν ((V' (σ j)).2.out.1 : 𝔄)) =
        L.tr ((V j).2.out.1 - L.wenzl (k + 2) ν (V j).2.out.1) := congrArg L.tr (hσ j)
    rw [(hx j).2.2.2, (hy (σ j)).2.2.2, Complex.ofReal_inj,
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

end FarTopology.Subf
