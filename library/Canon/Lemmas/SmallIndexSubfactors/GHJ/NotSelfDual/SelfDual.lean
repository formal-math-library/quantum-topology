import Canon.Lemmas.SmallIndexSubfactors.GHJ.NotSelfDual.Algebra
import Canon.Lemmas.SmallIndexSubfactors.GHJ.NotSelfDual.BranchSums
import Canon.Lemmas.SmallIndexSubfactors.GHJ.NotSelfDual.Transfer
import Canon.Lemmas.Subfactor.Gap.ChainTrace

/-!
# A λ-lattice with both graphs 3311 is not isomorphic to its dual

Let the principal graph be a chain up to depth three, followed by three vertices of weights
`x + 1`, `x`, `x`, each joined to it by one edge, where the squared modulus is `x + 2` and
`x ^ 2 = 2 x + 2`. An isomorphism with the dual would make the pairing of the branch point a
symmetric block with the rows and moduli that `GHJ.false_of_symmetric_branch_block` forbids.

## Main results

* `SmallIndexSubfactors.GHJ.not_isomorphic_dual`: the lattice is not isomorphic to its dual.
-/

open LambdaLattice Complex

namespace SmallIndexSubfactors.GHJ

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The ends of the chains of a self-dual λ-lattice whose graph is a chain up to depth three. -/
private theorem isThreeChain_of_isChainOf (hg : L.wgraph.IsGraded L.modulus)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 4 c) {ψ : 𝔄 →⋆ₐ[ℂ] 𝔄}
    (h : IsSelfDualVia L ψ) : IsThreeChain L (c 3).2.out.1 (ψ (c 3).2.out.1) := by
  have htop := fun k (hk : k < 4) => L.isChainTop_of_isChainOf hc hk
  have h1 : (c 1).2.out.1 = 1 := by
    have := (htop 1 (by omega)).one_sub_mem
    rw [show L.basicIdeal 1 = ⊥ from L.basicIdeal_zero_add_one, Submodule.mem_bot,
      sub_eq_zero] at this
    exact this.symm
  have t1 : L.IsChainTop 1 1 := h1 ▸ htop 1 (by omega)
  have hone : (1 : 𝔄) ≠ 0 := L.isMinimalProjection_one.1.2.2.1
  have h2 : (c 2).2.out.1 = 1 - L.e 1 := by
    have h0 : L.tr (c 0).2.out.1 = 1 := by
      rw [L.tr_out_of_isChainOf hg hc (by omega : 0 < 4), GapArithmetic.cheb_zero, pow_zero,
        div_one, ofReal_one]
    rw [eq_sub_wenzl (k := 1) le_rfl (htop 0 (by omega)) t1 hone
      (htop 2 (by omega)).one_sub_mem (htop 2 (by omega)).mul_eq_zero', LambdaLattice.wenzl, h0,
      L.tr_one, one_div_one, one_smul, one_mul, mul_one]
  exact ⟨t1, h2 ▸ htop 2 (by omega), htop 3 (by omega),
    h.isDualChainTop_map (by omega) (htop 3 (by omega)), h.tr_map _,
    (L.isMinimalProjection_out (c 3) (hc.1 3 (by omega)).1).1.2.2.1⟩

/-- No self-duality has branches of these traces. -/
private theorem false_of_selfDual {x : ℝ} (hx : 1 < x) (hx2 : x ^ 2 = 2 * x + 2)
    (hd : L.modulus ^ 2 = x + 2) {ψ : 𝔄 →⋆ₐ[ℂ] 𝔄} (h : IsSelfDualVia L ψ) {ν F : 𝔄}
    (h3 : IsThreeChain L ν F) {p : Fin 3 → 𝔄}
    (hp : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) p)
    (hν : L.tr ν = (L.modulus : ℂ)⁻¹ ^ 2 * x)
    (htp : ∀ i, L.tr (p i) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ 2 * (![x + 1, x, x] i : ℝ)) : False := by
  set lam : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hlamdef
  set w : Fin 3 → ℝ := ![x + 1, x, x] with hw
  have hlam : lam ≠ 0 := L.inv_modulus_sq_ne_zero
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hw0 : ∀ i, 0 < w i := fun i => by
    fin_cases i <;> simp only [hw] <;> norm_num <;> linarith
  -- the permutation of the square
  choose π hπ using h.exists_map_map_eq_shift hp
  have hπw : ∀ i, w (π i) = w i := fun i => by
    have e : L.tr (p (π i)) = L.tr (p i) := by rw [← L.tr_shift, ← hπ i, h.tr_map, h.tr_map]
    rw [htp, htp] at e
    exact_mod_cast mul_left_cancel₀ (pow_ne_zero 2 hlam) e
  have hπinj : Function.Injective π := fun i k hik => by
    by_contra hne
    have e : p i = p k := h.injective (h.injective (by rw [hπ, hπ, hik]))
    exact (hp.minimal i).2.2.1 (by
      conv_lhs => rw [← (hp.minimal i).2.1.isIdempotentElem.eq]
      conv_lhs => arg 2; rw [e]
      exact hp.orth i k hne)
  have hπ0 : π 0 = 0 := by
    have h0 := hπw 0
    generalize π 0 = l at h0 ⊢
    fin_cases l <;> simp_all
  -- the pairing and its symmetry
  set K : Fin 3 → Fin 3 → ℂ := fun v u => pairing L (p v) (ψ (p u)) with hK
  have hT : ∀ v u, K v u = K (π u) v := fun v u => h.pairing_map hp (hπ u) v
  have hsym : ∀ v u, K v u = K u v := by
    have h0 : ∀ v, K v 0 = K 0 v := fun v => by rw [hT v 0, hπ0]
    have h12 : K 1 2 = K 2 1 := by
      have h2 : π 2 ≠ 0 := fun e => absurd (hπinj (e.trans hπ0.symm)) (by decide)
      have h1 : π 1 ≠ 0 := fun e => absurd (hπinj (e.trans hπ0.symm)) (by decide)
      have h12' : π 1 ≠ π 2 := fun e => absurd (hπinj e) (by decide)
      have hcase : π 1 = 1 ∧ π 2 = 2 ∨ π 1 = 2 ∧ π 2 = 1 := by
        revert h1 h2 h12'
        generalize π 1 = a
        generalize π 2 = b
        revert a b
        decide
      rcases hcase with ⟨-, hb⟩ | ⟨ha, hb⟩
      · rw [hT 1 2, hb]
      · rw [hT 1 2, hb]
        conv_lhs => rw [hT 1 1, ha]
    intro v u
    fin_cases v <;> fin_cases u
    exacts [rfl, (h0 1).symm, (h0 2).symm, h0 1, rfl, h12, h0 2, h12.symm, rfl]
  -- properties of the images
  have qmem : ∀ u, ψ (p u) ∈ L.alg 1 5 := fun u => h.mem 0 4 _ (hp.minimal u).1
  have qproj : ∀ u, IsStarProjection (ψ (p u)) := fun u =>
    ⟨(hp.minimal u).2.1.isIdempotentElem.map ψ, (hp.minimal u).2.1.isSelfAdjoint.map ψ⟩
  have qne : ∀ u, ψ (p u) ≠ 0 := fun u h0 =>
    (hp.minimal u).2.2.1 (h.injective (h0.trans (map_zero ψ).symm))
  have qtr : ∀ u, L.tr (ψ (p u)) = lam ^ 2 * (w u : ℂ) := fun u => by rw [h.tr_map, htp]
  have qJ := fun u => h.map_mul_eq_zero hp u
  have hJ' : ∀ j ∈ L.basicIdeal 4, j * ∑ i, p i = 0 := fun j hj => by
    have := congrArg star (hp.sum_mul_eq_zero (L.star_mem_basicIdeal hj))
    rwa [star_mul, star_star, hp.isStarProjection_sum.isSelfAdjoint.star_eq, star_zero] at this
  -- the rows
  have hrow : ∀ v, ∑ u, K v u = -(lam ^ 4 * L.tr (p v) / L.tr ν) := by
    intro v
    rw [Finset.sum_congr rfl fun u _ => hsym v u, ← h.tr_map (p v),
      ← h3.pairing_of_one_sub_mem hp.one_sub_sum_mem hJ' (qmem v) (qproj v) (qJ v)]
    simp only [hK, pairing, ← map_sum, Finset.mul_sum, Finset.sum_mul]
  have hmod : ∀ v u, w u = x → (normSq (K v u) : ℂ) = lam ^ 10 * (w v : ℂ) ^ 2 := by
    intro v u hu
    rw [hK, h3.normSq_pairing ⟨h3.top, h3.dualTop, (hp.minimal v).1, (hp.minimal v).2.1,
      (hp.minimal v).2.2.1, fun j hj => hp.mul_ideal v hj, hp.absorb v, qmem u, qproj u, qne u,
      qJ u, h.map_absorb hp u⟩ (by rw [qtr, hu, hν, hlamdef]; ring), htp v, ← hlamdef]
    ring
  have hsum : 1 - ∑ u, ψ (p u) ∈ L.dualIdeal 4 := by
    have := h.map_mem_dualIdeal (by omega) hp.one_sub_sum_mem
    rwa [map_sub, map_one, map_sum] at this
  have horth : ∀ i k, i ≠ k → ψ (p i) * ψ (p k) = 0 := fun i k hik => by
    rw [← map_mul, hp.orth i k hik, map_zero]
  have hP0 : ∑ i, p i ≠ 0 := fun h0 => (hp.minimal 0).2.2.1 (by rw [← hp.sum_mul 0, h0, zero_mul])
  -- the inner products of rows
  have hP : L.tr (∑ i, p i) = lam ^ 2 * (3 * x + 1 : ℝ) := by
    rw [map_sum, Fin.sum_univ_three, htp, htp, htp]
    simp [hw]
    ring
  have hinner : ∀ v, v ≠ 0 → ∑ u, (starRingEnd ℂ) (K 0 u) * K v u / L.tr (ψ (p u)) =
      (lam ^ 8 / L.tr ν ^ 2 - lam ^ 5) * (L.tr (p 0) * L.tr (p v)) / L.tr (∑ i, p i) := by
    intro v hv
    exact h3.sum_conj_pairing_mul hp.one_sub_sum_mem (sum_mem fun i _ => (hp.minimal i).1)
      hp.isStarProjection_sum hP0 (fun t ht => hp.sum_mul_eq_zero ht) (hp.minimal 0).1
      (hp.minimal 0).2.1 (fun t ht => hp.mul_ideal 0 ht) (hp.minimal v).1
      (hp.orth 0 v (Ne.symm hv)) (hp.sum_mul v) qmem qproj qne horth qJ
      (fun u => h.map_absorb hp u) hsum (hrow v)
  -- normalise
  set b : Fin 3 → Fin 3 → ℂ := fun v u => K v u / lam ^ 5 with hb
  have hKb : ∀ v u, K v u = lam ^ 5 * b v u := fun v u => by
    rw [hb]
    field_simp
  have hlamR : lam = ((L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := L.inv_modulus_sq_eq_ofReal
  have hbmod : ∀ v u, w u = x → normSq (b v u) = w v ^ 2 := fun v u hu => by
    have e := hmod v u hu
    rw [hKb, normSq_mul, hlamR, ← ofReal_pow, normSq_ofReal] at e
    have e2 : (L.modulus⁻¹ ^ 2) ^ 5 * (L.modulus⁻¹ ^ 2) ^ 5 * normSq (b v u) =
        (L.modulus⁻¹ ^ 2) ^ 10 * w v ^ 2 := by exact_mod_cast e
    refine mul_left_cancel₀ (pow_ne_zero 10 (pow_ne_zero 2 (inv_ne_zero L.modulus_pos.ne'))) ?_
    linear_combination e2
  have hbrow : ∀ v, ∑ u, b v u = -((w v : ℂ) / x) := fun v => by
    have e := hrow v
    simp only [hKb, ← Finset.mul_sum, htp, hν] at e
    refine mul_left_cancel₀ (pow_ne_zero 5 hlam) (e.trans ?_)
    field_simp
  have hlx : lam * (x + 2 : ℂ) = 1 := by
    rw [hlamdef, show ((x : ℂ) + 2) = (L.modulus : ℂ) ^ 2 by exact_mod_cast hd.symm, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 (ofReal_ne_zero.2 L.modulus_pos.ne'))]
  have hbinner : ∀ v, v ≠ 0 → w v = x →
      ∑ u, (starRingEnd ℂ) (b 0 u) * b v u / (w u : ℂ) = -(((x + 1 : ℝ) : ℂ) ^ 2 / x) := by
    intro v hv hvx
    have e := hinner v hv
    have hl : (starRingEnd ℂ) lam = lam := by rw [hlamR, conj_ofReal]
    simp only [hKb, qtr, map_mul, map_pow, hl, hP, hν, htp, hvx] at e
    have e1 : ∑ u, (starRingEnd ℂ) (b 0 u) * b v u / (w u : ℂ) =
        (lam ^ 8)⁻¹ * ∑ u, lam ^ 5 * (starRingEnd ℂ) (b 0 u) * (lam ^ 5 * b v u) /
          (lam ^ 2 * (w u : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have := ofReal_ne_zero.2 (hw0 u).ne'
      field_simp
    rw [e1, e, show w 0 = x + 1 by simp [hw]]
    have hx3 : (x : ℂ) ^ 2 = 2 * x + 2 := by exact_mod_cast hx2
    have h31 : ((3 * x + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    have key : (x : ℂ) ^ 2 - lam = lam * ((3 * x + 1) * (x + 1)) := by
      linear_combination -(x : ℂ) ^ 2 * hlx + lam * x * hx3 + lam * hx3
    clear_value lam
    push_cast at h31 ⊢
    field_simp
    rw [div_eq_iff (fun h0 => h31 (by linear_combination h0))]
    linear_combination (-(x : ℂ) - 1) * key
  have s0 := hbrow 0
  have s1 := hbrow 1
  have s2 := hbrow 2
  have i1 := hbinner 1 (by decide) (by simp [hw])
  have i2 := hbinner 2 (by decide) (by simp [hw])
  have hbsym : ∀ v u, b v u = b u v := fun v u => by simp only [hb, hsym v u]
  simp only [Fin.sum_univ_three, hbsym 1 0, hbsym 2 0, hbsym 2 1] at s0 s1 s2 i1 i2
  have hw1 : w 1 = x := by simp [hw]
  have hw2 : w 2 = x := by simp [hw]
  have hwa : w 0 = x + 1 := by simp [hw]
  rw [hwa] at s0
  rw [hw1, div_self hxc] at s1
  rw [hw2, div_self hxc] at s2
  rw [hwa, hw1, hw2] at i1 i2
  refine false_of_symmetric_branch_block (a := x + 1) hx rfl (u := b 0 1) (v := b 0 2)
    (z := b 0 0) (p := b 1 1) (q := b 1 2) (s := b 2 2) ?_ ?_ ?_ s0 s1 s2 i1 i2
  · rw [hbmod 0 1 hw1, hwa]
  · rw [hbmod 0 2 hw2, hwa]
  · rw [hbmod 1 2 hw2, hw1]

/-- **No self-duality.** A λ-lattice whose principal graph is a chain up to depth three followed
by three vertices of the weights of 3311 is not isomorphic to its dual. -/
theorem not_isomorphic_dual (L : LambdaLattice 𝔄) (hg : L.wgraph.IsGraded L.modulus) {x : ℝ}
    (hx : 1 < x) (hx2 : x ^ 2 = 2 * x + 2) (hd : L.modulus ^ 2 = x + 2)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 4 c) (P : Fin 3 → L.PrincipalVertex)
    (hP : Function.Injective P) (hlev : ∀ w, L.wgraph.depth w = 4 ↔ ∃ i, w = P i)
    (hadj : ∀ i, L.wgraph.adj (c 3) (P i) = 1)
    (hwt : ∀ i, L.wgraph.wt (P i) = ![x + 1, x, x] i) : ¬ L.Isomorphic L.dual := by
  intro hiso
  obtain ⟨ψ, hψ⟩ := exists_isSelfDualVia hiso
  have hd0 : (L.modulus : ℂ) ≠ 0 := ofReal_ne_zero.2 L.modulus_pos.ne'
  refine false_of_selfDual hx hx2 hd hψ (isThreeChain_of_isChainOf hg hc hψ)
    (isBranchFamily_out hc hP (fun w => by rw [hlev]; exact exists_congr fun _ => eq_comm) hadj) ?_
    fun i => ?_
  · have hchain : GapArithmetic.cheb L.modulus 3 = L.modulus * x := by
      rw [GapArithmetic.cheb_add_two, GapArithmetic.cheb_two, GapArithmetic.cheb_one]
      linear_combination L.modulus * hd
    rw [L.tr_out_of_isChainOf hg hc (by omega : 3 < 4), hchain]
    push_cast
    field_simp
  · have hdep : (P i).1 = 4 := (hlev _).2 ⟨i, rfl⟩
    have hw : L.traceWeight (P i) = ![x + 1, x, x] i := hwt i
    rw [L.tr_out_eq_traceWeight, hdep, hw]
    push_cast
    field_simp

end SmallIndexSubfactors.GHJ
