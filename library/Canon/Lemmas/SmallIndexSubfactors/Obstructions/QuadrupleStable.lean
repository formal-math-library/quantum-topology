import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleTenEleven
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Spokes

/-!
# Stable quadruple points with one short arm on both sides

At index five let both principal graphs be chains up to a depth `n`, both have three vertices
there, one of them univalent, and both be stable at `n`. Then `n = 4`: for `n = 6` the weights are
`8`, `10`, `11` on both sides and the square at the branch point excludes them. These are the
weeds with a stable quadruple point and their one closed extension.

## Main results

* `SmallIndexSubfactors.false_of_stable_quadruple_pair`: there is no such lattice for `n ≠ 4`.
-/

open GapArithmetic LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- In a graded graph of eigenvalue `√5` with a univalent vertex at depth `6` behind a chain,
that vertex has weight `8`. -/
private theorem wt_eq_eight {V : Type*} {G : WGraph V} (g : G.IsGraded √5) {c : ℕ → V}
    (hc : G.IsChainOf 6 c) {A : V} (hA : G.depth A = 6) (hd : G.adj (c 5) A = 1)
    (hup : ∀ y, G.depth y = 7 → G.adj A y = 0) : G.wt A = 8 := by
  have h := modulus_mul_wt_of_isLeaf g hc (by norm_num) hA hd hup
  rw [g.wt_chain_eq_cheb hc 5 (by norm_num)] at h
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have e : cheb √5 5 = √5 * 8 := by
    simp only [cheb_add_two, zero_add, cheb_zero, cheb_one]
    linear_combination (√5 * (√5 * √5 + 1)) * h5
  rw [e] at h
  exact mul_left_cancel₀ (Real.sqrt_ne_zero'.2 (by norm_num)) h

/-- The vertex above a branch of weight `w` at a stable depth `6` has weight `√5 w - 8 √5`. -/
private theorem wt_above {V : Type*} {G : WGraph V} (g : G.IsGraded √5) {c : ℕ → V}
    (hc : G.IsChainOf 6 c) (hs : IsStableDepth G 6) {R y : V} (hR : G.depth R = 6)
    (hd : G.adj (c 5) R = 1) (hy : G.depth y = 7) (hRy : G.adj R y ≠ 0) :
    G.wt y = (G.wt R - 8) * √5 := by
  have h := g.up_add_sum_level (hR : G.depth R = 5 + 1)
  rw [g.level_eq_of_isChainOf hc (by norm_num : 5 < 6), Finset.sum_singleton, g.adj_comm, hd,
    Nat.cast_one, one_mul, g.wt_chain_eq_cheb hc 5 (by norm_num), WGraph.up, hR,
    Finset.sum_eq_single_of_mem y (g.mem_level.2 hy)] at h
  · rw [(hs R R y y hR hR hy hy hRy hRy).2] at h
    have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    have e : cheb √5 5 = 8 * √5 := by
      simp only [cheb_add_two, zero_add, cheb_zero, cheb_one]
      linear_combination (√5 * (√5 * √5 + 1)) * h5
    rw [e, Nat.cast_one, one_mul] at h
    linarith
  · intro z hz hzy
    by_contra h0
    have hz0 : G.adj R z ≠ 0 := fun h1 => h0 (by rw [h1, Nat.cast_zero, zero_mul])
    exact hzy ((hs R R z y hR hR (g.mem_level.1 hz) hy hz0 hRy).1.1 rfl)

/-- **Stable quadruple points with one short arm on both sides.** Let a standard λ-lattice have
modulus `√5`, let both principal graphs be chains up to depth `n ≥ 2` with three vertices of
depth `n`, each joined to the chain by one edge, one of them univalent, and let both be stable at
`n`. Then `n = 4`. -/
theorem false_of_stable_quadruple_pair (L : LambdaLattice 𝔄) (hst : L.IsStandard)
    (hd : L.modulus = √5) {n : ℕ} (hn : 2 ≤ n) (hn4 : n ≠ 4) {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf n c)
    (hc' : L.dual.wgraph.IsChainOf n c') {B P Q : L.PrincipalVertex}
    {B' P' Q' : L.dual.PrincipalVertex} (hBP : B ≠ P) (hBQ : B ≠ Q) (hPQ : P ≠ Q)
    (hlev : ∀ w, L.wgraph.depth w = n ↔ w = B ∨ w = P ∨ w = Q)
    (hdown : ∀ w, L.wgraph.depth w = n → L.wgraph.adj (c (n - 1)) w = 1)
    (hB : ∀ y, L.wgraph.depth y = n + 1 → L.wgraph.adj B y = 0)
    (hBP' : B' ≠ P') (hBQ' : B' ≠ Q') (hPQ' : P' ≠ Q')
    (hlev' : ∀ w, L.dual.wgraph.depth w = n ↔ w = B' ∨ w = P' ∨ w = Q')
    (hdown' : ∀ w, L.dual.wgraph.depth w = n → L.dual.wgraph.adj (c' (n - 1)) w = 1)
    (hB' : ∀ y, L.dual.wgraph.depth y = n + 1 → L.dual.wgraph.adj B' y = 0)
    (h : IsStableDepth L.wgraph n) (h' : IsStableDepth L.dual.wgraph n) : False := by
  classical
  have hBd := (hlev B).2 (Or.inl rfl)
  have hPd := (hlev P).2 (Or.inr (Or.inl rfl))
  have hQd := (hlev Q).2 (Or.inr (Or.inr rfl))
  obtain ⟨g, hall, hall', N, hN, hN'⟩ := stable_pair_ends hst hd hn hc hBP hBd hPd h h'
  have g' := L.dual.isGraded_wgraph (L.dual_isStandard hst)
  rw [L.dual_modulus, hd] at g'
  rcases weights_of_stable_arms g hn hall hN hc hBP hBQ hPQ hlev hdown hB with
    ⟨h4, -⟩ | ⟨rfl, hw⟩
  · exact hn4 h4
  rcases weights_of_stable_arms g' hn hall' hN' hc' hBP' hBQ' hPQ' hlev' hdown' hB' with
    ⟨h4, -⟩ | ⟨-, hw'⟩
  · exact hn4 h4
  obtain ⟨T, E, hT, hE, wT, wE, hcov⟩ : ∃ T E, L.wgraph.depth T = 6 ∧ L.wgraph.depth E = 6 ∧
      L.wgraph.wt T = 10 ∧ L.wgraph.wt E = 11 ∧
      ∀ w, L.wgraph.depth w = 6 → w = B ∨ w = T ∨ w = E := by
    rcases hw with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact ⟨P, Q, hPd, hQd, hp, hq, fun w => (hlev w).1⟩
    · exact ⟨Q, P, hQd, hPd, hq, hp, fun w hw => ((hlev w).1 hw).imp_right Or.symm⟩
  obtain ⟨T', E', hT', hE', wT', wE'⟩ : ∃ T E, L.dual.wgraph.depth T = 6 ∧
      L.dual.wgraph.depth E = 6 ∧ L.dual.wgraph.wt T = 10 ∧ L.dual.wgraph.wt E = 11 := by
    rcases hw' with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact ⟨P', Q', (hlev' P').2 (Or.inr (Or.inl rfl)), (hlev' Q').2 (Or.inr (Or.inr rfl)),
        hp, hq⟩
    · exact ⟨Q', P', (hlev' Q').2 (Or.inr (Or.inr rfl)), (hlev' P').2 (Or.inr (Or.inl rfl)),
        hq, hp⟩
  have hBd' := (hlev' B').2 (Or.inl rfl)
  refine false_of_quadruple_ten_eleven L hst hd hc hc' hBd hT hE hBd' hT' hE' (hdown B hBd)
    (hdown T hT) (hdown E hE) (hdown' B' hBd') (hdown' T' hT') (hdown' E' hE')
    (wt_eq_eight g hc hBd (hdown B hBd) hB) wT wE
    (wt_eq_eight g' hc' hBd' (hdown' B' hBd') hB') wT' wE' ?_ ?_ ?_
  · intro y hy hTy
    rw [wt_above g hc h hT (hdown T hT) hy hTy, wT]
    norm_num
  · intro y hy hEy
    rw [wt_above g hc h hE (hdown E hE) hy hEy, wE]
    norm_num
  · intro y hy
    obtain ⟨z, hz, hzy⟩ : ∃ z, L.wgraph.depth z = 6 ∧ L.wgraph.adj z y ≠ 0 := by
      have hy7 : y.1 = 7 := hy
      obtain ⟨z, hz, hzy⟩ := L.exists_adj_ne_zero_of_fst_ne_zero y (by omega)
      exact ⟨z, show z.1 = 6 by omega, hzy⟩
    rcases hcov z hz with rfl | rfl | rfl
    · exact absurd (hB y hy) hzy
    · exact Or.inl hzy
    · exact Or.inr hzy

end SmallIndexSubfactors
