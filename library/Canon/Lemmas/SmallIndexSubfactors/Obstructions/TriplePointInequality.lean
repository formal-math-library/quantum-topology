import Canon.Lemmas.SmallIndexSubfactors.Obstructions.BranchInequality
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.TriplePointCorners
import Canon.Lemmas.Subfactor.Gap.ChainTrace
import Canon.Lemmas.Subfactor.Gap.DualIdeal
import Canon.Lemmas.Subfactor.Gap.ForkOfChain
import Canon.Lemmas.Subfactor.Gap.Graded

/-!
# The triple point inequality with a univalent dual branch

Let the principal graph of a standard λ-lattice of modulus `d` and that of its dual branch at a
common first branch point of depth `n - 1` into `P`, `Q` and `P'`, `Q'`, and let `P'` be
univalent. Then `|wt P - wt Q| ≤ 1`. With `r = wt Q / wt P` and the weights `[k + 1]` of the
chain this is the inequality `r + r⁻¹ - 2 ≤ 4 / ([n] [n + 2])`, since
`wt P + wt Q = [n + 1]` and `[n + 1]² - [n] [n + 2] = 1`.

No parity of `n` is assumed, only the weight equation of a univalent vertex.

## Main results

* `SmallIndexSubfactors.le_four_mul_wt_mul_wt`: the product form.
* `SmallIndexSubfactors.sq_wt_sub_wt_le_one`: the difference form.
* `SmallIndexSubfactors.sq_wt_sub_wt_le_one_of_univalent`: the same from univalence.
-/

open GapArithmetic Subfactor.Gap

namespace SmallIndexSubfactors

/-- Cassini's identity for the weights along a chain. -/
theorem cheb_cassini (d : ℝ) (k : ℕ) :
    cheb d (k + 1) ^ 2 - d * cheb d (k + 1) * cheb d k + cheb d k ^ 2 = 1 := by
  induction k with
  | zero => rw [cheb_zero, cheb_one]; ring
  | succ k ih => rw [cheb_add_two]; linear_combination ih

/-- The weights of the two branches at the end of a chain add up to the next value of the
recursion of the chain. -/
theorem wt_add_wt_eq_cheb {V : Type*} {G : WGraph V} {d : ℝ} (h : G.IsGraded d) {n : ℕ}
    (hn : 2 ≤ n) {c : ℕ → V} (hc : G.IsChainOf n c) {P Q : V} (hPQ : P ≠ Q)
    (hlev : ∀ w, G.depth w = n ↔ w = P ∨ w = Q) (hP : G.adj (c (n - 1)) P = 1)
    (hQ : G.adj (c (n - 1)) Q = 1) : G.wt P + G.wt Q = cheb d n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  classical
  have e := h.up_chain_top hc
  have hl : G.level (G.depth (c (m + 1)) + 1) = {P, Q} := by
    ext w
    rw [h.mem_level, (hc.1 (m + 1) (by omega)).1, hlev, Finset.mem_insert, Finset.mem_singleton]
  rw [show m + 2 - 1 = m + 1 by omega] at hP hQ
  rw [WGraph.up, hl, Finset.sum_pair hPQ, hP, hQ, h.wt_chain_eq_cheb hc m (by omega),
    h.wt_chain_eq_cheb hc (m + 1) (by omega), Nat.cast_one, one_mul, one_mul] at e
  rw [cheb_add_two]
  linarith

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **The triple point inequality, product form.** At a common first branch point of depth
`n - 1` of the principal graphs of a standard λ-lattice and of its dual, let `d` times the
weight of the dual branch `P'` be the weight of the end of the chain. Then
`[n] [n + 2] ≤ 4 wt P wt Q`, with `[k + 1] = cheb d k`. -/
theorem le_four_mul_wt_mul_wt (L : LambdaLattice 𝔄) (hst : L.IsStandard) {n : ℕ} (hn : 2 ≤ n)
    {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    (hc₁ : L.wgraph.IsChainOf n c₁) (hc₂ : L.dual.wgraph.IsChainOf n c₂)
    {P Q : L.PrincipalVertex} (hPQ : P ≠ Q)
    (hlev : ∀ w, L.wgraph.depth w = n ↔ w = P ∨ w = Q)
    (hP : L.wgraph.adj (c₁ (n - 1)) P = 1) (hQ : L.wgraph.adj (c₁ (n - 1)) Q = 1)
    {P' Q' : L.dual.PrincipalVertex} (hPQ' : P' ≠ Q')
    (hlev' : ∀ w, L.dual.wgraph.depth w = n ↔ w = P' ∨ w = Q')
    (hP' : L.dual.wgraph.adj (c₂ (n - 1)) P' = 1)
    (hQ' : L.dual.wgraph.adj (c₂ (n - 1)) Q' = 1)
    (hwt : L.modulus * L.dual.wgraph.wt P' = cheb L.modulus (n - 1)) :
    cheb L.modulus (n - 1) * cheb L.modulus (n + 1) ≤
      4 * L.wgraph.wt P * L.wgraph.wt Q := by
  have h₁ := L.isGraded_wgraph hst
  have h₂ : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  have h₀ : L.IsChainTop (n - 2) (c₁ (n - 2)).2.out.1 :=
    L.isChainTop_of_isChainOf hc₁ (by omega)
  have h := L.isForkData_of_isChainOf hn hc₁ hPQ hlev hP hQ
  have hd' := L.dual.isForkData_of_isChainOf hn hc₂ hPQ' hlev' hP' hQ'
  have h₀' : L.dual.IsChainTop (n - 2) (c₂ (n - 2)).2.out.1 :=
    L.dual.isChainTop_of_isChainOf hc₂ (by omega)
  have hdw := LambdaLattice.IsForkData.coe_add_eq L hn h₀' hd'
  have hν := L.tr_out_of_isChainOf h₁ hc₁ (by omega : n - 1 < n)
  have hν₀ := L.tr_out_of_isChainOf h₁ hc₁ (by omega : n - 2 < n)
  have hPn : P.1 = n := (hlev P).2 (Or.inl rfl)
  have hQn : Q.1 = n := (hlev Q).2 (Or.inr rfl)
  have hP'n : P'.1 = n := (hlev' P').2 (Or.inl rfl)
  have hd := L.modulus_pos
  have htr' : L.tr ((P'.2.out.1 : L.dualCarrier) : 𝔄) =
      (L.modulus : ℂ)⁻¹ ^ 2 * L.tr (c₁ (n - 1)).2.out.1 := by
    rw [L.tr_coe_out_eq_traceWeight, hν, hP'n, ← hwt]
    change ((L.dual.traceWeight P' / L.modulus ^ n : ℝ) : ℂ) =
      (L.modulus : ℂ)⁻¹ ^ 2 * ((L.modulus * L.dual.traceWeight P' / L.modulus ^ (n - 1) : ℝ) : ℂ)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
    push_cast
    rw [pow_succ]
    field_simp
  have key := le_four_mul_tr_of_tr_eq L hn h₀ h (LambdaLattice.IsForkData.isDualForkData L hd')
    hdw ((L.tr_coe_out_of_isChainOf h₂ hc₂ (by omega)).trans hν.symm)
    ((L.tr_coe_out_of_isChainOf h₂ hc₂ (by omega)).trans hν₀.symm) htr'
  rw [hν, hν₀, L.tr_out_eq_traceWeight P, L.tr_out_eq_traceWeight Q, hPn, hQn] at key
  simp only [Complex.ofReal_re] at key
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel] at key
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 + 1 = (m + 1) + 2 by omega, cheb_add_two,
    show m + 1 + 1 = m + 2 by omega, cheb_add_two]
  change _ ≤ 4 * L.traceWeight P * L.traceWeight Q
  have hpow : 0 < L.modulus ^ (m + 2) * L.modulus ^ (m + 2) := by positivity
  have key' := mul_le_mul_of_nonneg_left key hpow.le
  set a := cheb L.modulus (m + 1)
  set b := cheb L.modulus m
  have el : L.modulus ^ (m + 2) * L.modulus ^ (m + 2) *
      (a / L.modulus ^ (m + 1) * ((1 - L.modulus⁻¹ ^ 2) * (a / L.modulus ^ (m + 1)) -
        L.modulus⁻¹ ^ 2 * (b / L.modulus ^ m))) =
      a * (L.modulus * (L.modulus * a - b) - a) := by
    field_simp
    ring
  have er : L.modulus ^ (m + 2) * L.modulus ^ (m + 2) *
      (4 * (L.traceWeight P / L.modulus ^ (m + 2)) * (L.traceWeight Q / L.modulus ^ (m + 2))) =
      4 * L.traceWeight P * L.traceWeight Q := by
    field_simp
  rw [el, er] at key'
  exact key'

/-- **The triple point inequality.** In the situation of `le_four_mul_wt_mul_wt` the weights of
the two branches differ by at most `1`. -/
theorem sq_wt_sub_wt_le_one (L : LambdaLattice 𝔄) (hst : L.IsStandard) {n : ℕ} (hn : 2 ≤ n)
    {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    (hc₁ : L.wgraph.IsChainOf n c₁) (hc₂ : L.dual.wgraph.IsChainOf n c₂)
    {P Q : L.PrincipalVertex} (hPQ : P ≠ Q)
    (hlev : ∀ w, L.wgraph.depth w = n ↔ w = P ∨ w = Q)
    (hP : L.wgraph.adj (c₁ (n - 1)) P = 1) (hQ : L.wgraph.adj (c₁ (n - 1)) Q = 1)
    {P' Q' : L.dual.PrincipalVertex} (hPQ' : P' ≠ Q')
    (hlev' : ∀ w, L.dual.wgraph.depth w = n ↔ w = P' ∨ w = Q')
    (hP' : L.dual.wgraph.adj (c₂ (n - 1)) P' = 1)
    (hQ' : L.dual.wgraph.adj (c₂ (n - 1)) Q' = 1)
    (hwt : L.modulus * L.dual.wgraph.wt P' = cheb L.modulus (n - 1)) :
    (L.wgraph.wt P - L.wgraph.wt Q) ^ 2 ≤ 1 := by
  have hle := le_four_mul_wt_mul_wt L hst hn hc₁ hc₂ hPQ hlev hP hQ hPQ' hlev' hP' hQ' hwt
  have hsum := wt_add_wt_eq_cheb (L.isGraded_wgraph hst) hn hc₁ hPQ hlev hP hQ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, cheb_add_two] at hle
  have hC := cheb_cassini L.modulus m
  have : (L.wgraph.wt P - L.wgraph.wt Q) ^ 2 =
      cheb L.modulus (m + 1) ^ 2 - 4 * L.wgraph.wt P * L.wgraph.wt Q := by
    rw [← hsum]
    ring
  linarith

/-- **The triple point inequality with a univalent dual branch.** At a common first branch point
of the principal graphs of a standard λ-lattice and of its dual with two branches each, if one
dual branch has no neighbour one level up, the weights of the two branches differ by at
most `1`. -/
theorem sq_wt_sub_wt_le_one_of_univalent (L : LambdaLattice 𝔄) (hst : L.IsStandard) {n : ℕ}
    (hn : 2 ≤ n) {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    (hc₁ : L.wgraph.IsChainOf n c₁) (hc₂ : L.dual.wgraph.IsChainOf n c₂)
    {P Q : L.PrincipalVertex} (hPQ : P ≠ Q)
    (hlev : ∀ w, L.wgraph.depth w = n ↔ w = P ∨ w = Q)
    (hP : L.wgraph.adj (c₁ (n - 1)) P = 1) (hQ : L.wgraph.adj (c₁ (n - 1)) Q = 1)
    {P' Q' : L.dual.PrincipalVertex} (hPQ' : P' ≠ Q')
    (hlev' : ∀ w, L.dual.wgraph.depth w = n ↔ w = P' ∨ w = Q')
    (hP' : L.dual.wgraph.adj (c₂ (n - 1)) P' = 1)
    (hQ' : L.dual.wgraph.adj (c₂ (n - 1)) Q' = 1)
    (huni : ∀ y, L.dual.wgraph.depth y = n + 1 → L.dual.wgraph.adj P' y = 0) :
    (L.wgraph.wt P - L.wgraph.wt Q) ^ 2 ≤ 1 := by
  refine sq_wt_sub_wt_le_one L hst hn hc₁ hc₂ hPQ hlev hP hQ hPQ' hlev' hP' hQ' ?_
  have h₂ := L.dual.isGraded_wgraph (L.dual_isStandard hst)
  rw [L.dual_modulus] at h₂
  exact (modulus_mul_wt_of_isLeaf h₂ hc₂ (by omega) ((hlev' P').2 (Or.inl rfl)) hP' huni).trans
    (h₂.wt_chain_eq_cheb hc₂ (n - 1) (by omega))

end SmallIndexSubfactors
