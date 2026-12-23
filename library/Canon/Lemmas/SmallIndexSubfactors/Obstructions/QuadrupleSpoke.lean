import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleSpokeArm
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleSquare
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Stability.Popa
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.SmallWeights

/-!
# The weeds with a quadruple point next to two univalent branches

Let both principal graphs be chains up to depth `n ≥ 2` with three vertices there, two of them
univalent, and let both be stable at depth `n`: the weeds Q and Q prime of Jones, Morrison and
Snyder with all their translates and extensions. The third branch has the weight of the vertex
two depths below it, so by stability both graphs are finite spokes, the third branch carrying a
copy of the chain. This determines the modulus: `(d ^ 2 - 2) s (n - 1) = 2 d s (n - 2)` in the
chain weights `s`. The case `n = 3` is excluded by the Jones value of a univalent branch, `n = 2`
by `d > 2`.

## Main results

* `SmallIndexSubfactors.relation_of_quadruple_spoke`: the equation of the modulus.
* `SmallIndexSubfactors.four_le_of_quadruple_spoke`: `4 ≤ n`.
-/

open GapArithmetic LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- Two chains up to depth `n ≥ 2` with three vertices of depth `n` each, two of them with no
edge up, in a pair that is stable at depth `n`: the weeds Q and Q prime and their translates. -/
structure IsQuadrupleSpoke (n : ℕ) (c₁ : ℕ → L.PrincipalVertex)
    (c₂ : ℕ → L.dual.PrincipalVertex) (P B C : L.PrincipalVertex)
    (P' B' C' : L.dual.PrincipalVertex) : Prop where
  /-- The branch is at depth two or more. -/
  two_le : 2 ≤ n
  /-- The first graph begins with a chain. -/
  chain : L.wgraph.IsChainOf n c₁
  /-- The second graph begins with a chain. -/
  dual_chain : L.dual.wgraph.IsChainOf n c₂
  /-- The branches of the first graph are different. -/
  ne : P ≠ B ∧ P ≠ C ∧ B ≠ C
  /-- The branches of the second graph are different. -/
  dual_ne : P' ≠ B' ∧ P' ≠ C' ∧ B' ≠ C'
  /-- The branches are all vertices of depth `n` of the first graph. -/
  level : ∀ w, L.wgraph.depth w = n ↔ w = P ∨ w = B ∨ w = C
  /-- The branches are all vertices of depth `n` of the second graph. -/
  dual_level : ∀ w, L.dual.wgraph.depth w = n ↔ w = P' ∨ w = B' ∨ w = C'
  /-- Each is joined to the chain of the first graph by one edge. -/
  adj : ∀ w, L.wgraph.depth w = n → L.wgraph.adj (c₁ (n - 1)) w = 1
  /-- Each is joined to the chain of the second graph by one edge. -/
  dual_adj : ∀ w, L.dual.wgraph.depth w = n → L.dual.wgraph.adj (c₂ (n - 1)) w = 1
  /-- `B` and `C` are univalent. -/
  univalent : ∀ y, L.wgraph.depth y = n + 1 → L.wgraph.adj B y = 0 ∧ L.wgraph.adj C y = 0
  /-- `B'` and `C'` are univalent. -/
  dual_univalent : ∀ y, L.dual.wgraph.depth y = n + 1 →
    L.dual.wgraph.adj B' y = 0 ∧ L.dual.wgraph.adj C' y = 0
  /-- The first graph is stable at depth `n`. -/
  stable : IsStableDepth L.wgraph n
  /-- The second graph is stable at depth `n`. -/
  dual_stable : IsStableDepth L.dual.wgraph n

variable {L} {n : ℕ} {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
  {P B C : L.PrincipalVertex} {P' B' C' : L.dual.PrincipalVertex}

/-- The weights at the branch of a quadruple spoke. -/
theorem weights_of_quadruple_spoke (hst : L.IsStandard)
    (h : IsQuadrupleSpoke L n c₁ c₂ P B C P' B' C') :
    L.wgraph.wt P = cheb L.modulus (n - 2) ∧
      L.modulus * L.wgraph.wt B = cheb L.modulus (n - 1) := by
  have g₁ := L.isGraded_wgraph hst
  have g₂ : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  have hn := h.two_le
  have hP := wt_eq_of_quadruple_two_univalent L hst hn h.chain h.dual_chain h.ne.1 h.ne.2.1 h.ne.2.2
    h.dual_ne.1 h.dual_ne.2.1 h.dual_ne.2.2 h.level h.dual_level h.adj h.dual_adj
    (modulus_mul_wt_of_isLeaf g₁ h.chain (by omega) ((h.level B).2 (.inr (.inl rfl)))
      (h.adj B ((h.level B).2 (.inr (.inl rfl)))) fun y hy => (h.univalent y hy).1)
    (modulus_mul_wt_of_isLeaf g₁ h.chain (by omega) ((h.level C).2 (.inr (.inr rfl)))
      (h.adj C ((h.level C).2 (.inr (.inr rfl)))) fun y hy => (h.univalent y hy).2)
    (modulus_mul_wt_of_isLeaf g₂ h.dual_chain (by omega)
      ((h.dual_level B').2 (.inr (.inl rfl)))
      (h.dual_adj B' ((h.dual_level B').2 (.inr (.inl rfl)))) fun y hy => (h.dual_univalent y hy).1)
    (modulus_mul_wt_of_isLeaf g₂ h.dual_chain (by omega)
      ((h.dual_level C').2 (.inr (.inr rfl)))
      (h.dual_adj C' ((h.dual_level C').2 (.inr (.inr rfl)))) fun y hy => (h.dual_univalent y hy).2)
  refine ⟨hP.trans (g₁.wt_chain_eq_cheb h.chain (n - 2) (by omega)), ?_⟩
  rw [modulus_mul_wt_of_isLeaf g₁ h.chain (by omega) ((h.level B).2 (.inr (.inl rfl)))
      (h.adj B ((h.level B).2 (.inr (.inl rfl)))) fun y hy => (h.univalent y hy).1,
    g₁.wt_chain_eq_cheb h.chain (n - 1) (by omega)]

/-- **The modulus of the weeds Q and Q prime.** -/
theorem relation_of_quadruple_spoke (hst : L.IsStandard)
    (h : IsQuadrupleSpoke L n c₁ c₂ P B C P' B' C') :
    (L.modulus ^ 2 - 2) * cheb L.modulus (n - 1) = 2 * L.modulus * cheb L.modulus (n - 2) := by
  classical
  obtain ⟨hP, hB⟩ := weights_of_quadruple_spoke hst h
  have g := L.isGraded_wgraph hst
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := h.two_le; omega⟩
  have hlev : L.wgraph.level (m + 1 + 1) = {P, B, C} := by
    ext w
    simp [g.mem_level, h.level]
  have hC := modulus_mul_wt_of_isLeaf g h.chain (by omega) ((h.level C).2 (.inr (.inr rfl)))
    (h.adj C ((h.level C).2 (.inr (.inr rfl)))) fun y hy => (h.univalent y hy).2
  rw [g.wt_chain_eq_cheb h.chain _ (by omega)] at hC
  have htop := g.up_chain_top h.chain
  have hadj := h.adj
  rw [show m + 2 - 1 = m + 1 by omega] at hadj hB hC ⊢
  rw [show m + 2 - 2 = m by omega] at hP ⊢
  rw [WGraph.up, (h.chain.1 (m + 1) (by omega)).1, hlev,
    Finset.sum_insert (by simp [h.ne.1, h.ne.2.1]), Finset.sum_insert (by simp [h.ne.2.2]),
    Finset.sum_singleton, hadj P ((h.level P).2 (.inl rfl)),
    hadj B ((h.level B).2 (.inr (.inl rfl))), hadj C ((h.level C).2 (.inr (.inr rfl))),
    g.wt_chain_eq_cheb h.chain (m + 1) (by omega), g.wt_chain_eq_cheb h.chain m (by omega), hP]
    at htop
  simp only [Nat.cast_one, one_mul] at htop
  linear_combination -L.modulus * htop + hB + hC

/-- **The weeds Q and Q prime need branch depth four or more.** -/
theorem four_le_of_quadruple_spoke (hst : L.IsStandard) (hd : 2 < L.modulus)
    (h : IsQuadrupleSpoke L n c₁ c₂ P B C P' B' C') : 4 ≤ n := by
  have hrel := relation_of_quadruple_spoke hst h
  obtain ⟨-, hB⟩ := weights_of_quadruple_spoke hst h
  have hX : 4 < L.modulus ^ 2 := by nlinarith
  by_contra hlt
  obtain rfl | rfl : n = 2 ∨ n = 3 := by have := h.two_le; omega
  · rw [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, cheb_one, cheb_zero] at hrel
    nlinarith
  · rw [show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, cheb_two, cheb_one] at hrel
    rw [show 3 - 1 = 2 from rfl, cheb_two] at hB
    have hx : L.modulus ^ 2 * L.wgraph.wt B ^ 2 = 3 * L.modulus ^ 2 - 1 := by
      linear_combination (L.modulus * L.wgraph.wt B + L.modulus ^ 2 - 1) * hB + hrel
    rcases wt_cases_of_sq_lt_three hst B (by nlinarith) with hw | hw | hw <;> rw [hw] at hx
    · nlinarith
    · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hx
      nlinarith
    · have h5 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
      have h5' : √5 ≤ 2.3 := by nlinarith [Real.sqrt_nonneg 5]
      nlinarith [mul_le_mul_of_nonneg_left h5' (sq_nonneg L.modulus)]

end SmallIndexSubfactors
