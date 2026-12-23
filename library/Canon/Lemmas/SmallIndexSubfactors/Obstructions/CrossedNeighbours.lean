import Canon.Lemmas.SmallIndexSubfactors.Enumeration.TwistedEdges
import Canon.Lemmas.Subfactor.Gap.ChainTrace
import Canon.Lemmas.Subfactor.Gap.CommonVertex
import Canon.Lemmas.Subfactor.Gap.ForkCount
import Canon.Lemmas.Subfactor.Gap.ForkOfChain
import Canon.Lemmas.Subfactor.Gap.Graded
import Canon.Lemmas.Subfactor.Gap.TpoAlgebra

/-!
# Crossed common neighbours at a triple point

At a common first branch point of the two principal graphs of a standard λ-lattice of modulus
above `2`, with branches `P`, `Q` and `P'`, `Q'` in either labelling, some vertex of the next
depth of the first graph is joined to `P` and, by a twisted edge, to `P'`, or to `Q` and `Q'`.
`LambdaLattice.tpoLink_wgraph_dual` only asserts that some multiplicities with this property
exist; here they are the numbers of twisted edges, which searches read off the duality.

## Main results

* `SmallIndexSubfactors.exists_crossed_twistedAdj`: the crossed common neighbours.
-/

open Module LambdaLattice

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- Branches of the two forks without a common vertex on the next depth have orthogonal parts
outside the basic ideal. -/
private theorem new_parts_mul_eq_zero {n : ℕ} {ν p s : 𝔄} (hn : 2 ≤ n)
    (hν : L.IsChainTop (n - 1) ν) (hp : p ∈ L.alg 0 n) (hpp : IsStarProjection p) (hp0 : p ≠ 0)
    (hpJ : ∀ j ∈ L.basicIdeal n, p * j = 0) (hs : s ∈ L.alg 1 (n + 1))
    (hsp : IsStarProjection s) (hs0 : s ≠ 0) (hsJ : ∀ j ∈ L.dualIdeal n, s * j = 0)
    (hsmin : ∀ x ∈ L.alg 1 (n + 1), ∃ c : ℂ, x * s = c • s)
    (hno : ∀ y : L.PrincipalVertex, y.1 = n + 1 →
      finrank ℂ (L.corner (n + 1) p y.2.out.1) * finrank ℂ (L.corner (n + 1) s y.2.out.1) = 0) :
    (p - L.wenzl n ν p) * (s - L.wenzl 1 ν s) = 0 := by
  by_contra hne
  have hle : L.basicIdeal (n - 1) ≤ L.basicIdeal n := by
    have := L.basicIdeal_le_succ (n - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at this
  have W := hν.isWenzlCorner (by omega : 1 ≤ n) hp hpp hp0 fun j hj => hpJ j (hle hj)
  have W' := hν.isWenzlCorner_left hn hs hsp hs0 hsJ
  have hp1 : p ∈ L.alg 0 (n + 1) := L.alg_mono 0 n 0 (n + 1) le_rfl (Nat.le_succ n) hp
  have hs1 : s ∈ L.alg 0 (n + 1) := L.alg_mono 1 (n + 1) 0 (n + 1) (Nat.zero_le 1) le_rfl hs
  obtain ⟨y, hy, h1, h2⟩ := L.exists_vertex_of_mul_ne_zero hp1 hs1 (sub_mem hp1 W.minimal.1)
    (sub_mem hs1 W'.minimal.1) (W'.minimal.2.1.sub_of_mul_eq_right hsp W'.mul_left)
    (by rw [mul_sub, hpp.isIdempotentElem.eq, W.mul_left])
    (by rw [mul_sub, hsp.isIdempotentElem.eq, W'.mul_left])
    (hν.sub_wenzl_left_mul hn hs hsp hs0 hsJ hsmin) hne
  exact Nat.mul_ne_zero h1 h2 (hno y hy)

/-- **Crossed common neighbours.** At a common first branch point with branches `P`, `Q` and `P'`,
`Q'`, some vertex of the next depth is joined to `P` and by a twisted edge to `P'`, or to `Q` and
by a twisted edge to `Q'`. -/
theorem exists_crossed_twistedAdj (hst : L.IsStandard) (hd : 2 < L.modulus) {n : ℕ} (hn : 2 ≤ n)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf n c)
    (hc' : L.dual.wgraph.IsChainOf n c') {P Q : L.PrincipalVertex} (hPQ : P ≠ Q)
    (hlev : ∀ w, L.wgraph.depth w = n ↔ w = P ∨ w = Q) (hP : L.wgraph.adj (c (n - 1)) P = 1)
    (hQ : L.wgraph.adj (c (n - 1)) Q = 1) {P' Q' : L.dual.PrincipalVertex} (hPQ' : P' ≠ Q')
    (hlev' : ∀ w, L.dual.wgraph.depth w = n ↔ w = P' ∨ w = Q')
    (hP' : L.dual.wgraph.adj (c' (n - 1)) P' = 1) (hQ' : L.dual.wgraph.adj (c' (n - 1)) Q' = 1) :
    (∃ y, L.wgraph.depth y = n + 1 ∧ L.wgraph.adj P y * twistedAdj L P' y ≠ 0) ∨
      ∃ y, L.wgraph.depth y = n + 1 ∧ L.wgraph.adj Q y * twistedAdj L Q' y ≠ 0 := by
  have h₁ := L.isGraded_wgraph hst
  have h₂ : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  have hF : ∀ k, k < n →
      L.tr (((c' k).2.out.1 : L.dualCarrier) : 𝔄) = L.tr (c k).2.out.1 := fun k hk =>
    (L.tr_coe_out_of_isChainOf h₂ hc' hk).trans (L.tr_out_of_isChainOf h₁ hc hk).symm
  have h₀ : L.IsChainTop (n - 2) (c (n - 2)).2.out.1 := L.isChainTop_of_isChainOf hc (by omega)
  have h₀' : L.dual.IsChainTop (n - 2) (c' (n - 2)).2.out.1 :=
    L.dual.isChainTop_of_isChainOf hc' (by omega)
  have h := L.isForkData_of_isChainOf hn hc hPQ hlev hP hQ
  have hd' := L.dual.isForkData_of_isChainOf hn hc' hPQ' hlev' hP' hQ'
  have h' := IsForkData.isDualForkData L hd'
  by_contra hcon
  simp only [not_or, not_exists, not_and, not_not] at hcon
  have hno : ∀ (A : L.PrincipalVertex) (A' : L.dual.PrincipalVertex),
      L.wgraph.depth A = n → L.dual.wgraph.depth A' = n →
      (∀ y, L.wgraph.depth y = n + 1 → L.wgraph.adj A y * twistedAdj L A' y = 0) →
      ∀ y : L.PrincipalVertex, y.1 = n + 1 → finrank ℂ (L.corner (n + 1) A.2.out.1 y.2.out.1) *
        finrank ℂ (L.corner (n + 1) ((A'.2.out.1 : L.dualCarrier) : 𝔄) y.2.out.1) = 0 :=
    fun A A' hA hA' h0 y hy => by
      rw [← twistedAdj_eq_of_succ L hA' hy, ← L.adj_eq_finrank_corner hA hy]
      exact h0 y hy
  exact IsForkData.false_of_mul_eq_zero L hn hd h₀ h h' (IsForkData.coe_add_eq L hn h₀' hd')
    (hF (n - 1) (by omega)) (hF (n - 2) (by omega))
    (new_parts_mul_eq_zero L hn h.top h.p_mem h.p_proj h.p_ne h.p_mul h'.p_mem h'.p_proj h'.p_ne
      h'.p_mul h'.mul_p
      (hno P P' ((hlev P).2 (.inl rfl)) ((hlev' P').2 (.inl rfl)) hcon.1))
    (new_parts_mul_eq_zero L hn h.top h.q_mem h.q_proj h.q_ne h.q_mul h'.q_mem h'.q_proj h'.q_ne
      h'.q_mul h'.mul_q
      (hno Q Q' ((hlev Q).2 (.inr rfl)) ((hlev' Q').2 (.inr rfl)) hcon.2))

end SmallIndexSubfactors
