import Canon.Lemmas.SmallIndexSubfactors.GHJ.NotSelfDual.SelfDual
import Canon.Lemmas.Subfactor.Gap.Lattice
import Canon.PrincipalGraph.IndexBelowFive

/-!
# The weighted graph 3311

If the principal graph of a standard λ-lattice is 3311 and the squared modulus is `3 + √3`, the
depths are the distances from the base vertex and the weights of the three vertices of depth four
are `2 + √3`, `1 + √3` and `1 + √3`. So the lattice is not isomorphic to its dual.

## Main results

* `SmallIndexSubfactors.GHJ.not_isomorphic_dual_of_graph`: a lattice with graph 3311 is not
  isomorphic to its dual.
-/

open LambdaLattice PointedGraph

namespace SmallIndexSubfactors.GHJ

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- Neighbours in the principal graph of a λ-lattice have depths differing by one. -/
private theorem depth_of_adj_ne_zero {v w : L.PrincipalVertex}
    (h : L.principalGraph.adj v w ≠ 0) : w.1 = v.1 + 1 ∨ v.1 = w.1 + 1 := by
  by_contra! hne
  apply h
  change (if w.1 = v.1 + 1 then _ else if v.1 = w.1 + 1 then _ else 0) = 0
  rw [if_neg hne.1, if_neg hne.2]

/-- The depths and weights of a λ-lattice with principal graph 3311. -/
private theorem depth_and_wt (hg : L.wgraph.IsGraded L.modulus) {x : ℝ}
    (hx2 : x ^ 2 = 2 * x + 2) (hd : L.modulus ^ 2 = x + 2) (ε : Fin 9 ≃ L.PrincipalVertex)
    (hbase : ε 0 = L.wgraph.base)
    (hadj : ∀ i j, L.wgraph.adj (ε i) (ε j) = ghj3311.adj i j) :
    (∀ i, L.wgraph.depth (ε i) = ![0, 1, 2, 3, 4, 5, 6, 4, 4] i) ∧
      L.wgraph.wt (ε 4) = x + 1 ∧ L.wgraph.wt (ε 7) = x ∧ L.wgraph.wt (ε 8) = x := by
  set G := L.wgraph with hG
  have hnb : ∀ i j, ghj3311.adj i j = 1 →
      G.depth (ε j) = G.depth (ε i) + 1 ∨ G.depth (ε i) = G.depth (ε j) + 1 := fun i j h =>
    depth_of_adj_ne_zero (v := ε i) (w := ε j)
      (show G.adj (ε i) (ε j) ≠ 0 by rw [hadj, h]; exact one_ne_zero)
  have hpar : ∀ i, G.depth (ε i) ≠ 0 →
      ∃ j, G.depth (ε j) + 1 = G.depth (ε i) ∧ ghj3311.adj j i ≠ 0 := by
    intro i hi
    obtain ⟨u, hu, hu'⟩ := hg.exists_parent (ε i) hi
    obtain ⟨j, rfl⟩ := ε.surjective u
    exact ⟨j, hu, by rwa [← hadj]⟩
  have h0 : G.depth (ε 0) = 0 := hbase ▸ hg.depth_base
  have hzero : ∀ i, i ≠ 0 → G.depth (ε i) ≠ 0 := fun i hi h =>
    hi (ε.injective ((hg.eq_base _ h).trans hbase.symm))
  have h1 : G.depth (ε 1) = 1 := by
    rcases hnb 0 1 (by decide) with h | h <;> omega
  have h2 : G.depth (ε 2) = 2 := by
    rcases hnb 1 2 (by decide) with h | h
    · omega
    · exact absurd (by omega) (hzero 2 (by decide))
  have only1 : ∀ i, G.depth (ε i) = 1 → i = 1 := by
    intro i hi
    obtain ⟨j, hj, hj'⟩ := hpar i (by omega)
    obtain rfl : j = 0 := by
      by_contra hne
      exact hzero j hne (by omega)
    exact (by decide : ∀ i, ghj3311.adj 0 i ≠ 0 → i = 1) i hj'
  have only2 : ∀ i, G.depth (ε i) = 2 → i = 2 := by
    intro i hi
    obtain ⟨j, hj, hj'⟩ := hpar i (by omega)
    obtain rfl := only1 j (by omega)
    have hi0 : i ≠ 0 := fun e => by rw [e, h0] at hi; omega
    exact (by decide : ∀ i, i ≠ 0 → ghj3311.adj 1 i ≠ 0 → i = 2) i hi0 hj'
  have h3 : G.depth (ε 3) = 3 := by
    rcases hnb 2 3 (by decide) with h | h
    · omega
    · exact absurd (only1 3 (by omega)) (by decide)
  have only3 : ∀ i, G.depth (ε i) = 3 → i = 3 := by
    intro i hi
    obtain ⟨j, hj, hj'⟩ := hpar i (by omega)
    obtain rfl := only2 j (by omega)
    have hi1 : i ≠ 1 := fun e => by rw [e, h1] at hi; omega
    exact (by decide : ∀ i, i ≠ 1 → ghj3311.adj 2 i ≠ 0 → i = 3) i hi1 hj'
  have hfour : ∀ i, ghj3311.adj 3 i = 1 → i ≠ 2 → G.depth (ε i) = 4 := fun i hi hi2 => by
    rcases hnb 3 i hi with h | h
    · omega
    · exact absurd (only2 i (by omega)) hi2
  have h4 := hfour 4 (by decide) (by decide)
  have h7 := hfour 7 (by decide) (by decide)
  have h8 := hfour 8 (by decide) (by decide)
  have h5 : G.depth (ε 5) = 5 := by
    rcases hnb 4 5 (by decide) with h | h
    · omega
    · exact absurd (only3 5 (by omega)) (by decide)
  have h6 : G.depth (ε 6) = 6 := by
    rcases hnb 5 6 (by decide) with h | h
    · omega
    · obtain ⟨j, hj, hj'⟩ := hpar 6 (hzero 6 (by decide))
      obtain rfl := only3 j (by omega)
      exact absurd hj' (by decide)
  refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
  -- the eigenvector equations
  have he : ∀ i, ∑ j, (ghj3311.adj i j : ℝ) * G.wt (ε j) = L.modulus * G.wt (ε i) := fun i => by
    rw [← hg.eigen (ε i) (Finset.univ.map ε.toEmbedding) (fun w _ => by simp), Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => by rw [Equiv.coe_toEmbedding, hadj]
  have w0 : G.wt (ε 0) = 1 := hbase ▸ hg.wt_base
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  have e3 := he 3
  have e7 := he 7
  have e8 := he 8
  simp [Fin.sum_univ_succ, ghj3311, ofSimpleGraph, SimpleGraph.adjMatrix_apply] at e0 e1 e2 e3 e7 e8
  rw [w0, mul_one] at e0
  rw [w0, e0] at e1
  have hd0 := L.modulus_pos
  have w2 : G.wt (ε 2) = x + 1 := by linear_combination e1 + hd
  rw [w2, e0] at e2
  have w3 : G.wt (ε 3) = L.modulus * x := by linear_combination e2
  rw [w3] at e7 e8
  have w7 : G.wt (ε 7) = x := (mul_left_cancel₀ hd0.ne' e7).symm
  have w8 : G.wt (ε 8) = x := (mul_left_cancel₀ hd0.ne' e8).symm
  refine ⟨?_, w7, w8⟩
  rw [w2, w7, w8, w3] at e3
  linear_combination e3 + x * hd + hx2

/-- **A lattice with graph 3311 is not self-dual.** -/
theorem not_isomorphic_dual_of_graph (hst : L.IsStandard)
    (hidx : L.modulus ^ 2 = 3 + Real.sqrt 3)
    (h : ghj3311.Isomorphic L.principalGraph) : ¬ L.Isomorphic L.dual := by
  obtain ⟨ε, hbase, hadj⟩ := h
  have hg := L.isGraded_wgraph hst
  set x : ℝ := 1 + Real.sqrt 3 with hx
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hx2 : x ^ 2 = 2 * x + 2 := by rw [hx]; linear_combination hsq
  have hd : L.modulus ^ 2 = x + 2 := by rw [hidx, hx]; ring
  have hx1 : 1 < x := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    linarith
  obtain ⟨hdep, w4, w7, w8⟩ := depth_and_wt hg hx2 hd ε hbase hadj
  have hone : ∀ k, k < 4 → ∀ v, L.wgraph.depth v = k → v = ε (![0, 1, 2, 3] (Fin.ofNat 4 k)) := by
    intro k hk v hv
    obtain ⟨i, rfl⟩ := ε.surjective v
    rw [hdep] at hv
    interval_cases k <;> fin_cases i <;> first | exact absurd hv (by decide) | rfl
  refine not_isomorphic_dual L hg hx1 hx2 hd (c := fun k => ε (![0, 1, 2, 3] (Fin.ofNat 4 k)))
    ⟨fun k hk => ⟨?_, hone k hk⟩, fun k hk => ?_⟩ (fun i => ε (![4, 7, 8] i)) ?_ (fun w => ?_)
    (fun i => ?_) fun i => ?_
  · rw [hdep]
    interval_cases k <;> rfl
  · change L.wgraph.adj (ε _) (ε _) = 1
    rw [show L.wgraph.adj = L.principalGraph.adj from rfl, hadj]
    have : k < 3 := by omega
    interval_cases k <;> decide
  · exact fun i j hij => (by decide : Function.Injective (![4, 7, 8] : Fin 3 → Fin 9))
      (ε.injective hij)
  · obtain ⟨i, rfl⟩ := ε.surjective w
    rw [hdep]
    refine ⟨fun hi => ?_, fun ⟨j, hj⟩ => ?_⟩
    · obtain ⟨j, hj⟩ := (by decide : ∀ i : Fin 9, ![0, 1, 2, 3, 4, 5, 6, 4, 4] i = 4 →
        ∃ j : Fin 3, i = ![4, 7, 8] j) i hi
      exact ⟨j, congrArg ε hj⟩
    · rw [ε.injective hj]
      fin_cases j <;> rfl
  · change L.principalGraph.adj (ε 3) (ε (![4, 7, 8] i)) = 1
    rw [hadj]
    fin_cases i <;> decide
  · fin_cases i
    exacts [w4, w7, w8]

end SmallIndexSubfactors.GHJ
