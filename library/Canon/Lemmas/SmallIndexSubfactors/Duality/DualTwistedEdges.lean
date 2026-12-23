import Canon.Lemmas.SmallIndexSubfactors.Duality.DoubleDual
import Canon.Lemmas.SmallIndexSubfactors.Duality.TwistedGraphs
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Step

/-!
# The twisted edges of the dual lattice

The twisted edges between a λ-lattice and its dual are those between the dual and the dual of the
dual, read backwards: the graph of the dual of the dual is that of the lattice, and the corner
that counts the edges at a vertex of it is a corner of `A 1 k` at the 2-shift of the vertex.

## Main results

* `SmallIndexSubfactors.exists_dual_dual_equiv_twistedAdj`: the bijection and the twisted edges.
* `SmallIndexSubfactors.isLevelList_map_of_equiv`, `SmallIndexSubfactors.isChainOf_comp_of_equiv`,
  `SmallIndexSubfactors.map_levelRow_map_of_equiv`: depths, chains and rows along such a bijection.
-/

open LambdaLattice (ProjectionEquiv IsMinimalProjection)
open Module Subfactor.Gap SmallIndexSubfactors.Enumeration

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- A λ-lattice and the dual of its dual have the same weighted principal graph, in a way that
also carries the twisted edges of the lattice to those of its dual. -/
theorem exists_dual_dual_equiv_twistedAdj :
    ∃ σ : L.PrincipalVertex ≃ L.dual.dual.PrincipalVertex,
      (∀ v, L.dual.dual.wgraph.depth (σ v) = L.wgraph.depth v ∧
        L.dual.dual.wgraph.wt (σ v) = L.wgraph.wt v ∧
        ∀ w, L.dual.dual.wgraph.adj (σ v) (σ w) = L.wgraph.adj v w) ∧
      ∀ w x, twistedAdj L.dual (σ w) x = twistedAdj L x w := by
  obtain ⟨φ, hφ, he, htr, hshift⟩ := exists_starAlgEquiv_dual_dual L
  obtain ⟨σ, -, hσ⟩ := exists_vertex_equiv_of_starAlgEquiv φ hφ he htr
  refine ⟨σ, fun v => ⟨(hσ v).1, (hσ v).2.1, (hσ v).2.2.2⟩, fun w x => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, w.1 = j := ⟨w.1, rfl⟩
  have hy : (σ w).1 = j := ((hσ w).1).trans hj
  by_cases hx : x.1 = j + 1 ∨ j = x.1 + 1
  · obtain ⟨hYm, hY⟩ := coe_out_mem_and_isStarProjection L.dual (σ w) hy
    obtain ⟨hq, -⟩ := L.isMinimalProjection_out w hj
    let Q : L.dualCarrier := ((φ w.2.out.1 : L.dual.dualCarrier) : L.dualCarrier)
    have hQp : IsStarProjection Q :=
      L.dual.isStarProjection_coe_dualCarrier_iff.2 (hq.2.1.map φ)
    rw [← finrank_dual_corner_neighbour L hj hQp (hshift _) hx]
    have heq : ProjectionEquiv (L.dual.alg 0 (j + 1))
        (((σ w).2.out.1 : L.dual.dualCarrier) : L.dualCarrier) Q := by
      obtain ⟨v, hv, h1, h2⟩ := (hσ w).2.2.1
      have hv' : (v : L.dualCarrier) ∈ L.dual.alg 1 (j + 1) := by
        rw [hj] at hv
        exact hv
      exact ⟨star (v : L.dualCarrier), star_mem
        (L.dual.alg_mono 1 (j + 1) 0 (j + 1) (Nat.zero_le 1) le_rfl hv'),
        by rw [star_star]; exact congrArg Subtype.val h2,
        by rw [star_star]; exact congrArg Subtype.val h1⟩
    have hN : star (neighbourProjection L.dual j x) = neighbourProjection L.dual j x :=
      (isMinimalProjection_neighbourProjection L.dual hx).2.1.isSelfAdjoint.star_eq
    exact (twistedAdj_eq_finrank_corner hy hx).trans
      (finrank_corner_eq_of_projectionEquiv_left L.dual (j + 1) hY hQp hN heq)
  · rw [not_or] at hx
    rw [twistedAdj_eq_zero L.dual (by omega) (by omega), twistedAdj_eq_zero L (by omega) (by omega)]

section Equiv

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} (σ : V ≃ V')

/-- A bijection that keeps the depths carries an enumerated depth to one. -/
theorem isLevelList_map_of_equiv (hσ : ∀ v, G'.depth (σ v) = G.depth v) {k : ℕ} {l : List V}
    (hl : IsLevelList G k l) : IsLevelList G' k (l.map σ) :=
  ⟨hl.1.map σ.injective, fun v => by
    obtain ⟨v, rfl⟩ := σ.surjective v
    rw [List.mem_map_of_injective σ.injective, hσ, hl.2]⟩

/-- A bijection that keeps the depths and the edges carries a chain to a chain. -/
theorem isChainOf_comp_of_equiv (hσ : ∀ v, G'.depth (σ v) = G.depth v)
    (hadj : ∀ v w, G'.adj (σ v) (σ w) = G.adj v w) {n : ℕ} {c : ℕ → V} (hc : G.IsChainOf n c) :
    G'.IsChainOf n (σ ∘ c) := by
  refine ⟨fun k hk => ⟨by rw [Function.comp_apply, hσ, (hc.1 k hk).1], fun v hv => ?_⟩,
    fun k hk => by rw [Function.comp_apply, Function.comp_apply, hadj, hc.2 k hk]⟩
  obtain ⟨v, rfl⟩ := σ.surjective v
  rw [Function.comp_apply, (hc.1 k hk).2 v (by rw [← hσ, hv])]

/-- A bijection that keeps the edges keeps the rows. -/
theorem map_levelRow_map_of_equiv (hadj : ∀ v w, G'.adj (σ v) (σ w) = G.adj v w)
    (prev l : List V) :
    (l.map σ).map (levelRow G' (prev.map σ)) = l.map (levelRow G prev) := by
  unfold levelRow
  simp only [List.map_map, Function.comp_def, hadj]

end Equiv

end SmallIndexSubfactors
