import Canon.Lemmas.SmallIndexSubfactors.Enumeration.CornerComposition
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.TwistedEdges

/-!
# The associativity constraint of Ocneanu's four-partite graph

The two ways of going from `A 1 (k + 1)` to `A 0 (k + 2)` in the square of inclusions
`A 1 (k + 1) ≤ A 0 (k + 1) ≤ A 0 (k + 2)` and `A 1 (k + 1) ≤ A 1 (k + 2) ≤ A 0 (k + 2)` of a
λ-lattice have the same inclusion multiplicities. Read on the principal graphs: between a vertex
of the dual graph and a vertex of the graph there are as many paths made of a twisted edge and an
edge of the graph as paths made of an edge of the dual graph and a twisted edge
(Afzaly-Morrison-Penneys, p. 11). No standardness is needed.

## Main results

* `SmallIndexSubfactors.sum_twistedAdj_mul_adj_eq`: the equality of the two numbers of paths.
-/

open Module

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The paths through `A 0 (k + 1)`. For a projection `t` and numbers `a x` which count the
occurrences of the classes of `A 0 (k + 1)` in `t`, the dimension of `p * A 0 (k + 2) * t`, with
`p` the representative of a vertex `v` of depth `k` of the dual graph, is the sum of the numbers
of twisted edges from `v` times the `a x`. -/
theorem finrank_corner_eq_sum_twistedAdj (v : L.dual.PrincipalVertex) {k : ℕ}
    (hv : v.1 = k) {t : 𝔄} (ht : star t = t) (u : Finset L.PrincipalVertex)
    (hu : ∀ x : L.PrincipalVertex, x.1 = k + 1 ∨ k = x.1 + 1 → x ∈ u)
    (a : L.PrincipalVertex → ℕ)
    (hup : ∀ x : L.PrincipalVertex, x.1 = k + 1 →
      finrank ℂ (L.corner (k + 2) x.2.out.1 t) = a x)
    (hdown : ∀ x : L.PrincipalVertex, k = x.1 + 1 →
      finrank ℂ (L.corner (k + 2) (x.2.out.1 * L.e k) t) = a x) :
    finrank ℂ (L.corner (k + 2) ((v.2.out.1 : L.dualCarrier) : 𝔄) t) =
      ∑ x ∈ u, twistedAdj L v x * a x := by
  classical
  obtain ⟨hpB, hp⟩ := coe_out_mem_and_isStarProjection L v hv
  set F := u.filter fun x : L.PrincipalVertex => x.1 = k + 1 ∨ k = x.1 + 1
  have hmem : ∀ x, x ∈ F ↔ x ∈ u ∧ (x.1 = k + 1 ∨ k = x.1 + 1) := fun x => Finset.mem_filter
  have hsum : finrank ℂ (L.corner (k + 2) ((v.2.out.1 : L.dualCarrier) : 𝔄) t) =
      ∑ x ∈ F, finrank ℂ (L.corner (k + 1) ((v.2.out.1 : L.dualCarrier) : 𝔄)
          (neighbourProjection L k x)) *
        finrank ℂ (L.corner (k + 2) (neighbourProjection L k x) t) :=
    finrank_corner_map_eq_sum L L (StarAlgHom.id ℂ 𝔄)
      (fun x hx => L.mem_alg_zero_of_le (Nat.le_succ _) hx) F (neighbourProjection L k)
      (fun x hx => isMinimalProjection_neighbourProjection L ((hmem x).1 hx).2)
      (fun x hx y hy => eq_of_projectionEquiv_neighbourProjection L ((hmem x).1 hx).2
        ((hmem y).1 hy).2)
      (L.alg_mono 1 (k + 1) 0 (k + 1) (Nat.zero_le 1) le_rfl hpB) hp ht fun r hr hpr => by
        rcases exists_vertex_of_coe_mul_eq L v hv hr hpr with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
        · exact ⟨w, (hmem w).2 ⟨hu w (Or.inl hw), Or.inl hw⟩,
            by rwa [neighbourProjection_of_succ L hw]⟩
        · exact ⟨w, (hmem w).2 ⟨hu w (Or.inr hw), Or.inr hw⟩,
            by rwa [neighbourProjection_of_pred L hw]⟩
  have hfilter : ∑ x ∈ F, twistedAdj L v x * a x = ∑ x ∈ u, twistedAdj L v x * a x :=
    Finset.sum_filter_of_ne fun x _ hne => by
      rw [← hv]
      exact fst_eq_of_twistedAdj_ne_zero L (left_ne_zero_of_mul hne)
  rw [hsum, ← hfilter]
  refine Finset.sum_congr rfl fun x hx => ?_
  rcases ((hmem x).1 hx).2 with h | h
  · rw [neighbourProjection_of_succ L h, hup x h, twistedAdj_eq_of_succ L hv h]
  · subst h
    rw [neighbourProjection_of_pred L rfl, hdown x rfl, twistedAdj_eq_of_pred L hv rfl]

/-- The paths through `A 1 (k + 2)`. For a projection `t` and numbers `a x` which count the
occurrences of the classes of `A 1 (k + 2)` in `t`, the dimension of `p * A 0 (k + 2) * t`, with
`p` the representative of a vertex `v` of depth `k` of the dual graph, is the sum of the numbers
of edges of the dual graph from `v` times the `a x`. -/
private theorem finrank_corner_eq_sum_dual_adj (v : L.dual.PrincipalVertex) {k : ℕ}
    (hv : v.1 = k) {t : 𝔄} (ht : star t = t) (u : Finset L.dual.PrincipalVertex)
    (hu : ∀ x : L.dual.PrincipalVertex, x.1 = k + 1 ∨ k = x.1 + 1 → x ∈ u)
    (a : L.dual.PrincipalVertex → ℕ)
    (hup : ∀ x : L.dual.PrincipalVertex, x.1 = k + 1 →
      finrank ℂ (L.corner (k + 2) ((x.2.out.1 : L.dualCarrier) : 𝔄) t) = a x)
    (hdown : ∀ x : L.dual.PrincipalVertex, k = x.1 + 1 →
      finrank ℂ (L.corner (k + 2) (((x.2.out.1 : L.dualCarrier) : 𝔄) * L.e (k + 1)) t) = a x) :
    finrank ℂ (L.corner (k + 2) ((v.2.out.1 : L.dualCarrier) : 𝔄) t) =
      ∑ x ∈ u, L.dual.wgraph.adj v x * a x := by
  classical
  obtain ⟨⟨hpB, hp, -, -⟩, -⟩ := L.dual.isMinimalProjection_out v hv
  set F := u.filter fun x : L.dual.PrincipalVertex => x.1 = k + 1 ∨ k = x.1 + 1
  have hmem : ∀ x, x ∈ F ↔ x ∈ u ∧ (x.1 = k + 1 ∨ k = x.1 + 1) := fun x => Finset.mem_filter
  have hsum : finrank ℂ (L.corner (k + 2) ((v.2.out.1 : L.dualCarrier) : 𝔄) t) =
      ∑ x ∈ F, finrank ℂ (L.dual.corner (k + 1) v.2.out.1 (neighbourProjection L.dual k x)) *
        finrank ℂ (L.corner (k + 2) ((neighbourProjection L.dual k x : L.dualCarrier) : 𝔄) t) :=
    finrank_corner_map_eq_sum L L.dual L.dualCarrier.subtype
      (fun x hx => L.alg_mono 1 (k + 2) 0 (k + 2) (Nat.zero_le 1) le_rfl hx) F
      (neighbourProjection L.dual k)
      (fun x hx => isMinimalProjection_neighbourProjection L.dual ((hmem x).1 hx).2)
      (fun x hx y hy => eq_of_projectionEquiv_neighbourProjection L.dual ((hmem x).1 hx).2
        ((hmem y).1 hy).2)
      (L.dual.mem_alg_zero_of_le (Nat.le_succ k) hpB) hp ht fun r hr hpr => by
        subst hv
        rcases L.dual.exists_vertex_of_mul_eq v hr hpr with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
        · exact ⟨w, (hmem w).2 ⟨hu w (Or.inl hw), Or.inl hw⟩,
            by rwa [neighbourProjection_of_succ L.dual hw]⟩
        · exact ⟨w, (hmem w).2 ⟨hu w (Or.inr hw), Or.inr hw⟩,
            by rwa [neighbourProjection_of_pred L.dual hw]⟩
  have hfilter : ∑ x ∈ F, L.dual.wgraph.adj v x * a x =
      ∑ x ∈ u, L.dual.wgraph.adj v x * a x := by
    refine Finset.sum_filter_of_ne fun x _ hne => ?_
    by_contra hc
    rw [not_or] at hc
    refine left_ne_zero_of_mul hne ?_
    change (if x.1 = v.1 + 1 then _ else if v.1 = x.1 + 1 then _ else 0) = 0
    rw [if_neg (by omega), if_neg (by omega)]
  rw [hsum, ← hfilter]
  refine Finset.sum_congr rfl fun x hx => ?_
  rcases ((hmem x).1 hx).2 with h | h
  · rw [neighbourProjection_of_succ L.dual h, hup x h]
    exact congrArg (· * a x) (L.dual.adj_eq_finrank_corner hv h).symm
  · rw [neighbourProjection_of_pred L.dual h]
    subst h
    obtain ⟨hxB, -⟩ := L.dual.isMinimalProjection_out x rfl
    have h1 : finrank ℂ (L.dual.corner (x.1 + 1 + 1) v.2.out.1
        (x.2.out.1 * L.dual.e (x.1 + 1))) = L.dual.wgraph.adj v x := by
      rw [L.dual.finrank_corner_mul_e x.1 hp.isSelfAdjoint.star_eq hpB hxB.1
        hxB.2.1.isSelfAdjoint.star_eq]
      change _ = L.dual.principalGraph.adj v x
      rw [L.dual.principalGraph.adj_comm]
      exact (L.dual.adj_eq_finrank_corner rfl hv).symm
    have h2 : ((x.2.out.1 * L.dual.e (x.1 + 1) : L.dualCarrier) : 𝔄) =
        ((x.2.out.1 : L.dualCarrier) : 𝔄) * L.e (x.1 + 1 + 1) := by
      rw [← L.dual_e (Nat.succ_le_succ (Nat.zero_le x.1))]
      rfl
    rw [h1, h2, hdown x rfl]

/-- **The associativity constraint.** For a vertex `v` of the principal graph of the dual lattice
and a vertex `w` of the principal graph of the lattice, the paths made of a twisted edge at `v`
and an edge of the graph at `w` are as many as those made of an edge of the dual graph at `v` and
a twisted edge at `w`. The two finite sets have to contain the vertices one level above or below
`v`. -/
theorem sum_twistedAdj_mul_adj_eq (v : L.dual.PrincipalVertex) (w : L.PrincipalVertex)
    (u : Finset L.PrincipalVertex)
    (hu : ∀ x : L.PrincipalVertex, x.1 = v.1 + 1 ∨ v.1 = x.1 + 1 → x ∈ u)
    (u' : Finset L.dual.PrincipalVertex)
    (hu' : ∀ x : L.dual.PrincipalVertex, x.1 = v.1 + 1 ∨ v.1 = x.1 + 1 → x ∈ u') :
    ∑ x ∈ u, twistedAdj L v x * L.wgraph.adj x w =
      ∑ x ∈ u', L.dual.wgraph.adj v x * twistedAdj L x w := by
  obtain ⟨k, hk⟩ : ∃ k, v.1 = k := ⟨v.1, rfl⟩
  rw [hk] at hu hu'
  have hadj0 : ∀ x : L.PrincipalVertex, w.1 ≠ x.1 + 1 → x.1 ≠ w.1 + 1 →
      L.wgraph.adj x w = 0 := fun x h1 h2 => by
    change (if w.1 = x.1 + 1 then _ else if x.1 = w.1 + 1 then _ else 0) = 0
    rw [if_neg h1, if_neg h2]
  by_cases hcase : w.1 = k + 2 ∨ w.1 = k ∨ k = w.1 + 2
  swap
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro x _
      by_contra hne
      have h1 := fst_eq_of_twistedAdj_ne_zero L (right_ne_zero_of_mul hne)
      have h2 : x.1 = v.1 + 1 ∨ v.1 = x.1 + 1 := by
        by_contra hc
        rw [not_or] at hc
        refine left_ne_zero_of_mul hne ?_
        change (if x.1 = v.1 + 1 then _ else if v.1 = x.1 + 1 then _ else 0) = 0
        rw [if_neg hc.1, if_neg hc.2]
      omega
    · intro x _
      by_contra hne
      have h1 := fst_eq_of_twistedAdj_ne_zero L (left_ne_zero_of_mul hne)
      exact right_ne_zero_of_mul hne (hadj0 x (by omega) (by omega))
  rcases hcase with hw | hw | hw
  · -- the vertex two levels higher
    obtain ⟨hg, hgI⟩ := L.isMinimalProjection_out w hw
    have hgs := hg.2.1.isSelfAdjoint.star_eq
    have hkill : ∀ a, a ∈ L.basicIdeal (k + 2) →
        finrank ℂ (L.corner (k + 2) a w.2.out.1) = 0 := by
      intro a ha
      have h0 : L.corner (k + 2) a w.2.out.1 = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨x, hx, rfl⟩ := (L.mem_corner _).1 hy
        rw [L.mul_eq_zero_of_mem_basicIdeal (L.mul_mem_basicIdeal' hx ha) hg hgI]
        exact zero_mem _
      rw [h0, finrank_bot]
    rw [← finrank_corner_eq_sum_twistedAdj L v hk hgs u hu (fun x => L.wgraph.adj x w)
        (fun x hx => (L.adj_eq_finrank_corner hx hw).symm) fun x hx => ?_,
      ← finrank_corner_eq_sum_dual_adj L v hk hgs u' hu' (fun x => twistedAdj L x w)
        (fun x hx => (twistedAdj_eq_of_succ L hx hw).symm) fun x hx => ?_]
    · obtain ⟨hxB, -⟩ := coe_out_mem_and_isStarProjection L x (k := x.1) rfl
      have hmem : ((x.2.out.1 : L.dualCarrier) : 𝔄) * L.e (k + 1) ∈ L.basicIdeal (k + 2) := by
        refine Submodule.subset_span ⟨_, L.alg_mono 1 (x.1 + 1) 0 (k + 2) (Nat.zero_le 1)
          (by omega) hxB, 1, one_mem _, ?_⟩
        rw [mul_one]
        rfl
      rw [hkill _ hmem, twistedAdj_eq_zero L (by omega) (by omega)]
    · have hxB := L.isMinimalProjection_out x rfl
      have hmem : x.2.out.1 * L.e k ∈ L.basicIdeal (k + 1) := by
        refine Submodule.subset_span ⟨x.2.out.1, L.mem_alg_zero_of_le (by omega) hxB.1.1,
          1, one_mem _, ?_⟩
        rw [mul_one, Nat.add_sub_cancel]
      rw [hkill _ (L.basicIdeal_le_succ (k + 1) hmem), hadj0 x (by omega) (by omega)]
  · -- the vertex on the same level
    obtain ⟨hg, hgI⟩ := L.isMinimalProjection_out w hw
    have hgs := hg.2.1.isSelfAdjoint.star_eq
    have hts : star (w.2.out.1 * L.e (k + 1)) = w.2.out.1 * L.e (k + 1) :=
      (L.isStarProjection_mul_e k hg.1 hg.2.1).isSelfAdjoint.star_eq
    rw [← finrank_corner_eq_sum_twistedAdj L v hk hts u hu (fun x => L.wgraph.adj x w)
        (fun x hx => ?_) fun x hx => ?_,
      ← finrank_corner_eq_sum_dual_adj L v hk hts u' hu' (fun x => twistedAdj L x w)
        (fun x hx => (twistedAdj_eq_of_pred L hx hw).symm) fun x hx => ?_]
    · subst hx
      obtain ⟨hxB, -⟩ := coe_out_mem_and_isStarProjection L x (k := x.1) rfl
      rw [finrank_corner_mul_e_mul_e L (x.1 + 1)
        (L.alg_mono 1 (x.1 + 1) 0 (x.1 + 1) (Nat.zero_le 1) le_rfl hxB) hg.1]
      exact (twistedAdj_eq_of_succ L rfl hw).symm
    · obtain ⟨hxB, -⟩ := L.isMinimalProjection_out x hx
      rw [L.finrank_corner_mul_e k hxB.2.1.isSelfAdjoint.star_eq hxB.1 hg.1 hgs]
      change _ = L.principalGraph.adj x w
      rw [L.principalGraph.adj_comm]
      exact (L.adj_eq_finrank_corner hw hx).symm
    · subst hx
      obtain ⟨hxB, -⟩ := L.isMinimalProjection_out x rfl
      rw [L.finrank_corner_mul_e (x.1 + 1)
          (L.isStarProjection_mul_e x.1 hxB.1 hxB.2.1).isSelfAdjoint.star_eq
          (mul_mem (L.mem_alg_zero_of_le (by omega) hxB.1) (L.e_succ_mem_alg_zero x.1)) hg.1 hgs,
        L.finrank_corner_mul_e x.1 hgs hg.1 hxB.1 hxB.2.1.isSelfAdjoint.star_eq]
      exact (L.adj_eq_finrank_corner rfl hw).symm
  · -- the vertex two levels lower
    obtain ⟨hg, hgI⟩ := L.isMinimalProjection_out w (k := w.1) rfl
    have hgs := hg.2.1.isSelfAdjoint.star_eq
    set j := w.1 with hj
    have hg1 : w.2.out.1 * L.e (j + 1) ∈ L.alg 0 (j + 2) :=
      mul_mem (L.mem_alg_zero_of_le (by omega) hg.1) (L.e_succ_mem_alg_zero j)
    have hg1p := L.isStarProjection_mul_e j hg.1 hg.2.1
    have hg1I : w.2.out.1 * L.e (j + 1) ∈ L.basicIdeal (j + 2) := by
      refine Submodule.subset_span ⟨w.2.out.1, L.mem_alg_zero_of_le (by omega) hg.1, 1,
        one_mem _, ?_⟩
      rw [mul_one]
      rfl
    subst hw
    have hts := (L.isStarProjection_mul_e (j + 2) hg1 hg1p).isSelfAdjoint.star_eq
    rw [← finrank_corner_eq_sum_twistedAdj L v hk hts u hu (fun x => L.wgraph.adj x w)
        (fun x hx => ?_) fun x hx => ?_,
      ← finrank_corner_eq_sum_dual_adj L v hk hts u' hu' (fun x => twistedAdj L x w)
        (fun x hx => ?_) fun x hx => ?_]
    · obtain ⟨-, hxp⟩ := coe_out_mem_and_isStarProjection L x hx
      rw [twistedAdj_eq_zero L (by omega) (by omega),
        L.finrank_corner_comm _ hxp.isSelfAdjoint.star_eq hts]
      have h0 : L.corner (j + 2 + 2) (w.2.out.1 * L.e (j + 1) * L.e (j + 2 + 1))
          ((x.2.out.1 : L.dualCarrier) : 𝔄) = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨z, hz, rfl⟩ := (L.mem_corner _).1 hy
        rw [basicIdeal_mul_e_mul_mul_eq_zero L x hx hg1I hz]
        exact zero_mem _
      rw [h0, finrank_bot]
    · have hx' : x.1 = j + 1 := by omega
      obtain ⟨hxB, -⟩ := coe_out_mem_and_isStarProjection L x hx'
      rw [finrank_corner_mul_e_mul_e L (j + 2)
        (L.alg_mono 1 (j + 1 + 1) 0 (j + 2) (Nat.zero_le 1) le_rfl hxB) hg1]
      exact (twistedAdj_eq_of_pred L hx' hj.symm).symm
    · obtain ⟨hxB, hxI⟩ := L.isMinimalProjection_out x hx
      rw [L.finrank_corner_mul_e (j + 2) hxB.2.1.isSelfAdjoint.star_eq hxB.1 hg1
        hg1p.isSelfAdjoint.star_eq, hadj0 x (by omega) (by omega)]
      have h0 : L.corner (j + 2 + 1) (w.2.out.1 * L.e (j + 1)) x.2.out.1 = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨z, hz, rfl⟩ := (L.mem_corner _).1 hy
        rw [L.mul_mul_eq_zero_of_mem_basicIdeal (j + 2) hg1I hg1 hxB hxI hz]
        exact zero_mem _
      rw [h0, finrank_bot]
    · have hx' : x.1 = j + 1 := by omega
      obtain ⟨hxB, -⟩ := L.isMinimalProjection_out x hx'
      rw [L.finrank_corner_mul_e (j + 2)
          (L.isStarProjection_mul_e (j + 1) hxB.1 hxB.2.1).isSelfAdjoint.star_eq
          (mul_mem (L.mem_alg_zero_of_le (by omega) hxB.1) (L.e_succ_mem_alg_zero (j + 1))) hg1
          hg1p.isSelfAdjoint.star_eq,
        L.finrank_corner_mul_e (j + 1) hg1p.isSelfAdjoint.star_eq hg1 hxB.1
          hxB.2.1.isSelfAdjoint.star_eq,
        L.finrank_corner_mul_e j hxB.2.1.isSelfAdjoint.star_eq hxB.1 hg.1 hgs]
      change _ = L.principalGraph.adj x w
      rw [L.principalGraph.adj_comm]
      exact (L.adj_eq_finrank_corner hj.symm hx').symm

end SmallIndexSubfactors
