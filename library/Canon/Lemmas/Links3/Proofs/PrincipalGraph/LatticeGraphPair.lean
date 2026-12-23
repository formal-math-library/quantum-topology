import Canon.Lemmas.Links3.Proofs.PrincipalGraph.GraphPairState
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityLattice

/-!
# The graph pair of a λ-lattice

The principal graph and the dual principal graph of a standard λ-lattice, with the duality of their
vertices, are an official graph pair.

## Main definitions

* `Published3.Links.GraphPairRecord.ofMatching`: the graph pair of two graded graphs with a
  matching.
* `Published3.Links.GraphPairRecord.graphPair`: the graph pair of a λ-lattice.

## Main results

* `Published3.Links.GraphPairRecord.isMatchingOf_depthMatching`: the matching that the enumeration
  uses is the duality of this graph pair.
-/

namespace Published3.Links.GraphPairRecord

open LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration Subfactor.Gap

universe u

/-- The vertices of two graphs, as a family. -/
abbrev PairVertex (V V' : Type u) : Bool → Type u
  | true => V
  | false => V'

section

variable {V V' : Type u} {H : WGraph V} {H' : WGraph V'}

/-- The duality of a matching, on the vertices of both graphs. -/
noncomputable def matchingDual (M : DepthMatching H H') :
    (Σ b, PairVertex V V' b) → Σ b, PairVertex V V' b
  | ⟨true, v⟩ => if h : Odd (H.depth v) then ⟨false, (M.across _ h ⟨v, rfl⟩).1⟩
      else ⟨true, M.leftMap v⟩
  | ⟨false, v⟩ => if h : Odd (H'.depth v) then ⟨true, ((M.across _ h).symm ⟨v, rfl⟩).1⟩
      else ⟨false, M.rightMap v⟩

/-- Matched vertices are dual to each other. -/
theorem matchingDual_of_matched {M : DepthMatching H H'} {v : V} {w : V'} (h : M.Matched v w) :
    matchingDual M ⟨true, v⟩ = ⟨false, w⟩ ∧ matchingDual M ⟨false, w⟩ = ⟨true, v⟩ := by
  obtain ⟨n, hn, x, rfl, rfl⟩ := h
  have key (y : {w // H'.depth w = n}) (ho : Odd (H'.depth y.1)) :
      ((M.across _ ho).symm ⟨y.1, rfl⟩).1 = ((M.across n hn).symm y).1 := by
    obtain ⟨w, rfl⟩ := y
    rfl
  have ho : Odd (H'.depth (M.across n hn x).1) := (M.across n hn x).2.symm ▸ hn
  constructor
  · obtain ⟨v, rfl⟩ := x
    exact dif_pos hn
  · refine (dif_pos ho).trans (congrArg (Sigma.mk true) ((key _ ho).trans ?_))
    rw [Equiv.symm_apply_apply]

/-- At an even depth of the first graph the duality is the involution. -/
theorem matchingDual_true (M : DepthMatching H H') {v : V} (hv : Even (H.depth v)) :
    matchingDual M ⟨true, v⟩ = ⟨true, M.leftMap v⟩ :=
  dif_neg (Nat.not_odd_iff_even.2 hv)

/-- At an even depth of the second graph the duality is the involution. -/
theorem matchingDual_false (M : DepthMatching H H') {v : V'} (hv : Even (H'.depth v)) :
    matchingDual M ⟨false, v⟩ = ⟨false, M.rightMap v⟩ :=
  dif_neg (Nat.not_odd_iff_even.2 hv)

/-- Every vertex of odd depth is matched. -/
theorem exists_matched (M : DepthMatching H H') :
    (∀ v, Odd (H.depth v) → ∃ w, M.Matched v w) ∧ ∀ w, Odd (H'.depth w) → ∃ v, M.Matched v w :=
  ⟨fun v hv => ⟨_, _, hv, ⟨v, rfl⟩, rfl, rfl⟩, fun w hw =>
    ⟨_, _, hw, (M.across _ hw).symm ⟨w, rfl⟩, rfl, by rw [Equiv.apply_symm_apply]⟩⟩

variable {d d' : ℝ}

/-- The graph pair of two graded graphs with a matching of their depths. -/
noncomputable def ofMatching (hH : H.IsGraded d) (hH' : H'.IsGraded d')
    (hadj : ∀ v w, H.adj v w ≠ 0 → H.depth v = H.depth w + 1 ∨ H.depth w = H.depth v + 1)
    (hadj' : ∀ v w, H'.adj v w ≠ 0 → H'.depth v = H'.depth w + 1 ∨ H'.depth w = H'.depth v + 1)
    (M : DepthMatching H H') : GraphPair (PairVertex V V') where
  graph
    | true => ⟨H.adj, hH.adj_comm, H.base⟩
    | false => ⟨H'.adj, hH'.adj_comm, H'.base⟩
  depth
    | true => H.depth
    | false => H'.depth
  dual := matchingDual M
  depth_eq_zero b v := by
    cases b
    · exact ⟨hH'.eq_base v, fun h => h ▸ hH'.depth_base⟩
    · exact ⟨hH.eq_base v, fun h => h ▸ hH.depth_base⟩
  depth_adj b v w h := by
    cases b
    exacts [hadj' v w h, hadj v w h]
  exists_lower b v h := by
    cases b
    · obtain ⟨u, hu, hu'⟩ := hH'.exists_parent v h
      exact ⟨u, (hH'.adj_comm v u).trans_ne hu', hu.symm⟩
    · obtain ⟨u, hu, hu'⟩ := hH.exists_parent v h
      exact ⟨u, (hH.adj_comm v u).trans_ne hu', hu.symm⟩
  dual_dual x := by
    obtain ⟨_ | _, v⟩ := x
    · rcases Nat.even_or_odd (H'.depth v) with hv | hv
      · rw [matchingDual_false M hv, matchingDual_false M ((M.depth_rightMap v).symm ▸ hv),
          M.rightMap_rightMap]
      · obtain ⟨w, hw⟩ := (exists_matched M).2 v hv
        rw [(matchingDual_of_matched hw).2, (matchingDual_of_matched hw).1]
    · rcases Nat.even_or_odd (H.depth v) with hv | hv
      · rw [matchingDual_true M hv, matchingDual_true M ((M.depth_leftMap v).symm ▸ hv),
          M.leftMap_leftMap]
      · obtain ⟨w, hw⟩ := (exists_matched M).1 v hv
        rw [(matchingDual_of_matched hw).1, (matchingDual_of_matched hw).2]
  depth_dual x := by
    obtain ⟨_ | _, v⟩ := x
    · rcases Nat.even_or_odd (H'.depth v) with hv | hv
      · rw [matchingDual_false M hv]
        exact M.depth_rightMap v
      · obtain ⟨w, hw⟩ := (exists_matched M).2 v hv
        rw [(matchingDual_of_matched hw).2]
        exact hw.depth.1.symm
    · rcases Nat.even_or_odd (H.depth v) with hv | hv
      · rw [matchingDual_true M hv]
        exact M.depth_leftMap v
      · obtain ⟨w, hw⟩ := (exists_matched M).1 v hv
        rw [(matchingDual_of_matched hw).1]
        exact hw.depth.1
  dual_fst x := by
    obtain ⟨_ | _, v⟩ := x
    · rcases Nat.even_or_odd (H'.depth v) with hv | hv
      · rw [matchingDual_false M hv]
        exact iff_of_true rfl hv
      · obtain ⟨w, hw⟩ := (exists_matched M).2 v hv
        rw [(matchingDual_of_matched hw).2]
        exact iff_of_false nofun (Nat.not_even_iff_odd.2 hv)
    · rcases Nat.even_or_odd (H.depth v) with hv | hv
      · rw [matchingDual_true M hv]
        exact iff_of_true rfl hv
      · obtain ⟨w, hw⟩ := (exists_matched M).1 v hv
        rw [(matchingDual_of_matched hw).1]
        exact iff_of_false nofun (Nat.not_even_iff_odd.2 hv)

/-- The matching is the duality of its graph pair. -/
theorem isMatchingOf_ofMatching (hH : H.IsGraded d) (hH' : H'.IsGraded d')
    (hadj : ∀ v w, H.adj v w ≠ 0 → H.depth v = H.depth w + 1 ∨ H.depth w = H.depth v + 1)
    (hadj' : ∀ v w, H'.adj v w ≠ 0 → H'.depth v = H'.depth w + 1 ∨ H'.depth w = H'.depth v + 1)
    (M : DepthMatching H H') : IsMatchingOf M (ofMatching hH hH' hadj hadj' M) where
  depth_true _ := rfl
  depth_false _ := rfl
  adj_true _ _ := rfl
  adj_false _ _ := rfl
  dual_true _ := matchingDual_true M
  dual_false _ := matchingDual_false M
  dual_across _ _ h := (matchingDual_of_matched h).1

end

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **The graph pair of a λ-lattice**: its principal graph, its dual principal graph and the duality
of their vertices. -/
noncomputable def graphPair (hst : L.IsStandard) :
    GraphPair (PairVertex L.PrincipalVertex L.dual.PrincipalVertex) :=
  ofMatching (L.isGraded_wgraph hst) (L.dual.isGraded_wgraph (L.dual_isStandard hst))
    (fun _ _ h => not_not.1 fun hn => h (adj_eq_zero_of_not_next L hn))
    (fun _ _ h => not_not.1 fun hn => h (adj_eq_zero_of_not_next L.dual hn)) (depthMatching L hst)

/-- The matching given by duality is that of the graph pair. -/
theorem isMatchingOf_depthMatching (hst : L.IsStandard) :
    IsMatchingOf (depthMatching L hst) (graphPair hst) :=
  isMatchingOf_ofMatching _ _ _ _ _

end Published3.Links.GraphPairRecord
