/-
Sets of whole lines as kept rectangles.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Slide

/-!
# Disjoint squares as kept rectangles

Let disjoint connected closed sets consist of whole lines over proper arcs of blocks, each with a
marked line.  After the gluing rectangles are slid off them each is the lines over one arc between
marked points.  The blocks are cut along these arcs, so that the sets become rectangles of pairs
with marked ends, and the excess of pairs over blocks stays the same.

## Main results

* `SkeinStructure.Guts.Blocks.HasTraces.exists_keep`: the sets as kept rectangles.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {J : Type*} {Q : J → Set X}

/-- A connected set in a union of disjoint closed sets lies in one of them. -/
theorem subset_of_isPreconnected_finset {s : Finset J} (hQ : ∀ j, IsClosed (Q j))
    (hd : Pairwise fun i j => Disjoint (Q i) (Q j)) {S : Set X} (hS : IsPreconnected S)
    (hsub : S ⊆ ⋃ j ∈ s, Q j) {j : J} {y : X} (hy : y ∈ S) (hyj : y ∈ Q j) : S ⊆ Q j := by
  classical
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hS (Q j) (⋃ i ∈ s.erase j, Q i) (hQ j)
    ((s.erase j).finite_toSet.isClosed_biUnion fun i _ => hQ i) (fun x hx => ?_) ?_).resolve_right
      fun h => ?_
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hsub hx)
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hxi)
    · exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_erase.2 ⟨hij, hi⟩, hxi⟩)
  · refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx.2.2
    exact disjoint_left.1 (hd (Finset.ne_of_mem_erase hi)) hxi hx.2.1
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (h hy)
    exact disjoint_left.1 (hd (Finset.ne_of_mem_erase hi)) hyi hyj

/-- **One set cut out.**  With no crossing each of the sets is the lines over one arc; cutting
along it makes it a rectangle. -/
theorem HasTraces.exists_cut [T2Space X] [DecidableEq J] {b k : ℕ} {B : Blocks P W b k}
    {s : Finset J} {j : J} (hj : j ∈ s) (hQ : ∀ j, IsClosed (Q j))
    (hQc : ∀ j, IsPreconnected (Q j)) (hQne : ∀ j, (Q j).Nonempty)
    (hd : Pairwise fun i j => Disjoint (Q i) (Q j)) (hK : B.HasTraces (⋃ i ∈ s, Q i))
    (he : B.crossings (⋃ i ∈ s, Q i) = ∅) :
    ∃ (F : Blocks P W (b + 1) (k + 1)), F.HasTraces (⋃ i ∈ s.erase j, Q i) ∧
      F.crossings (⋃ i ∈ s.erase j, Q i) = ∅ ∧ F.rectangle (Fin.last k) = Q j ∧
      (∀ o t, t = 0 ∨ t = 1 →
        F.arc (Fin.last k, o) t ∈ F.marked (F.owner (Fin.last k, o))) ∧
      ∀ e : Fin k, F.rectangle e.castSucc = B.rectangle e ∧
        ∀ o t, B.arc (e, o) t ∈ B.marked (B.owner (e, o)) →
          F.arc (e.castSucc, o) t ∈ F.marked (F.owner (e.castSucc, o)) := by
  set K := ⋃ i ∈ s, Q i with hKdef
  choose n γ hγ hdis hend htr using hK.exists_arcs
  have hnocross : ∀ r z, z ∈ B.track K r → ¬ B.IsArcInner r z := by
    rintro r z hz ⟨i, t, rfl, -, -, rfl⟩
    exact notMem_empty _ (he.subset (show (i, t) ∈ B.crossings K from hz))
  have huniq : ∀ r z s r' p, z ∈ B.track K r → B.block r (z, s) = B.block r' p →
      r = r' ∧ (z, s) = p := by
    intro r z s r' p hz hp
    refine B.eq_of_notMem_arc hp fun i hi t ht => notMem_empty (i, t) (he.subset ?_)
    show B.arc i t ∈ B.track K (B.owner i)
    rw [hi, ht]
    exact hz
  obtain ⟨y, hy⟩ := hQne j
  obtain ⟨r, ⟨z, s₀⟩, rfl⟩ :=
    mem_iUnion.1 (B.iUnion_range.symm.subset (hK.subset (mem_iUnion₂.2 ⟨j, hj, hy⟩)))
  have hz := (hK.mem_iff r z s₀).1 (mem_iUnion₂.2 ⟨j, hj, hy⟩)
  rw [htr, mem_iUnion] at hz
  obtain ⟨i, hi⟩ := hz
  have hsub : ∀ r i, range (γ r i) ⊆ B.track K r := fun r i =>
    htr r ▸ subset_iUnion (fun i => range (γ r i)) i
  let lines : ∀ r, Fin (n r) → Set X := fun r i => B.block r '' (range (γ r i) ×ˢ univ)
  have hclosed : ∀ r i, IsClosed (lines r i) := fun r i =>
    (((isCompact_range (γ r i).continuous).prod isCompact_univ).image
      (B.block r).continuous).isClosed
  -- the set is the lines over one arc
  have hQj : Q j = lines r i := by
    refine Subset.antisymm ?_ ?_
    · have hcov : Q j ⊆ lines r i ∪ ⋃ p ∈ {p : Σ r, Fin (n r) | p ≠ ⟨r, i⟩}, lines p.1 p.2 := by
        intro x hx
        have hxK : x ∈ K := mem_iUnion₂.2 ⟨j, hj, hx⟩
        obtain ⟨r', ⟨z', s'⟩, rfl⟩ := mem_iUnion.1 (B.iUnion_range.symm.subset (hK.subset hxK))
        have hz' := (hK.mem_iff r' z' s').1 hxK
        rw [htr, mem_iUnion] at hz'
        obtain ⟨i', hi'⟩ := hz'
        by_cases hp : (⟨r', i'⟩ : Σ r, Fin (n r)) = ⟨r, i⟩
        · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hp
          exact Or.inl ⟨_, ⟨eq_of_heq h ▸ hi', trivial⟩, rfl⟩
        · exact Or.inr (mem_iUnion₂.2 ⟨⟨r', i'⟩, hp, _, ⟨hi', trivial⟩, rfl⟩)
      have hsep : ∀ x ∈ lines r i, ∀ p : Σ r, Fin (n r), p ≠ ⟨r, i⟩ → x ∉ lines p.1 p.2 := by
        rintro _ ⟨⟨w, u⟩, ⟨hw, -⟩, rfl⟩ ⟨r', i'⟩ hp ⟨⟨w', u'⟩, ⟨hw', -⟩, hww⟩
        obtain ⟨rfl, hq⟩ := huniq r w u r' _ (hsub r i hw) hww.symm
        obtain rfl : w = w' := congrArg Prod.fst hq
        exact disjoint_left.1 (hdis r fun hii => hp (by subst hii; rfl)) hw' hw
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 (hQc j) _ _ (hclosed r i)
        ((toFinite _).isClosed_biUnion fun p _ => hclosed p.1 p.2) hcov ?_).resolve_right
          fun h => ?_
      · refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx.2.2
        exact hsep x hx.2.1 p hp hxp
      · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (h hy)
        exact hsep _ ⟨_, ⟨hi, trivial⟩, rfl⟩ p hp hxp
    · refine subset_of_isPreconnected_finset (s := s) hQ hd (((isPreconnected_range
        (γ r i).continuous).prod
        isPreconnected_univ).image _ (B.block r).continuous.continuousOn) ?_
        ⟨_, ⟨hi, trivial⟩, rfl⟩ hy
      rintro _ ⟨⟨w, u⟩, ⟨hw, -⟩, rfl⟩
      exact (hK.mem_iff r w u).2 (hsub r i hw)
  -- the other sets
  set K' := ⋃ i ∈ s.erase j, Q i with hK'def
  have hK' : K' = K \ Q j := by
    ext x
    simp only [hK'def, hKdef, mem_iUnion, Finset.mem_erase, mem_sdiff, exists_prop]
    constructor
    · rintro ⟨i', ⟨hne, hi'⟩, hx⟩
      exact ⟨⟨i', hi', hx⟩, fun hxj => disjoint_left.1 (hd hne) hx hxj⟩
    · rintro ⟨⟨i', hi', hx⟩, hxj⟩
      exact ⟨i', ⟨fun he => hxj (he ▸ hx), hi'⟩, hx⟩
  have hpre : ∀ r' w u, B.block r' (w, u) ∈ K' ↔
      w ∈ B.track K r' ∧ ¬ (r' = r ∧ w ∈ range (γ r i)) := by
    intro r' w u
    rw [hK', mem_sdiff, hK.mem_iff, hQj]
    refine and_congr_right fun hw => not_congr ⟨?_, ?_⟩
    · rintro ⟨⟨w', u'⟩, ⟨hw', -⟩, he'⟩
      obtain ⟨rfl, hq⟩ := huniq r' w u r _ hw he'.symm
      exact ⟨rfl, (show w = w' from congrArg Prod.fst hq) ▸ hw'⟩
    · rintro ⟨rfl, hw'⟩
      exact ⟨_, ⟨hw', trivial⟩, rfl⟩
  have htr' : ∀ r' w, w ∈ B.track K' r' ↔
      w ∈ B.track K r' ∧ ¬ (r' = r ∧ w ∈ range (γ r i)) := fun r' w => hpre r' w 0
  have hT : B.HasTraces K' := by
    refine ⟨hK'.subset.trans (sdiff_subset.trans hK.subset), fun r' => ?_, fun x hx => ?_⟩
    · classical
      let ι := {i' : Fin (n r') // (⟨r', i'⟩ : Σ r, Fin (n r)) ≠ ⟨r, i⟩}
      refine ⟨_, fun p => γ r' ((Fintype.equivFin ι).symm p).1, fun p => hγ _ _,
        fun p p' hne => hdis r' fun h => hne ((Fintype.equivFin ι).symm.injective (Subtype.ext h)),
        fun p => hend _ _, ?_⟩
      ext ⟨w, u⟩
      rw [mem_preimage, hpre, mem_prod, and_iff_left (mem_univ u)]
      simp only [mem_iUnion]
      rw [htr, mem_iUnion]
      constructor
      · rintro ⟨⟨i', hi'⟩, hnot⟩
        refine ⟨Fintype.equivFin ι ⟨i', fun hp => hnot ?_⟩, by simpa using hi'⟩
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hp
        exact ⟨rfl, eq_of_heq h ▸ hi'⟩
      · rintro ⟨p, hp⟩
        refine ⟨⟨_, hp⟩, ?_⟩
        rintro ⟨rfl, hw⟩
        exact disjoint_left.1
          (hdis _ fun h => ((Fintype.equivFin ι).symm p).2 (congrArg (Sigma.mk _) h)) hp hw
    · obtain ⟨i', hi', hxi⟩ := mem_iUnion₂.1 hx
      have hxK : x ∈ K := mem_iUnion₂.2 ⟨i', Finset.mem_of_mem_erase hi', hxi⟩
      obtain ⟨m, hm, hmm⟩ := hK.meets x hxK
      refine ⟨m, (hQc i').subset_connectedComponentIn hxi (fun w hw =>
        mem_iUnion₂.2 ⟨i', hi', hw⟩) ?_, hmm⟩
      exact subset_of_isPreconnected_finset hQ hd isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) (mem_connectedComponentIn hxK) hxi hm
  -- the ends of the arc
  obtain ⟨φ, -, hφ⟩ := exists_anglePoint_eq (((hγ r i).norm_eq_one_iff 0).2 (Or.inl rfl)) 0
  obtain ⟨ψ, hψI, hψ⟩ := exists_anglePoint_eq (((hγ r i).norm_eq_one_iff 1).2 (Or.inr rfl)) φ
  have h1 : φ < ψ := lt_of_le_of_ne hψI.1 fun hφψ =>
    zero_ne_one (α := I) ((hγ r i).isEmbedding.injective (by rw [← hφ, ← hψ, hφψ]))
  have hfree : ∀ t, t = 0 ∨ t = 1 → B.IsFreeMark r (γ r i t) := fun t ht =>
    (hend r i t ht).resolve_right (hnocross r _ (hsub r i (mem_range_self t)))
  have hout : ∀ t, γ r i t ∉ B.track K' r := fun t h =>
    ((htr' r _).1 h).2 ⟨rfl, mem_range_self t⟩
  obtain ⟨F, M, hs, hch, hFK, hcard⟩ := hT.exists_split_across r h1 hψI.2
    (fun j' hj' => hφ ▸ (hfree 0 (Or.inl rfl)).2 j' hj')
    (fun j' hj' => hψ ▸ (hfree 1 (Or.inr rfl)).2 j' hj') (γ r i) (hγ r i) hφ.symm hψ.symm
    (hφ ▸ hout 0) (hψ ▸ hout 1) fun α _ hαK =>
      ⟨fun t _ ht _ => absurd ⟨rfl, ht⟩ ((htr' r _).1 (hαK (mem_range_self t))).2,
        fun t ht => absurd ⟨rfl, ht⟩ ((htr' r _).1 (hαK (mem_range_self t))).2⟩
  have hempty : B.crossings K' = ∅ := eq_empty_iff_forall_notMem.2 fun p hp =>
    notMem_empty _ (he.subset (show p ∈ B.crossings K from ((htr' _ _).1 hp).1))
  refine ⟨F, hFK, ?_, ?_, hs.chord_ends h1 hψI.2 (hφ ▸ (hfree 0 (Or.inl rfl)).1)
    (hψ ▸ (hfree 1 (Or.inr rfl)).1), fun e => ⟨?_, fun o t hm => ?_⟩⟩
  · have : B.track K' r ∩ range (γ r i) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun w hw => ((htr' r w).1 hw.1).2 ⟨rfl, hw.2⟩
    rw [this, hempty, ncard_empty, ncard_empty] at hcard
    exact (ncard_eq_zero hFK.finite_crossings).1 hcard
  · rw [hQj]
    ext x
    rw [F.mem_rectangle_iff false]
    simp only [hs.refines.owner_chord, hs.refines.arc_chord, Bool.false_eq_true, if_false, lines,
      mem_image, Prod.exists, mem_prod, mem_univ, and_true]
    simp only [← hs.refines.block_eq, hs.index_first]
    constructor
    · rintro ⟨t, u, rfl⟩
      exact ⟨_, _, hch.subset (mem_range_self t), rfl⟩
    · rintro ⟨w, u, hw, rfl⟩
      obtain ⟨t, ht⟩ := hch.symm.subset hw
      simp only at ht
      exact ⟨t, turnHeight (M.turn r.castSucc) u, by rw [turnHeight_turnHeight, ht]⟩
  · rw [hs.refines.rectangle_eq, Fin.succAbove_last]
  · have := (hs.refines.end_marked_iff e o t).1 hm
    rwa [Fin.succAbove_last] at this

/-- **The sets as kept rectangles.**  Disjoint connected closed sets of whole lines, each with a
marked line, are the rectangles of kept pairs with marked ends in blocks of the same union with
the same excess of pairs over blocks. -/
theorem HasTraces.exists_keep [T2Space X] [Fintype J] {b k : ℕ} {B : Blocks P W b k}
    (hQ : ∀ j, IsClosed (Q j)) (hQc : ∀ j, IsPreconnected (Q j)) (hQne : ∀ j, (Q j).Nonempty)
    (hd : Pairwise fun i j => Disjoint (Q i) (Q j)) (hK : B.HasTraces (⋃ j, Q j)) :
    ∃ (b' k' : ℕ) (B' : Blocks P W b' k') (keep : Finset (Fin k')),
      (∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
        B'.arc (e, o) t ∈ B'.marked (B'.owner (e, o))) ∧
      (∀ j, ∃ e ∈ keep, B'.rectangle e = Q j) ∧ (∀ e ∈ keep, ∃ j, B'.rectangle e = Q j) ∧
      (k' : ℤ) - b' = k - b := by
  classical
  obtain ⟨b₀, k₀, B₀, h₀, hk₀, he₀⟩ := hK.exists_without_crossings
  suffices ∀ (s : Finset J) {b k : ℕ} (C : Blocks P W b k) (keep : Finset (Fin k)),
      C.HasTraces (⋃ j ∈ s, Q j) → C.crossings (⋃ j ∈ s, Q j) = ∅ →
      (∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
        C.arc (e, o) t ∈ C.marked (C.owner (e, o))) →
      (∀ e ∈ keep, ∃ j, C.rectangle e = Q j) →
      (∀ j ∉ s, ∃ e ∈ keep, C.rectangle e = Q j) →
      ∃ (b' k' : ℕ) (B' : Blocks P W b' k') (keep' : Finset (Fin k')),
        (∀ e ∈ keep', ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
          B'.arc (e, o) t ∈ B'.marked (B'.owner (e, o))) ∧
        (∀ j, ∃ e ∈ keep', B'.rectangle e = Q j) ∧ (∀ e ∈ keep', ∃ j, B'.rectangle e = Q j) ∧
        (k' : ℤ) - b' = k - b by
    obtain ⟨b', k', B', keep, h1, h2, h3, h4⟩ := this Finset.univ B₀ ∅ (by simpa using h₀)
      (by simpa using he₀) (by simp) (by simp) (by simp)
    exact ⟨b', k', B', keep, h1, h2, h3, h4.trans hk₀⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro b k C keep _ _ hend hin hall
    exact ⟨b, k, C, keep, hend, fun j => hall j (Finset.notMem_empty j), hin, rfl⟩
  | insert j s hjs ih =>
    intro b k C keep hC he hend hin hall
    obtain ⟨F, hF, hFe, hlast, hlastend, hold⟩ :=
      hC.exists_cut (Finset.mem_insert_self j s) hQ hQc hQne hd he
    rw [Finset.erase_insert hjs] at hF hFe
    refine (fun h => ?_) (ih F (insert (Fin.last k) (keep.map Fin.castSuccEmb)) hF hFe ?_ ?_ ?_)
    · obtain ⟨b', k', B', keep', h1, h2, h3, h4⟩ := h
      exact ⟨b', k', B', keep', h1, h2, h3, by push_cast at h4; omega⟩
    · intro e he' o t ht
      rcases Finset.mem_insert.1 he' with rfl | he'
      · exact hlastend o t ht
      · obtain ⟨e, he'', rfl⟩ := Finset.mem_map.1 he'
        exact (hold e).2 o t (hend e he'' o t ht)
    · intro e he'
      rcases Finset.mem_insert.1 he' with rfl | he'
      · exact ⟨j, hlast⟩
      · obtain ⟨e, he'', rfl⟩ := Finset.mem_map.1 he'
        exact (hin e he'').imp fun i hi => ((hold e).1).trans hi
    · intro i hi
      by_cases hij : i = j
      · exact ⟨_, Finset.mem_insert_self _ _, hij ▸ hlast⟩
      · obtain ⟨e, he', hei⟩ := hall i (by simp [hij, hi])
        exact ⟨e.castSucc, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ he'),
          (hold e).1.trans hei⟩

end Blocks

end SkeinStructure.Guts

end
