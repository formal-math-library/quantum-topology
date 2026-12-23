/-
Invariant subgraphs of fat maps and their blow-ups.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpMap
import Canon.Lemmas.Surface.FatGraph.BoundaryImage
import Canon.Lemmas.Surface.FatGraph.Core

/-!
# Invariant subgraphs

* `Surface.FatGraph.FatMap.mem_subBlowUp_of_mem_blowUpWord`: the blown up map preserves the blown
  up subgraph of an invariant one.
* `Surface.FatGraph.exists_cyclicReduced`: every word is conjugate to a cyclically reduced one made
  of some of its darts.
* `Surface.FatGraph.Represents.exists_notMem_word`: no representative of a mapping class sends
  all edges into a proper subgraph.
-/

noncomputable section

open scoped Manifold

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

namespace FatMap

variable (g : FatMap G H) {A : Set H.Dart} {x y : g.Strands} {z : H.blowUp.Dart}

theorem exists_of_mem_forwardArc (h : z ∈ g.forwardArc x y) :
    ∃ p, z = .inr (p, true) ∧ H.SameVertex x.over p.1 := by
  by_cases hm : x.over ∈ H.marked
  · rw [forwardArc, dif_pos hm] at h
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact ⟨_, rfl, sameVertex_σ_pow _ i⟩
  · rw [g.forwardArc_of_notMem hm] at h
    simp at h

/-- The junctions at a vertex of the subgraph run in its blow-up. -/
theorem mem_subBlowUp_of_mem_junction (hxy : H.SameVertex x.over y.over)
    (hA : ∃ a ∈ A, H.SameVertex x.over a) (h : z ∈ g.junction x y) : z ∈ H.subBlowUp A := by
  obtain ⟨a, ha, hxa⟩ := hA
  unfold junction at h
  split_ifs at h
  · simp at h
  · obtain ⟨p, rfl, hp⟩ := g.exists_of_mem_forwardArc h
    exact ⟨a, ha, hp.symm.trans hxa⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    obtain ⟨p, rfl, hp⟩ := g.exists_of_mem_forwardArc (List.mem_reverse.1 hz)
    exact ⟨a, ha, hp.symm.trans (hxy.symm.trans hxa)⟩

theorem mem_subBlowUp_of_mem_innerWord {d : G.Dart} (hd : ∀ e ∈ g.word d, e ∈ A) :
    ∀ k, z ∈ g.innerWord d k → z ∈ H.subBlowUp A
  | 0, h => by simp [innerWord] at h
  | k + 1, h => by
    rw [innerWord] at h
    split_ifs at h with hk
    · simp only [List.mem_append] at h
      rcases h with h | h | h
      · exact mem_subBlowUp_of_mem_innerWord hd k h
      · rcases Nat.eq_zero_or_pos k with rfl | h0
        · simp at h
        rw [g.junctionAt_of_pos h0 hk] at h
        have hv := g.sameVertex_over (g.sameVertex_strandCross (s := ⟨d, ⟨k, hk⟩⟩) h0.ne')
        exact g.mem_subBlowUp_of_mem_junction hv ⟨_, hd _ (List.getElem_mem hk), hv⟩ h
      · rw [List.eq_of_mem_singleton h]
        exact hd _ (List.getElem_mem hk)
    · exact mem_subBlowUp_of_mem_innerWord hd k (by simpa using h)

/-- The blown up map carries a blown up subgraph into the blow-up of a subgraph holding the
images. -/
theorem mem_subBlowUp_of_mem_blowUpWord {B : Set G.Dart} (hA : ∀ d ∈ A, H.τ d ∈ A)
    (hB : ∀ d ∈ B, ∀ e ∈ g.word d, e ∈ A) {x : G.blowUp.Dart} (hx : x ∈ G.subBlowUp B)
    (hz : z ∈ g.blowUpWord x) : z ∈ H.subBlowUp A := by
  have hbase : ∀ d ∈ B, g.base d ∈ A := fun d hd => by
    rw [g.base_eq]
    exact hB d hd _ (List.head_mem _)
  have hfirst : ∀ {a b : G.Dart}, G.SameVertex a b →
      H.SameVertex (g.first a).over (g.first b).over :=
    fun h => g.sameVertex_over (g.sameVertex_first h)
  rcases x with d | ⟨d, b⟩
  · have hd : d ∈ B := hx
    rw [blowUpWord, edgeWord_eq] at hz
    simp only [List.mem_append] at hz
    have hlast : ∃ a ∈ A, H.SameVertex (g.first (G.τ d)).over a := by
      refine ⟨(g.first (G.τ d)).over, ?_, SameVertex.refl H _⟩
      obtain ⟨y, hy, he⟩ := List.mem_map.1 (show g.base (G.τ d) ∈ H.revWalk (g.word d) from
        g.word_τ d ▸ g.base_eq (G.τ d) ▸ List.head_mem _)
      rw [g.over_first, ← he]
      exact hA _ (hB d hd y (List.mem_reverse.1 hy))
    rcases hz with (hz | hz) | hz
    · refine g.mem_subBlowUp_of_mem_junction (hfirst (sameVertex_rep d))
        ⟨g.base d, hbase d hd, ?_⟩ hz
      rw [← g.over_first d]
      exact hfirst (sameVertex_rep d)
    · exact g.mem_subBlowUp_of_mem_innerWord (hB d hd) _ hz
    · exact g.mem_subBlowUp_of_mem_junction (hfirst (sameVertex_rep (G.τ d))).symm hlast hz
  · obtain ⟨a, ha, hda⟩ : ∃ a ∈ B, G.SameVertex d.1 a := hx
    have key : ∀ z ∈ g.forwardArc (g.first d.1) (g.first (G.σ d.1)), z ∈ H.subBlowUp A ∧
        H.blowUp.τ z ∈ H.subBlowUp A := fun z hz => by
      obtain ⟨p, rfl, hp⟩ := g.exists_of_mem_forwardArc hz
      have hpa : ∃ a ∈ A, H.SameVertex p.1 a := ⟨g.base a, hbase a ha,
        hp.symm.trans (g.over_first a ▸ hfirst hda)⟩
      exact ⟨hpa, hpa⟩
    cases b
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact (key y (List.mem_reverse.1 hy)).2
    · exact (key z hz).1

end FatMap

/-- Every word is conjugate, up to backtracks, to a cyclically reduced one made of some of its
darts. -/
theorem exists_cyclicReduced (x : List G.Dart) :
    ∃ w m, G.IsReduced (m ++ m) ∧ m ⊆ x ∧ G.PathEquiv x (w ++ m ++ G.revWalk w) := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  subst hn
  by_cases hr : G.IsReduced x
  swap
  · obtain ⟨y, hy⟩ : ∃ y, G.Cancels x y := by
      rcases (reflTransGen_cancels_reduce x).cases_head with he | ⟨y, hy, -⟩
      · exact absurd (he ▸ isReduced_reduce x) hr
      · exact ⟨y, hy⟩
    obtain ⟨p, q, a⟩ := hy
    obtain ⟨w, m, hm, hsub, hh⟩ := ih (p ++ q).length (by simp) _ rfl
    refine ⟨w, m, hm, fun z hz => ?_, (Cancels.intro p q a).pathEquiv.trans hh⟩
    have := hsub hz
    simp only [List.mem_append, List.mem_cons] at this ⊢
    tauto
  by_cases hd : G.IsReduced (x ++ x)
  · exact ⟨[], x, hd, fun z hz => hz, by simpa using PathEquiv.refl (G := G) x⟩
  rw [isReduced_append_iff] at hd
  push Not at hd
  obtain ⟨b, hb, a, ha, hab⟩ := hd hr hr
  obtain ⟨m, rfl⟩ : ∃ m, x = a :: (m ++ [b]) := by
    match x, hb, ha with
    | [_], hb, ha =>
      obtain rfl : b = a := (Option.some.inj hb).symm.trans (Option.some.inj ha)
      exact absurd hab.symm (G.τ_ne _)
    | c :: d :: t, hb, ha =>
      obtain rfl : c = a := Option.some.inj ha
      refine ⟨(d :: t).dropLast, ?_⟩
      rw [Option.mem_def, List.getLast?_cons_cons,
        List.getLast?_eq_some_getLast (List.cons_ne_nil d t), Option.some.injEq] at hb
      rw [← hb, List.dropLast_append_getLast]
  obtain ⟨w, m', hm, hsub, hh⟩ := ih m.length (by simp) m rfl
  refine ⟨a :: w, m', hm,
    fun z hz => List.mem_cons_of_mem a (List.mem_append_left _ (hsub hz)), ?_⟩
  have hb' : b = G.τ a := by rw [hab, G.τ_τ]
  have := ((PathEquiv.refl [a]).append hh).append (PathEquiv.refl [G.τ a])
  simpa [hb', List.append_assoc] using this

section Represents

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}

/-- No representative of a mapping class sends all edges into a proper subgraph. -/
theorem Represents.exists_notMem_word {g : FatMap G G} (hg : Represents g f)
    (hleaf : ∀ d, G.blowUp.σ d ≠ d) {A : Set G.Dart} (hA : G.IsSubgraph A) (hA' : A ≠ Set.univ) :
    ∃ d, ∃ e ∈ g.word d, e ∉ A := by
  by_contra hcon
  push Not at hcon
  obtain ⟨gb, hw, hb⟩ := g.exists_blowUpMap
  obtain ⟨π, -, hsurj, hπ⟩ := hg.exists_boundaryPerm hw hb
  have hall : ∀ z : G.blowUp.Dart, z ∈ G.subBlowUp A := by
    intro z
    obtain ⟨d, hd⟩ := hsurj z
    obtain ⟨w, L, hL, -, hconj⟩ := hπ d
    have hsub : ∀ y ∈ gb.wordImage (G.blowUp.cycleWord d), y ∈ G.subBlowUp A := fun y hy => by
      obtain ⟨x, -, hy⟩ := List.mem_flatMap.1 hy
      refine g.mem_subBlowUp_of_mem_blowUpWord hA (B := Set.univ) (fun e _ => hcon e) ?_ (hw ▸ hy)
      rcases x with x | ⟨x, b⟩
      exacts [trivial, ⟨x.1, trivial, SameVertex.refl G _⟩]
    have hcyc : G.blowUp.IsReduced (G.blowUp.cycleWord (π d) ++ G.blowUp.cycleWord (π d)) := by
      have hp : G.blowUp.next^[G.blowUp.cyclePeriod (π d)] (π d) = π d :=
        Function.iterate_minimalPeriod
      have e : G.blowUp.cycleWord (π d) ++ G.blowUp.cycleWord (π d) =
          (List.range (G.blowUp.cyclePeriod (π d) + G.blowUp.cyclePeriod (π d))).map
            (G.blowUp.next^[·] (π d)) := by
        rw [cycleWord, List.range_add, List.map_append, List.map_map]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        show _ = G.blowUp.next^[_ + i] _
        rw [add_comm _ i, Function.iterate_add_apply, hp]
      rw [e, IsReduced, List.isChain_iff_getElem]
      intro i hi
      simp only [List.getElem_map, List.getElem_range, Function.iterate_succ_apply']
      exact hleaf _
    have hLr : G.blowUp.IsReduced (L ++ L) := by
      rcases hL with rfl | rfl
      · exact hcyc
      · rw [← revWalk_append]
        exact hcyc.revWalk
    obtain ⟨w', m, hm, hmsub, hh⟩ := exists_cyclicReduced (gb.wordImage (G.blowUp.cycleWord d))
    have h' := hconj.symm.trans hh
    have h'' : G.blowUp.PathEquiv L
        ((G.blowUp.revWalk w ++ w') ++ m ++ G.blowUp.revWalk (G.blowUp.revWalk w ++ w')) := by
      simpa [List.append_assoc] using (show G.blowUp.PathEquiv (w' ++ m ++ G.blowUp.revWalk w')
        (G.blowUp.revWalk (G.blowUp.revWalk w) ++ L ++ G.blowUp.revWalk w) by
          simpa using h'.symm).conj
    obtain ⟨r, hr⟩ := eq_rotate_of_conj hLr hm h''
    have hLsub : ∀ y ∈ L, y ∈ G.subBlowUp A := fun y hy =>
      hsub y (hmsub (List.mem_rotate.1 (hr ▸ hy)))
    obtain ⟨k, hk⟩ := hd
    have hz : z ∈ G.blowUp.cycleWord (π d) :=
      List.mem_map.2 ⟨_, List.mem_range.2 ((Int.toNat_lt (Int.emod_nonneg _
        (Int.natCast_ne_zero.2 (cyclePeriod_pos _).ne'))).2 (Int.emod_lt_of_pos _
          (Int.natCast_pos.2 (cyclePeriod_pos _)))), hk⟩
    rcases hL with rfl | rfl
    · exact hLsub z hz
    · have := isSubgraph_subBlowUp hA _
        (hLsub (G.blowUp.τ z) (List.mem_map.2 ⟨z, List.mem_reverse.2 hz, rfl⟩))
      rwa [G.blowUp.τ_τ] at this
  exact hA' (Set.eq_univ_of_forall fun x => hall (.inl x))

end Represents

end FatGraph

end Surface

end
