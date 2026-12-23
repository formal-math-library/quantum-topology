import Canon.Lemmas.WFoam.SKTG.OpenedSkeleton
import Canon.Lemmas.WFoam.ChordRel.Region

/-!
# Joining ends of arrow diagrams on one skeleton

Some tangle ends of the diagrams on one skeleton are identified, edges are joined at some of
them and the others are numbered anew. When the legs stay, this respects the relations of arrow
diagrams, so it is a linear map.

## Main results

* `WFoamB.ArrowSpace.exists_closing_desc`: the linear map.
-/

namespace WFoamB

open Diagram ArrowFlow SKTG ChordRel

namespace Diagram

variable {σ τ : Type}

/-- Renaming the ends commutes with putting a mark next to an end whose new name is new to the
other ends of the edges. -/
theorem mapEnds_insertAt {f : End → End} {ε : End} {d : Diagram σ}
    (hf : ∀ e ∈ d.starts ++ d.stops, f e = f ε → e = ε) (x : Mark) :
    (insertAt ε x d).mapEnds f = insertAt (f ε) x (d.mapEnds f) := by
  unfold insertAt Diagram.mapEnds
  simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
    List.map_map]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply]
  by_cases h1 : s.1 = ε
  · rw [if_pos h1, if_pos (congrArg f h1)]
  · rw [if_neg h1,
      if_neg fun e => h1 (hf _ (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)) e)]
    by_cases h2 : s.2.2 = ε
    · rw [if_pos h2, if_pos (congrArg f h2)]
    · rw [if_neg h2,
        if_neg fun e => h2 (hf _ (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩)) e)]

/-- The ends of the edges of diagrams on one skeleton. -/
theorem SameEdges.strandEnds_perm {d : Diagram σ} {d' : Diagram τ} (h : SameEdges d d') :
    d'.strandEnds.Perm d.strandEnds := by
  have := h.2.2.2.1.flatMap_right fun p : End × End => [p.1, p.2]
  simpa [Diagram.strandEnds, List.flatMap_map] using this

end Diagram

namespace ChordRel.Closing

/-- A closing step keeps two ways to write one arrow diagram ways to write one. -/
theorem same_finish {P : Closing} {C C' : Diagram Unit} (h : Same C C') (hC : P.Ready C) :
    Same (P.finish C) (P.finish C') := by
  have key : ∀ εs : List End, Same (εs.foldr Diagram.fuse C) (εs.foldr Diagram.fuse C') := by
    intro εs
    induction εs with
    | nil => exact h
    | cons ε εs ih =>
      obtain ⟨hs, ht⟩ := nodup_foldr_fuse εs hC.1 hC.2.1
      exact ih.fuse hs ht ε
  obtain ⟨-, -, h3, h4, h5, h6⟩ := (key P.fused).mapEnds P.ren
  exact ⟨rfl, rfl, h3, h4, h5, h6⟩

/-- Being ready depends only on the skeleton. -/
theorem ready_of_sameEdges {P : Closing} {C C' : Diagram Unit} (h : SameEdges C C')
    (hC : P.Ready C) : P.Ready C' :=
  hC.congr h.2.2.2.1

end ChordRel.Closing

namespace ArrowSpace

variable {K : Type*} [Field K]

open Classical in
/-- **Joining ends respects the relations.** On the diagrams on the skeleton of `G`, without
caps, renaming the ends by `μ` and closing by `P` is a linear map when both keep the legs apart
and the result has a skeleton. -/
theorem exists_closing_desc {G : Diagram Unit} (hc : G.caps = 0) (μ : End → End)
    (P : Closing) (hP : P.Ready (G.mapEnds μ)) (hv : P.vertices = G.vertices) {R : List End}
    (hE : (G.mapEnds μ).strandEnds.Perm (P.fused ++ P.fused ++ R))
    (hR : (R.map P.ren).Perm (skelEnds P.ends P.vertices.length 0))
    (hleg : ∀ v l, v < G.vertices.length → μ (End.leg v l) = End.leg v l ∧
      P.ren (End.leg v l) = End.leg v l ∧ End.leg v l ∉ P.fused ∧
      (∀ e ∈ G.starts ++ G.stops, μ e = End.leg v l → e = End.leg v l) ∧
      ∀ e ∈ G.starts ++ G.stops, μ e ∉ P.fused → P.ren (μ e) = End.leg v l →
        μ e = End.leg v l) :
    ∃ Φ : Raw K true →ₗ[K] Raw K true, ∀ d : Diagram Unit, d.Valid → SameEdges G d →
      Φ (of K true d) = of K true (P.finish (d.mapEnds μ)) ∧ (P.finish (d.mapEnds μ)).Valid := by
  have hready : ∀ d : Diagram Unit, SameEdges G d → P.Ready (d.mapEnds μ) := fun d h =>
    Closing.ready_of_sameEdges (h.mapEnds μ) hP
  have hvalid : ∀ d : Diagram Unit, d.Valid → SameEdges G d → (P.finish (d.mapEnds μ)).Valid := by
    intro d hd h
    refine ⟨Closing.hasSkeleton_finish (hready d h) ((h.mapEnds μ).strandEnds_perm.trans hE) ?_,
      ((P.marks_finish_perm _).filter _).trans ?_⟩
    · rw [show (d.mapEnds μ).caps = G.caps from h.2.2.1, hc]
      exact hR
    · rw [marks_mapEnds', Closing.chords_finish]
      exact hd.2
  let ψ : Diagram Unit → Raw K true := fun d => of K true (P.finish (d.mapEnds μ))
  let φ : Diagram Unit → Raw K true := fun d => if d.Valid ∧ SameEdges G d then ψ d else 0
  let Φ₀ := Finsupp.linearCombination K φ
  suffices H : ideal K true ≤ LinearMap.ker Φ₀ by
    refine ⟨(ideal K true).liftQ Φ₀ H, fun d hd h => ⟨?_, hvalid d hd h⟩⟩
    show Φ₀ (Finsupp.single d 1) = _
    simp only [Φ₀, Finsupp.linearCombination_single, one_smul, φ]
    exact if_pos ⟨hd, h⟩
  have zero : ∀ {r : Diagram Unit →₀ K}, r ∈ ArrowRel K true → mk K true r = 0 := fun hr =>
    (Submodule.Quotient.mk_eq_zero _).2 (subset_ideal K true hr)
  have terms : ∀ (d : Diagram Unit) (ts : List (ℤ × Diagram Unit)),
      (∀ t ∈ ts, t.2.Valid ∧ SameEdges d t.2) →
      (SameEdges G d → (ts.map fun t => (t.1 : K) • ψ t.2).sum = 0) →
      ArrowRel.formalSum K ts ∈ LinearMap.ker Φ₀ := by
    intro d ts hts h
    rw [LinearMap.mem_ker, linearCombination_formalSum]
    by_cases hg : SameEdges G d
    · refine Eq.trans ?_ (h hg)
      refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      simp only [φ, if_pos (And.intro (hts t ht).1 (hg.trans (hts t ht).2))]
    · refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      simp only [φ, if_neg fun h : t.2.Valid ∧ SameEdges G t.2 =>
        hg (h.2.trans (hts t ht).2.symm), smul_zero]
  have bind : ∀ (d : Diagram Unit) (f : Mark → List Mark),
      P.finish ((d.bindMarks f).mapEnds μ) = (P.finish (d.mapEnds μ)).bindMarks f := fun d f => by
    rw [← bindMarks_mapEnds, Closing.finish_bindMarks]
  have re : ∀ (d : Diagram Unit) (m m' : Mark) (b : Bool),
      P.finish ((ArrowRel.reattach d m m' b).mapEnds μ) =
        ArrowRel.reattach (P.finish (d.mapEnds μ)) m m' b := fun d m m' b => bind d _
  have keep : ∀ (d : Diagram Unit) (m m' : Mark) (b : Bool),
      SameEdges d (ArrowRel.reattach d m m' b) := fun d _ _ _ => sameEdges_bindMarks _ d
  have hmarks : ∀ (d : Diagram Unit), (P.finish (d.mapEnds μ)).marks.Perm d.marks := fun d =>
    (P.marks_finish_perm _).trans (List.Perm.of_eq (marks_mapEnds' _ _))
  have hchords : ∀ (d : Diagram Unit), (P.finish (d.mapEnds μ)).chords = d.chords := fun d =>
    Closing.chords_finish P _
  refine (le_of_eq (ideal_eq_span K true)).trans (Submodule.span_le.2 fun r hr => ?_)
  refine forall_mem_arrowRel K true (P := fun r => r ∈ LinearMap.ker Φ₀) ?same ?rename ?tc ?fourT
    ?ri ?vi ?cp (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) hr
  case same =>
    intro d d' hd hd' h
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [Φ₀, Finsupp.linearCombination_single, one_smul, φ]
    by_cases hg : SameEdges G d
    · rw [if_pos ⟨hd, hg⟩, if_pos ⟨hd', hg.trans h.sameEdges⟩]
      exact of_eq_of_same K true (hvalid d hd hg) (hvalid d' hd' (hg.trans h.sameEdges))
        (Closing.same_finish (h.mapEnds μ) (hready d hg))
    · rw [if_neg fun e => hg e.2, if_neg fun e => hg (e.2.trans h.sameEdges.symm)]
  case rename =>
    intro d σ hd hd'
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [Φ₀, Finsupp.linearCombination_single, one_smul, φ]
    have hse : SameEdges d (d.mapMarks (Mark.map σ)) := sameEdges_mapMarks _ d
    by_cases hg : SameEdges G d
    · rw [if_pos ⟨hd, hg⟩, if_pos ⟨hd', hg.trans hse⟩]
      refine sub_eq_zero.1 ((map_sub (mk K true) _ _).symm.trans (zero (Or.inl (Or.inl (Or.inl
        (Or.inl (Or.inl (Or.inl ⟨_, _, hvalid d hd hg, hvalid _ hd' (hg.trans hse),
          Or.inr ⟨σ, ?_⟩, rfl⟩))))))))
      rw [ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks, bind]
    · rw [if_neg fun e => hg e.2, if_neg fun e => hg (e.2.trans hse.symm)]
  case tc =>
    intro d a b hd ha hb hab
    refine terms d _ (fun t ht => ?_) fun hg => ?_
    · unfold ArrowRel.tcTerms at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        exact ⟨valid_reattach hd (fun h => hab (Sum.inl.inj (Sum.inl.inj h))) (over_ne_wen a)
          (over_ne_wen b) (over_mem_marks hd ha) (over_mem_marks hd hb) _, keep d _ _ _⟩
    · have h0 := zero (r := ArrowRel.formalSum K (ArrowRel.tcTerms (P.finish (d.mapEnds μ)) a b))
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, a, b, hvalid d hd hg,
          by rw [Finset.mem_range, hchords]; exact ha, by rw [Finset.mem_range, hchords]; exact hb,
          hab, Or.inl rfl⟩))))))
      rw [mk_formalSum] at h0
      simpa only [ArrowRel.tcTerms, List.map_cons, List.map_nil, ψ, re] using h0
  case fourT =>
    intro d a b hd ha hb hab
    refine terms d _ (fun t ht => ?_) fun hg => ?_
    · unfold ArrowRel.fourTTerms at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      have hu := under_mem_marks hd ha
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨valid_reattach hd (over_ne_under b a).symm (under_ne_wen a) (over_ne_wen b) hu
          (over_mem_marks hd hb) _, keep d _ _ _⟩
      · exact ⟨valid_reattach hd (over_ne_under b a).symm (under_ne_wen a) (over_ne_wen b) hu
          (over_mem_marks hd hb) _, keep d _ _ _⟩
      · exact ⟨valid_reattach hd (fun h => hab (Sum.inr.inj (Sum.inl.inj h))) (under_ne_wen a)
          (under_ne_wen b) hu (under_mem_marks hd hb) _, keep d _ _ _⟩
      · exact ⟨valid_reattach hd (fun h => hab (Sum.inr.inj (Sum.inl.inj h))) (under_ne_wen a)
          (under_ne_wen b) hu (under_mem_marks hd hb) _, keep d _ _ _⟩
    · have h0 := zero (r := ArrowRel.formalSum K (ArrowRel.fourTTerms (P.finish (d.mapEnds μ)) a b))
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, a, b, hvalid d hd hg,
          by rw [Finset.mem_range, hchords]; exact ha, by rw [Finset.mem_range, hchords]; exact hb,
          hab, Or.inr rfl⟩))))))
      rw [mk_formalSum] at h0
      simpa only [ArrowRel.fourTTerms, List.map_cons, List.map_nil, ψ, re] using h0
  case ri =>
    intro d a hd ha
    refine terms d _ (fun t ht => ?_) fun hg => ?_
    · unfold ArrowRel.riTerms at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        exact ⟨valid_reattach hd (over_ne_under a a).symm (under_ne_wen a) (over_ne_wen a)
          (under_mem_marks hd ha) (over_mem_marks hd ha) _, keep d _ _ _⟩
    · have h0 := zero (r := ArrowRel.formalSum K (ArrowRel.riTerms (P.finish (d.mapEnds μ)) a))
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, _, a, hvalid d hd hg,
          by rw [Finset.mem_range, hchords]; exact ha, rfl⟩)))))
      rw [mk_formalSum] at h0
      simpa only [ArrowRel.riTerms, List.map_cons, List.map_nil, ψ, re] using h0
  case vi =>
    intro d v m hd hv' hm hw
    refine terms d _ (fun t ht => ?_) fun hg => ?_
    · unfold ArrowRel.viTerms at ht
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
      exact ⟨valid_insertAt_rmF hd hw hm (exists_strand_leg hd hv' l),
        (sameEdges_bindMarks _ d).trans (sameEdges_insertAt _ m _)⟩
    · have hvG : v < G.vertices.length := by rw [← hg.2.1]; exact hv'
      have h0 := zero (r := ArrowRel.formalSum K (ArrowRel.viTerms (P.finish (d.mapEnds μ)) v m))
        (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, v, m, hvalid d hd hg,
          by rw [Finset.mem_range]
             show v < P.vertices.length
             rw [hv]
             exact hvG,
          (hmarks d).symm.subset hm, hw, rfl⟩))))
      rw [mk_formalSum, ArrowRel.viTerms, List.map_map] at h0
      rw [ArrowRel.viTerms, List.map_map]
      refine Eq.trans (congrArg List.sum (List.map_congr_left fun l _ => ?_)) h0
      obtain ⟨hμ, hren, hnf, hinj, hstay⟩ := hleg v l hvG
      set d₀ := d.bindMarks (rmF m) with hd₀
      have hg₀ : SameEdges G d₀ := hg.trans (sameEdges_bindMarks _ d)
      have hmem : ∀ {e}, e ∈ d₀.starts ++ d₀.stops → e ∈ G.starts ++ G.stops := fun {e} he =>
        (List.mem_append.1 he).elim (fun h => List.mem_append_left _ (hg₀.starts_perm.mem_iff.1 h))
          fun h => List.mem_append_right _ (hg₀.stops_perm.mem_iff.1 h)
      have hst : P.Stays (End.leg v l) (d₀.mapEnds μ) := ⟨hnf, fun e he hef heq => by
        rw [hren] at heq
        rw [starts_mapEnds, stops_mapEnds, ← List.map_append] at he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        exact hstay x (hmem hx) hef heq⟩
      have hdis : End.leg v l ∈ (d₀.mapEnds μ).starts → End.leg v l ∉ (d₀.mapEnds μ).stops := by
        rw [starts_mapEnds, stops_mapEnds]
        intro h h'
        obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
        obtain ⟨y, hy, hye⟩ := List.mem_map.1 h'
        rw [hinj x (hmem (List.mem_append_left _ hx)) hxe] at hx
        rw [hinj y (hmem (List.mem_append_right _ hy)) hye] at hy
        have hs : (d.bindMarks (rmF m)).HasSkeleton := by
          show (d.bindMarks (rmF m)).strandEnds.Perm _
          rw [strandEnds_bindMarks]
          exact hd.1
        exact HasSkeleton.not_mem_stops hs hx hy
      have hiso : (P.finish (d.mapEnds μ)).isOut (End.leg v l) = d.isOut (End.leg v l) := by
        have e0 : (P.finish (d₀.mapEnds μ)).isOut (End.leg v l) =
            (P.finish (d.mapEnds μ)).isOut (End.leg v l) := by
          rw [hd₀, bind, bindMarks_eq_reword, isOut_reword]
        rw [← e0, ← hren, Closing.isOut_finish (hready _ hg₀) hst, hren,
          Bool.eq_iff_iff, isOut_iff, isOut_iff, stops_mapEnds, List.mem_map]
        constructor
        · rintro ⟨x, hx, hxe⟩
          rw [hinj x (hmem (List.mem_append_right _ hx)) hxe] at hx
          exact (sameEdges_bindMarks (rmF m) d).stops_perm.mem_iff.1 hx
        · exact fun h => ⟨_, (sameEdges_bindMarks (rmF m) d).stops_perm.mem_iff.2 h, hμ⟩
      simp only [Function.comp_apply, ψ, hiso]
      refine congrArg (fun X => ((if d.isOut (End.leg v l) then 1 else -1 : ℤ) : K) •
        of K true X) ?_
      rw [show (fun e : Mark => if e = m then [] else [e]) = rmF m from rfl, ← hd₀,
        mapEnds_insertAt (fun e he h => hinj e (hmem he) (h.trans hμ)), hμ,
        Closing.finish_insertAt (hready _ hg₀) hst hdis, hren, hd₀, bind]
  case cp =>
    intro d k a hd hk ha
    rw [LinearMap.mem_ker]
    simp only [Φ₀, Finsupp.linearCombination_single, one_smul, φ]
    refine if_neg fun h => ?_
    have : d.caps = 0 := by rw [← hc]; exact h.2.2.2.1
    omega

end ArrowSpace

end WFoamB
