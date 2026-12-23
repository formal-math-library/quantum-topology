/-
Blown up graph maps that permute the circles around the punctures edge by edge.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpVertices
import Canon.Lemmas.Surface.FatGraph.Efficient.ImageItems
import Canon.Lemmas.Surface.FatGraph.Efficient.Track

/-!
# Graph maps that permute the circles around the punctures

The marked vertices of a fat graph can be blown up to circles, and an efficient fat map gives a map
of the blown up graph.  This file shows that the map permutes the edges of the circles when the
images of the half-edges at the marked vertices start with different half-edges, and that its powers
do not turn back on the other edges when no other vertex goes to a marked one.

## Main results

* `Links5.EfficientGraphMap.blowUpWord_inr`: the edges of the circles are permuted.
* `Links5.EfficientGraphMap.isReduced_iterate`: the powers of the map do not turn back.
-/

noncomputable section

open Set Surface Surface.FatGraph Surface.FatGraph.FatMap

namespace Links5.EfficientGraphMap

variable {G : FatGraph} {g : FatMap G G}

section Circles

variable (hg : InjOn g.base G.marked)

include hg

/-- A fat map whose darts at the punctures have different first darts keeps their rotation. -/
theorem base_σ_eq {d : G.Dart} (hd : d ∈ G.marked) : g.base (G.σ d) = G.σ (g.base d) := by
  have hσ := (G.σ_mem_marked d).2 hd
  have hbij := ((toFinite G.marked).injOn_iff_bijOn_of_mapsTo
    fun d hd => g.base_mem_marked d hd).1 hg
  obtain ⟨c, hc, hcd⟩ := hbij.surjOn ((G.σ_mem_marked _).2 (g.base_mem_marked d hd))
  have hv : G.SameVertex d c := (g.marked_injective c hc d hd
    (hcd ▸ (sameVertex_σ (g.base d)).symm)).symm
  rw [← hcd]
  by_contra hne
  have hne' : G.σ d ≠ c := fun h => hne (congrArg g.base h)
  have hdσ : d ≠ G.σ d := fun h => hne' <| by
    obtain ⟨n, rfl⟩ := hv.exists_nat_pow_eq
    rw [← h]
    exact (Function.IsFixedPt.perm_pow (e := G.σ) h.symm n).symm
  have hdc : d ≠ c := by
    rintro rfl
    obtain ⟨n, hn⟩ := (g.base_σ d).exists_nat_pow_eq
    refine hne ?_
    rw [← hn]
    exact Function.IsFixedPt.perm_pow (e := G.σ) hcd.symm n
  have hbtw : G.Btw d (G.σ d) c := by
    refine ⟨sameVertex_σ d, hv, hdσ, hdc, ?_⟩
    rw [steps_σ_self]
    refine lt_of_le_of_ne (steps_pos hv) fun h => hne' ?_
    have := pow_steps hv
    rwa [← h, pow_one] at this
  have h₁ := g.ordered (g.first d) (g.first (G.σ d)) (g.first c) rfl rfl rfl hbtw
  have n₁ : (g.first d).over ≠ (g.first (G.σ d)).over := by
    simp only [g.over_first]
    exact fun h => hdσ (hg hd hσ h)
  have n₂ : (g.first (G.σ d)).over ≠ (g.first c).over := by
    simp only [g.over_first]
    exact fun h => hne' (hg hσ hc h)
  have n₃ : (g.first c).over ≠ (g.first d).over := by
    simp only [g.over_first]
    exact fun h => hdc (hg hc hd h).symm
  rcases h₁ with h | h | h | h | h
  · have h' := h.2.2.2.2
    rw [g.over_first d, g.over_first c, hcd, steps_σ_self] at h'
    exact absurd (steps_pos h.1) (by rw [g.over_first d]; omega)
  · exact n₁ h.1
  · exact n₂ h.1
  · exact n₃ h.1
  · exact n₁ h.1

/-- The edges of the circles are permuted. -/
theorem blowUpWord_inr (d : {d // d ∈ G.marked}) (b : Bool) : g.blowUpWord (.inr (d, b)) =
    [.inr (⟨g.base d, g.base_mem_marked d d.2⟩, b)] := by
  have h : g.forwardArc (g.first d.1) (g.first (G.σ d.1)) =
      [.inr (⟨g.base d, g.base_mem_marked d d.2⟩, true)] := by
    have hl : g.arcLen (g.first d.1) (g.first (G.σ d.1)) = 1 := by
      rw [g.arcLen_of_not_lt, g.over_first, g.over_first, base_σ_eq hg d.2, steps_σ_self]
      intro h
      have h' := g.lt_over _ _ h
      rw [g.over_first, g.over_first] at h'
      rw [← hg d.2 ((G.σ_mem_marked _).2 d.2) h'] at h
      exact g.lt_irrefl _ h
    rw [g.forwardArc_eq, hl, g.over_first, circleArc, dif_pos (g.base_mem_marked d d.2), circleArc]
  cases b with
  | true => exact h
  | false => exact (congrArg G.blowUp.revWalk h).trans rfl

end Circles

section Tracks

variable (hg : ∀ d ∉ G.marked, g.base d ∉ G.marked)

include hg

/-- When no vertex goes to a puncture, the image of an edge starts with an edge. -/
theorem junction_rep_eq_nil (d : G.Dart) : g.junction (g.first (rep G d)) (g.first d) = [] := by
  by_cases h : d ∈ G.marked
  · rw [rep_of_mem h, g.junction_self]
  · refine g.junction_of_notMem (g.sameVertex_first_rep d) ?_
    rw [g.over_first]
    exact hg _ fun h' => h (rep_mem_marked.1 h')

/-- The image of an edge. -/
theorem blowUpWord_inl_eq (d : G.Dart) :
    g.blowUpWord (.inl d) = g.innerWord d (g.word d).length := by
  refine (g.edgeWord_eq d).trans ?_
  rw [junction_rep_eq_nil hg, ← g.revWalk_junction_rep, junction_rep_eq_nil hg]
  exact List.append_nil _

omit hg in
/-- The letters of the arc of a chord run in one direction. -/
theorem exists_forall_mem_chordArc (e : G.Dart × ℕ) :
    ∃ b, ∀ x ∈ G.chordArc e, ∃ a, x = .inr (a, b) := by
  unfold chordArc
  split_ifs
  · exact ⟨true, fun x hx => mem_circleArc hx⟩
  · refine ⟨false, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, rfl⟩ := mem_circleArc (List.mem_reverse.1 hy)
    exact ⟨a, rfl⟩

omit hg in
/-- The letters of the images of circles run in the same direction. -/
theorem exists_of_mem_blowUpWord {d : {d // d ∈ G.marked}} {b : Bool} {x : G.blowUp.Dart}
    (hx : x ∈ g.blowUpWord (.inr (d, b))) : ∃ a, x = .inr (a, b) := by
  cases b with
  | true =>
    rw [show g.blowUpWord (.inr (d, true)) =
      g.forwardArc (g.first d.1) (g.first (G.σ d.1)) from rfl, g.forwardArc_eq] at hx
    exact mem_circleArc hx
  | false =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_reverse, g.forwardArc_eq] at hy
    obtain ⟨a, rfl⟩ := mem_circleArc hy
    exact ⟨a, rfl⟩

/-- The image of the arc of a chord is the arc of the image of the chord. -/
theorem flatMap_chordArc (D : g.GluingData) {e : G.Dart × ℕ} (he : 0 < D.x e.1 e.2) :
    (G.chordArc e).flatMap g.blowUpWord = G.chordArc (g.endImage e) := by
  obtain ⟨gb, hw, -⟩ := g.exists_blowUpMap
  have h := g.pathEquiv_wordImage_chordArc hw (D.isChordEnd_of_pos he) (D.imageKey_ne_zero he)
  rw [← g.revWalk_junction_rep, junction_rep_eq_nil hg, junction_rep_eq_nil hg,
    show G.blowUp.revWalk [] = [] from rfl, List.nil_append, List.append_nil] at h
  refine Eq.trans (congrArg (fun w => (G.chordArc e).flatMap w) hw.symm) (h.eq_of_isReduced ?_ ?_)
  · obtain ⟨b, hb⟩ := exists_forall_mem_chordArc e
    refine isReduced_of_forall_inr (b := b) fun x hx => ?_
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨a, rfl⟩ := hb y hy
    rw [hw] at hx
    exact exists_of_mem_blowUpWord hx
  · obtain ⟨b, hb⟩ := exists_forall_mem_chordArc (g.endImage e)
    exact isReduced_of_forall_inr hb

/-- The image of a track is the track of the images. -/
theorem flatMap_trackWord (D : g.GluingData) {T : List (G.Dart × ℕ)}
    (hT : ∀ e ∈ T, 0 < D.x e.1 e.2) :
    (G.trackWord T).flatMap g.blowUpWord = G.trackWord (g.imageTrack T) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [trackWord_cons, List.flatMap_append, ih fun e he => hT e (List.mem_cons_of_mem _ he)]
    refine Eq.trans ?_ (trackWord_append (g.imageBlock e) (g.imageTrack T)).symm
    rw [D.trackWord_imageBlock, ← blowUpWord_inl_eq hg,
      ← flatMap_chordArc hg D (hT e List.mem_cons_self)]
    rfl

/-- The images of an edge under the powers of the map do not turn back. -/
theorem isReduced_iterate (D : g.GluingData) (d : G.Dart) (k : ℕ) :
    G.blowUp.IsReduced ((List.flatMap g.blowUpWord)^[k] [.inl d]) := by
  obtain ⟨r, hr⟩ := D.exists_pos (G.τ d)
  have hT := GluingData.isTrack_singleton (e := (G.τ d, r)) hr
  have hk : ∀ k, (List.flatMap g.blowUpWord)^[k] (G.trackWord [(G.τ d, r)]) =
      G.trackWord (g.imageTrack^[k] [(G.τ d, r)]) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        flatMap_trackWord hg D (hT.iterate k).1]
  have happ : ∀ (k : ℕ) (l l' : List G.blowUp.Dart), (List.flatMap g.blowUpWord)^[k] (l ++ l') =
      (List.flatMap g.blowUpWord)^[k] l ++ (List.flatMap g.blowUpWord)^[k] l' := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro l l'
      rw [Function.iterate_succ_apply, List.flatMap_append, ih]
      rfl
  have h := (hT.iterate k).isReduced
  rw [← hk, show G.trackWord [(G.τ d, r)] = [.inl d] ++ G.chordArc (G.τ d, r) by
    simp [trackWord, G.τ_τ]; rfl, happ] at h
  exact (List.isChain_append.1 h).1

end Tracks

end Links5.EfficientGraphMap
