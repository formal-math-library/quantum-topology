import Canon.Lemmas.WFoam.RelSpan.DiscGlue
import Canon.Lemmas.WFoam.RelSpan.Fuse
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscEdit

/-!
# The unzip of a capped edge and the relation TV

The unzip of the capped edge that starts at the stem of a vertex
(`WFoamB.ArrowOp.discTerms`), on formal combinations of arrow diagrams, sends the relation TV
into the linear span of the relations of arrow diagrams on foam skeleta with wens
(`WFoamB.ArrowSpace.opLin_discTerms_dropAt_legs_mem_span`).

The unzip commutes with the removal of a wen next to an end that is neither the cap of the edge
nor a leg of its vertex (`WFoamB.ArrowFlow.discUnzipWith_dropAt`). So for a relation TV at
another vertex every unzipped diagram has the three wens around that vertex, renumbered, and
the images differ by the same relation. For the relation TV at the vertex of the edge, the wen
next to the stem goes to both copies of the edge, where it meets the wen next to the inner leg
and the wen next to the outer leg: the images differ by the cancellation of two pairs of
neighbouring wens, and the vertex, whose type has changed, is removed.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-! ### Removing a wen next to an end -/

/-- Removing a wen next to an end of an edge of a valid diagram gives a valid diagram. -/
theorem Valid.dropAt_wen {d : Diagram σ} (hd : d.Valid) {ε : End}
    (h : NextTo Mark.wen ε d) : (dropAt ε d).Valid := by
  obtain ⟨s₀, hs₀, h₀⟩ := h
  have hsep := ArrowFlow.sep2_of_valid hd
  have key : ∀ s ∈ d.strands, ((dropStrand ε s).2.1.filter fun x => x ≠ Mark.wen) =
      s.2.1.filter fun x => x ≠ Mark.wen := by
    intro s hs
    unfold dropStrand
    by_cases e1 : s.1 = ε
    · rw [if_pos e1]
      rcases h₀ with ⟨e, hw⟩ | ⟨e, -⟩
      · have hss := hsep.eq_of_start hs hs₀ (e1.trans e.symm)
        subst hss
        cases hl : s.2.1 with
        | nil => rw [hl] at hw; cases hw
        | cons a t =>
          rw [hl] at hw
          cases hw
          simp
      · exact absurd (e1.trans e.symm) (ArrowFlow.start_ne_stop_of_valid hd hs hs₀)
    · rw [if_neg e1]
      by_cases e2 : s.2.2 = ε
      · rw [if_pos e2]
        rcases h₀ with ⟨e, -⟩ | ⟨e, hw⟩
        · exact absurd (e.trans e2.symm) (ArrowFlow.start_ne_stop_of_valid hd hs₀ hs)
        · have hss := hsep.eq_of_stop hs hs₀ (e2.trans e.symm)
          subst hss
          obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.1 hw
          simp [ht]
      · rw [if_neg e2]
  refine ⟨?_, ?_⟩
  · rw [strandEnds_dropAt]
    exact hd.1
  · have hm : ((dropAt ε d).marks.filter fun x => x ≠ Mark.wen) =
        d.marks.filter fun x => x ≠ Mark.wen := by
      rw [dropAt_eq_edit]
      unfold marks words
      rw [strands_edit, List.flatten_append, List.flatten_append, List.filter_append,
        List.filter_append, List.map_map]
      congr 1
      · rw [List.filter_flatten, List.filter_flatten, List.map_map, List.map_map]
        exact congrArg List.flatten (List.map_congr_left fun s hs => key s hs)
      · change ((d.loops.map id).flatten.filter fun x => x ≠ Mark.wen) = _
        rw [List.map_id]
    rw [hm]
    exact hd.2

/-- A capped edge can be unzipped after the removal of the mark next to an end exactly when it
can be unzipped before. -/
theorem discUnzippable_dropAt (ε : End) (v c : ℕ) (d : Diagram σ) :
    DiscUnzippable v c (dropAt ε d) ↔ DiscUnzippable v c d := by
  rw [dropAt_eq_edit]
  unfold DiscUnzippable
  rw [isOut_edit id (dropStrand_ends ε), isOut_edit id (dropStrand_ends ε),
    strandFrom_edit id (dropStrand_ends ε)]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨s, hs, hsw⟩ := Option.map_eq_some_iff.1 hw
    have h1 : s.1 = End.leg v 0 := ((dropStrand_ends ε s).1).symm.trans (congrArg Prod.fst hsw)
    have h2 : s.2.2 = End.cap c :=
      ((dropStrand_ends ε s).2).symm.trans (congrArg (fun x : Strand => x.2.2) hsw)
    exact ⟨s.2.1, by rw [hs, ← h1, ← h2]⟩
  · rintro ⟨w, hw⟩
    rw [hw]
    exact ⟨(dropStrand ε (End.leg v 0, w, End.cap c)).2.1,
      congrArg some (Prod.ext (dropStrand_ends ε _).1 (Prod.ext rfl (dropStrand_ends ε _).2))⟩

/-- The unzip of a capped edge does not look at the types of the vertices, except for the
removal of the vertex. -/
theorem discUnzipWith_setVertices {d : Diagram σ} {v : ℕ}
    (h : (d.strandFrom (End.leg v 0)).isSome) (c : ℕ) (wi wo : List Mark) (vs : List Bool) :
    discUnzipWith v c wi wo (d.setVertices vs) =
      (discUnzipWith v c wi wo d).setVertices (vs.eraseIdx v) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  have hs' : (d.setVertices vs).strandFrom (End.leg v 0) = some s := hs
  rw [discUnzipWith_of hs, discUnzipWith_of hs']
  simp only [List.foldr_cons, List.foldr_nil]
  have e : mk (d.setVertices vs).ends (d.setVertices vs).vertices ((d.setVertices vs).caps + 1)
      ((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap (d.setVertices vs).caps) ::
        (d.setVertices vs).strands.erase s) (d.setVertices vs).loops (d.setVertices vs).chords =
      (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase s) d.loops d.chords).setVertices
          vs := rfl
  rw [e, fuse_setVertices, fuse_setVertices]
  rfl

/-- Removing the member of a list that has been changed removes the change. -/
theorem eraseIdx_modify_self {α : Type} (f : α → α) (l : List α) (v : ℕ) :
    (l.modify v f).eraseIdx v = l.eraseIdx v := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_eraseIdx, List.getElem?_eraseIdx, List.getElem?_modify, List.getElem?_modify]
  by_cases hj : j < v
  · have h1 : v ≠ j := by omega
    simp [hj, h1]
  · have h1 : v ≠ j + 1 := by omega
    simp [hj, h1]

/-- Removing a member of a list in which another member has been changed: the change is made
at the new number of that member. -/
theorem eraseIdx_modify_of_ne {α : Type} (f : α → α) (l : List α) {u v : ℕ} (h : u ≠ v) :
    (l.modify u f).eraseIdx v = (l.eraseIdx v).modify (shiftDown [v] u) f := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_eraseIdx, List.getElem?_modify, List.getElem?_modify, List.getElem?_modify,
    List.getElem?_eraseIdx, shiftDown_single]
  by_cases hj : j < v
  · by_cases hvu : v < u
    · have h1 : u ≠ j := by omega
      have h2 : u - 1 ≠ j := by omega
      simp [hj, hvu, h1, h2]
    · simp [hj, hvu]
  · by_cases hvu : v < u
    · have h1 : u - 1 = j ↔ u = j + 1 := by omega
      simp [hj, hvu, h1]
    · have h1 : u ≠ j := by omega
      have h2 : u ≠ j + 1 := by omega
      simp [hj, hvu, h1, h2]

end Diagram

namespace ArrowFlow

/-- The renumbering of the vertices after the removal of `v` sends different ends that are no
legs of `v` to different ends. -/
theorem dRho_inj {v : ℕ} {e e' : End} (he : ∀ l : Leg, e ≠ End.leg v l)
    (he' : ∀ l : Leg, e' ≠ End.leg v l) (h : dRho v e = dRho v e') : e = e' := by
  rcases e with i | ⟨u, l⟩ | k <;> rcases e' with i' | ⟨u', l'⟩ | k'
  · exact h
  · cases h
  · cases h
  · cases h
  · have hu : u ≠ v := fun e => he l (by rw [e]; rfl)
    have hu' : u' ≠ v := fun e => he' l' (by rw [e]; rfl)
    have h' : End.leg (shiftDown [v] u) l = End.leg (shiftDown [v] u') l' := h
    obtain ⟨h1, h2⟩ := leg_inj.1 h'
    rw [shiftDown_one_inj h1 hu hu', h2]
  · cases h
  · cases h
  · cases h
  · exact h

variable {d : Diagram Unit} {v c : ℕ} {w u₁ u₂ : List Mark} {a₁ a₂ : End}

/-- The unzip of a capped edge of a valid diagram commutes with the removal of a wen next to an
end that is neither the cap of the edge nor a leg of its vertex; the wen is then next to the
same end, renumbered, of the unzipped diagram. -/
theorem discUnzipWith_dropAt (hd : d.Valid) (hS : (End.leg v 0, w, End.cap c) ∈ d.strands)
    (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands) (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands)
    {ε : End} (hc : ε ≠ End.cap c) (hv : ∀ l : Leg, ε ≠ End.leg v l)
    (h : NextTo Mark.wen ε d) (wi wo : List Mark) :
    discUnzipWith v c wi wo (dropAt ε d) = dropAt (dRho v ε) (discUnzipWith v c wi wo d) ∧
      NextTo Mark.wen (dRho v ε) (discUnzipWith v c wi wo d) := by
  have hsep := sep2_of_valid hd
  have hd' : (d.edit (dropStrand ε) id).Valid := by
    rw [← dropAt_eq_edit]
    exact hd.dropAt_wen h
  obtain ⟨s₀, hs₀, h₀⟩ := h
  have hne : ∀ {x y : Strand}, x ∈ d.strands → y ∈ d.strands → x.1 ≠ y.2.2 :=
    fun hx hy => start_ne_stop_of_valid hd hx hy
  have hcap : ε ≠ End.cap d.caps := by
    rcases h₀ with ⟨e, -⟩ | ⟨e, -⟩
    · rw [← e]
      exact (hd.ne_cap le_rfl hs₀).1
    · rw [← e]
      exact (hd.ne_cap le_rfl hs₀).2
  have hstart : ∀ s ∈ d.strands, s.1 ≠ End.leg v 0 → ∀ l : Leg, s.1 ≠ End.leg v l := by
    intro s hs h0 l
    fin_cases l
    · exact h0
    · exact hne hs h1
    · exact hne hs h2
  have hstop : ∀ s ∈ d.strands, s.2.2 ≠ End.leg v 1 → s.2.2 ≠ End.leg v 2 →
      ∀ l : Leg, s.2.2 ≠ End.leg v l := by
    intro s hs e1 e2 l
    fin_cases l
    · exact fun e => hne hS hs e.symm
    · exact e1
    · exact e2
  have hdε : ∀ {e : End}, (∀ l : Leg, e ≠ End.leg v l) → (dRho v e = dRho v ε ↔ e = ε) :=
    fun he => ⟨fun h => dRho_inj he hv h, fun h => by rw [h]⟩
  have ha1 : ∀ l : Leg, a₁ ≠ End.leg v l := hstart _ h1 fun e =>
    leg_ne_cap v 1 c (congrArg (fun s : Strand => s.2.2) (hsep.eq_of_start h1 hS e))
  have ha2 : ∀ l : Leg, a₂ ≠ End.leg v l := hstart _ h2 fun e =>
    leg_ne_cap v 2 c (congrArg (fun s : Strand => s.2.2) (hsep.eq_of_start h2 hS e))
  have hu : ∀ {a : End} {u : List Mark} {b : End}, (a, u, b) ∈ d.strands → a = ε → u ≠ [] := by
    intro a u b hm e hnil
    rcases h₀ with ⟨e', hw⟩ | ⟨e', -⟩
    · have hss := hsep.eq_of_start hs₀ hm (e'.trans e.symm)
      rw [hss, hnil] at hw
      cases hw
    · exact hne hm hs₀ (e.trans e'.symm)
  have hcapc : End.cap c ≠ dRho v ε := fun h =>
    hc ((hdε (e := End.cap c) fun l => (leg_ne_cap v l c).symm).1 h).symm
  have hcapd : End.cap d.caps ≠ dRho v ε := fun h =>
    hcap ((hdε (e := End.cap d.caps) fun l => (leg_ne_cap v l d.caps).symm).1 h).symm
  have key := discUnzipWith_edit (E' := dropStrand (dRho v ε)) hd (dropStrand_ends ε) hd' hS h1 h2
    (wi := wi) (wo := wo) (wi' := wi) (wo' := wo)
    (by
      intro s hs h0 e1 e2
      simp only [smap, dropStrand, hdε (hstart s hs h0), hdε (hstop s hs e1 e2)]
      split_ifs <;> rfl)
    (by
      simp only [dropStrand, hdε ha1, if_neg hcapc, if_neg (hv 1).symm]
      by_cases e : a₁ = ε
      · rw [if_pos e, if_pos e, List.tail_append_of_ne_nil (hu h1 e)]
      · rw [if_neg e, if_neg e])
    (by
      simp only [dropStrand, hdε ha2, if_neg hcapd, if_neg (hv 2).symm]
      by_cases e : a₂ = ε
      · rw [if_pos e, if_pos e, List.tail_append_of_ne_nil (hu h2 e)]
      · rw [if_neg e, if_neg e])
  refine ⟨by rw [dropAt_eq_edit, dropAt_eq_edit]; exact key, ?_⟩
  rw [discUnzipWith_eq hd hS h1 h2 wi wo]
  by_cases e1 : s₀ = (a₁, u₁, End.leg v 1)
  · subst e1
    rcases h₀ with ⟨e, hw⟩ | ⟨e, -⟩
    · refine ⟨smap (dRho v) (a₁, u₁ ++ wi, End.cap c), List.mem_map_of_mem
        (List.mem_cons_of_mem _ List.mem_cons_self), Or.inl ⟨congrArg (dRho v) e, ?_⟩⟩
      change (u₁ ++ wi).head? = some Mark.wen
      rw [List.head?_append_of_ne_nil _ (hu h1 e)]
      exact hw
    · exact absurd e.symm (hv 1)
  · by_cases e2 : s₀ = (a₂, u₂, End.leg v 2)
    · subst e2
      rcases h₀ with ⟨e, hw⟩ | ⟨e, -⟩
      · refine ⟨smap (dRho v) (a₂, u₂ ++ wo, End.cap d.caps), List.mem_map_of_mem
          List.mem_cons_self, Or.inl ⟨congrArg (dRho v) e, ?_⟩⟩
        change (u₂ ++ wo).head? = some Mark.wen
        rw [List.head?_append_of_ne_nil _ (hu h2 e)]
        exact hw
      · exact absurd e.symm (hv 2)
    · have e0 : s₀ ≠ (End.leg v 0, w, End.cap c) := by
        rintro rfl
        rcases h₀ with ⟨e, -⟩ | ⟨e, -⟩
        · exact hv 0 e.symm
        · exact hc e.symm
      refine ⟨smap (dRho v) s₀, List.mem_map_of_mem (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ ((List.mem_erase_of_ne e2).2 ((List.mem_erase_of_ne e1).2
          ((List.mem_erase_of_ne e0).2 hs₀))))), ?_⟩
      rcases h₀ with ⟨e, hw⟩ | ⟨e, hw⟩
      · exact Or.inl ⟨congrArg (dRho v) e, hw⟩
      · exact Or.inr ⟨congrArg (dRho v) e, hw⟩

/-- The removal of a wen next to an end that is neither the cap of a capped edge nor a leg of
its vertex, in a valid diagram in which the edge can be unzipped: the diagram stays valid, the
edge can still be unzipped and has the same word, and the unzip commutes with the removal. -/
theorem discUnzipWith_dropAt_of_unzippable (hd : d.Valid) (hD : DiscUnzippable v c d)
    {ε : End} (hc : ε ≠ End.cap c) (hv : ∀ l : Leg, ε ≠ End.leg v l)
    (h : NextTo Mark.wen ε d) :
    (dropAt ε d).Valid ∧ DiscUnzippable v c (dropAt ε d) ∧
      (dropAt ε d).strandFrom (End.leg v 0) = d.strandFrom (End.leg v 0) ∧
      ∀ wi wo, discUnzipWith v c wi wo (dropAt ε d) =
          dropAt (dRho v ε) (discUnzipWith v c wi wo d) ∧
        NextTo Mark.wen (dRho v ε) (discUnzipWith v c wi wo d) := by
  obtain ⟨w, -, -, hs, -, -⟩ := exists_of_discUnzippable hD
  obtain ⟨a₁, a₂, u₁, u₂, h1, h2⟩ := exists_strands_of_discUnzippable hD
  refine ⟨hd.dropAt_wen h, (discUnzippable_dropAt ε v c d).2 hD, ?_,
    fun wi wo => discUnzipWith_dropAt hd (List.mem_of_find?_eq_some hs) h1 h2 hc hv h wi wo⟩
  rw [dropAt_eq_edit, strandFrom_edit id (dropStrand_ends ε), hs, Option.map_some]
  unfold dropStrand
  rw [if_neg (hv 0).symm, if_neg hc.symm]

end ArrowFlow

namespace ArrowSpace

open ArrowFlow

variable (K : Type*) [Field K]

/-- The unzip of a capped edge sends the relation TV at a vertex other than the vertex of the
edge into the span of the relations, when the edge can be unzipped. -/
theorem opLin_discTerms_dropAt_legs_of_ne {v c : ℕ} {d : Diagram Unit} {u : ℕ} (hd : d.Valid)
    (hu : u < d.vertices.length) (h0 : NextTo Mark.wen (End.leg u 0) d)
    (h1 : NextTo Mark.wen (End.leg u 1) (dropAt (End.leg u 0) d))
    (h2 : NextTo Mark.wen (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d)))
    (hd' : ((dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))).setVertices
      (d.vertices.modify u not)).Valid) (hD : DiscUnzippable v c d) (huv : u ≠ v) :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single d 1 - Finsupp.single
      ((dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))).setVertices
        (d.vertices.modify u not)) 1) ∈ Submodule.span K (ArrowRel K false) := by
  obtain ⟨w, -, -, hs, -, -⟩ := exists_of_discUnzippable hD
  have hvV : v < d.vertices.length :=
    lt_of_leg_mem_skeletonEnds (hd.ends_mem (List.mem_of_find?_eq_some hs)).1
  have hl : ∀ (l' : Leg) (l : Leg), End.leg u l' ≠ End.leg v l := fun l' l e =>
    huv (leg_inj.1 e).1
  obtain ⟨hv1, hD1, hs1, k1⟩ := discUnzipWith_dropAt_of_unzippable hd hD
    (leg_ne_cap u 0 c) (hl 0) h0
  obtain ⟨hv2, hD2, hs2, k2⟩ := discUnzipWith_dropAt_of_unzippable hv1 hD1
    (leg_ne_cap u 1 c) (hl 1) h1
  obtain ⟨-, hD3, hs3, k3⟩ := discUnzipWith_dropAt_of_unzippable hv2 hD2
    (leg_ne_cap u 2 c) (hl 2) h2
  have hs' : ((dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))).setVertices
      (d.vertices.modify u not)).strandFrom (End.leg v 0) =
      some (End.leg v 0, w, End.cap c) := (hs3.trans (hs2.trans hs1)).trans hs
  have hD' : DiscUnzippable v c
      ((dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))).setVertices
        (d.vertices.modify u not)) := hD3
  rw [map_sub, opLin_discTerms_single K hd hD hs, opLin_discTerms_single K hd' hD' hs',
    ← ArrowOp.splitSum_sub]
  refine ArrowOp.splitSum_mem fun p hp => ?_
  have hU := valid_discUnzipWith hd hD hs hp
  have hU' := valid_discUnzipWith hd' hD' hs' hp
  have hUv : (discUnzipWith v c p.1 p.2 d).vertices = d.vertices.eraseIdx v := by
    rw [discUnzipWith_of hs]
    rfl
  have e : discUnzipWith v c p.1 p.2
      ((dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))).setVertices
        (d.vertices.modify u not)) =
      (dropAt (End.leg (shiftDown [v] u) 2) (dropAt (End.leg (shiftDown [v] u) 1)
        (dropAt (End.leg (shiftDown [v] u) 0) (discUnzipWith v c p.1 p.2 d)))).setVertices
          ((discUnzipWith v c p.1 p.2 d).vertices.modify (shiftDown [v] u) not) := by
    rw [discUnzipWith_setVertices (by rw [(hs3.trans (hs2.trans hs1)).trans hs]; rfl),
      (k3 p.1 p.2).1, (k2 p.1 p.2).1, (k1 p.1 p.2).1, hUv, eraseIdx_modify_of_ne not _ huv]
    rfl
  rw [e] at hU' ⊢
  refine single_sub_single_dropAt_legs_mem_span K hU ?_ (k1 p.1 p.2).2 ?_ ?_ hU'
  · rw [hUv, List.length_eraseIdx_of_lt hvV]
    exact shiftDown_one_lt hvV hu huv
  · have h := (k2 p.1 p.2).2
    rw [(k1 p.1 p.2).1] at h
    exact h
  · have h := (k3 p.1 p.2).2
    rw [(k2 p.1 p.2).1, (k1 p.1 p.2).1] at h
    exact h

/-- The unzip of a capped edge sends the relation TV at the vertex of the edge into the span of
the relations, when the edge can be unzipped: the wens next to the inner and the outer leg meet
the two copies of the wen next to the stem, and the two pairs of wens cancel. -/
theorem opLin_discTerms_dropAt_legs_self {v c : ℕ} {d : Diagram Unit} (hd : d.Valid)
    (h0 : NextTo Mark.wen (End.leg v 0) d)
    (h1 : NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d))
    (h2 : NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)))
    (hd' : ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
      (d.vertices.modify v not)).Valid) (hD : DiscUnzippable v c d) :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single d 1 - Finsupp.single
      ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
        (d.vertices.modify v not)) 1) ∈ Submodule.span K (ArrowRel K false) := by
  obtain ⟨w, -, -, hs, -, -⟩ := exists_of_discUnzippable hD
  obtain ⟨a₁, a₂, u₁, u₂, hx1, hx2⟩ := exists_strands_of_discUnzippable hD
  have hS := List.mem_of_find?_eq_some hs
  have hsep := sep2_of_valid hd
  have hnd := nodup_strands_of_valid hd
  have hne : ∀ {x y : Strand}, x ∈ d.strands → y ∈ d.strands → x.1 ≠ y.2.2 :=
    fun hx hy => start_ne_stop_of_valid hd hx hy
  have ha : ∀ {a : End} {t : List Mark} {b : End}, (a, t, b) ∈ d.strands → b ≠ End.cap c →
      ∀ l : Leg, a ≠ End.leg v l := by
    intro a t b hm hb l
    fin_cases l
    · exact fun e => hb (congrArg (fun s : Strand => s.2.2) (hsep.eq_of_start hm hS e))
    · exact hne hm hx1
    · exact hne hm hx2
  have ha1 := ha hx1 (leg_ne_cap v 1 c)
  have ha2 := ha hx2 (leg_ne_cap v 2 c)
  have hfix : ∀ (ε : End) (s : Strand), s.1 ≠ ε → s.2.2 ≠ ε → dropStrand ε s = s := by
    intro ε s e1 e2
    unfold dropStrand
    rw [if_neg e1, if_neg e2]
  have hll : ∀ l l' : Leg, l ≠ l' → End.leg v l ≠ End.leg v l' := fun _ _ h e =>
    h (leg_inj.1 e).2
  -- the word of the edge starts with a wen
  obtain ⟨w₀, rfl⟩ : ∃ w₀, w = Mark.wen :: w₀ := by
    obtain ⟨s, hsm, hh⟩ := h0
    rcases hh with ⟨e, hw⟩ | ⟨e, -⟩
    · have hss := hsep.eq_of_start hsm hS e
      subst hss
      cases w with
      | nil => cases hw
      | cons x t =>
        cases hw
        exact ⟨t, rfl⟩
    · exact absurd e.symm (hne hS hsm)
  -- the word of the edge into the inner leg ends with a wen
  obtain ⟨t₁, rfl⟩ : ∃ t₁, u₁ = t₁ ++ [Mark.wen] := by
    rw [dropAt_eq_edit] at h1
    obtain ⟨s', hs', hh⟩ := h1
    rw [strands_edit] at hs'
    obtain ⟨s, hsm, rfl⟩ := List.mem_map.1 hs'
    rcases hh with ⟨e, -⟩ | ⟨e, hw⟩
    · exact absurd ((dropStrand_ends _ s).1.symm.trans e) (hne hsm hx1)
    · have hss := hsep.eq_of_stop hsm hx1 ((dropStrand_ends _ s).2.symm.trans e)
      subst hss
      rw [hfix (End.leg v 0) (a₁, u₁, End.leg v 1) (ha1 0) (hll 1 0 (by decide))] at hw
      exact List.getLast?_eq_some_iff.1 hw
  -- the word of the edge into the outer leg ends with a wen
  obtain ⟨t₂, rfl⟩ : ∃ t₂, u₂ = t₂ ++ [Mark.wen] := by
    rw [dropAt_eq_edit (End.leg v 1), dropAt_eq_edit (End.leg v 0)] at h2
    obtain ⟨s', hs', hh⟩ := h2
    rw [strands_edit, strands_edit] at hs'
    obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.1 hs'
    obtain ⟨s, hsm, rfl⟩ := List.mem_map.1 hs₁
    rcases hh with ⟨e, -⟩ | ⟨e, hw⟩
    · exact absurd (((dropStrand_ends _ _).1.trans (dropStrand_ends _ s).1).symm.trans e)
        (hne hsm hx2)
    · have hss := hsep.eq_of_stop hsm hx2
        (((dropStrand_ends _ _).2.trans (dropStrand_ends _ s).2).symm.trans e)
      subst hss
      rw [hfix (End.leg v 0) (a₂, u₂, End.leg v 2) (ha2 0) (hll 2 0 (by decide)),
        hfix (End.leg v 1) (a₂, u₂, End.leg v 2) (ha2 1) (hll 2 1 (by decide))] at hw
      exact List.getLast?_eq_some_iff.1 hw
  -- the three removals as one change of the strands
  obtain ⟨E, hEdef⟩ : ∃ E : Strand → Strand, E = fun s =>
      dropStrand (End.leg v 2) (dropStrand (End.leg v 1) (dropStrand (End.leg v 0) s)) :=
    ⟨_, rfl⟩
  have hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2 := fun s => by
    rw [hEdef]
    exact ⟨((dropStrand_ends _ _).1.trans (dropStrand_ends _ _).1).trans (dropStrand_ends _ s).1,
      ((dropStrand_ends _ _).2.trans (dropStrand_ends _ _).2).trans (dropStrand_ends _ s).2⟩
  have hD3 : dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)) =
      d.edit E id := by
    rw [dropAt_eq_edit (End.leg v 0), dropAt_eq_edit (End.leg v 1), dropAt_eq_edit (End.leg v 2),
      edit_edit_of (g := dropStrand (End.leg v 0)) (g' := dropStrand (End.leg v 1))
        (g'' := fun s => dropStrand (End.leg v 1) (dropStrand (End.leg v 0) s))
        (G := id) (G' := id) (G'' := id) (fun _ _ => rfl) (fun _ _ => rfl),
      edit_edit_of (g := fun s => dropStrand (End.leg v 1) (dropStrand (End.leg v 0) s))
        (g' := dropStrand (End.leg v 2)) (g'' := E) (G := id) (G' := id) (G'' := id)
        (fun _ _ => by rw [hEdef]) (fun _ _ => rfl)]
  rw [hD3] at hd' ⊢
  have hdE : (d.edit E id).Valid :=
    (valid_setVertices _ _ (by rw [List.length_modify]; rfl)).1 hd'
  have hES : E (End.leg v 0, Mark.wen :: w₀, End.cap c) = (End.leg v 0, w₀, End.cap c) := by
    have e0 : dropStrand (End.leg v 0) (End.leg v 0, Mark.wen :: w₀, End.cap c) =
        (End.leg v 0, w₀, End.cap c) := by
      unfold dropStrand
      rw [if_pos rfl]
      rfl
    rw [hEdef]
    change dropStrand _ (dropStrand _ (dropStrand _ _)) = _
    rw [e0, hfix (End.leg v 1) (End.leg v 0, w₀, End.cap c) (hll 0 1 (by decide))
        (leg_ne_cap v 1 c).symm,
      hfix (End.leg v 2) (End.leg v 0, w₀, End.cap c) (hll 0 2 (by decide))
        (leg_ne_cap v 2 c).symm]
  have hE1 : E (a₁, t₁ ++ [Mark.wen], End.leg v 1) = (a₁, t₁, End.leg v 1) := by
    have e1 : dropStrand (End.leg v 1) (a₁, t₁ ++ [Mark.wen], End.leg v 1) =
        (a₁, t₁, End.leg v 1) := by
      unfold dropStrand
      rw [if_neg (ha1 1), if_pos rfl, List.dropLast_concat]
    rw [hEdef]
    change dropStrand _ (dropStrand _ (dropStrand _ _)) = _
    rw [hfix (End.leg v 0) (a₁, t₁ ++ [Mark.wen], End.leg v 1) (ha1 0) (hll 1 0 (by decide)),
      e1, hfix (End.leg v 2) (a₁, t₁, End.leg v 1) (ha1 2) (hll 1 2 (by decide))]
  have hE2 : E (a₂, t₂ ++ [Mark.wen], End.leg v 2) = (a₂, t₂, End.leg v 2) := by
    have e2 : dropStrand (End.leg v 2) (a₂, t₂ ++ [Mark.wen], End.leg v 2) =
        (a₂, t₂, End.leg v 2) := by
      unfold dropStrand
      rw [if_neg (ha2 2), if_pos rfl, List.dropLast_concat]
    rw [hEdef]
    change dropStrand _ (dropStrand _ (dropStrand _ _)) = _
    rw [hfix (End.leg v 0) (a₂, t₂ ++ [Mark.wen], End.leg v 2) (ha2 0) (hll 2 0 (by decide)),
      hfix (End.leg v 1) (a₂, t₂ ++ [Mark.wen], End.leg v 2) (ha2 1) (hll 2 1 (by decide)), e2]
  have hrest : ((((d.strands.erase (End.leg v 0, Mark.wen :: w₀, End.cap c)).erase
      (a₁, t₁ ++ [Mark.wen], End.leg v 1)).erase (a₂, t₂ ++ [Mark.wen], End.leg v 2)).map E) =
      ((d.strands.erase (End.leg v 0, Mark.wen :: w₀, End.cap c)).erase
        (a₁, t₁ ++ [Mark.wen], End.leg v 1)).erase (a₂, t₂ ++ [Mark.wen], End.leg v 2) := by
    conv_rhs => rw [← List.map_id (((d.strands.erase _).erase _).erase _)]
    refine List.map_congr_left fun s hsr => ?_
    have hs2 := (List.Nodup.mem_erase_iff ((hnd.erase _).erase _)).1 hsr
    have hs1 := (List.Nodup.mem_erase_iff (hnd.erase _)).1 hs2.2
    have hs0 := (List.Nodup.mem_erase_iff hnd).1 hs1.2
    have n0 : s.1 ≠ End.leg v 0 := fun e => hs0.1 (hsep.eq_of_start hs0.2 hS e)
    have n1 : s.2.2 ≠ End.leg v 1 := fun e => hs1.1 (hsep.eq_of_stop hs0.2 hx1 e)
    have n2 : s.2.2 ≠ End.leg v 2 := fun e => hs2.1 (hsep.eq_of_stop hs0.2 hx2 e)
    rw [hEdef]
    change dropStrand _ (dropStrand _ (dropStrand _ s)) = s
    rw [hfix (End.leg v 0) s n0 (fun e => hne hS hs0.2 e.symm),
      hfix (End.leg v 1) s (hne hs0.2 hx1) n1, hfix (End.leg v 2) s (hne hs0.2 hx2) n2]
  have hs' : ((d.edit E id).setVertices (d.vertices.modify v not)).strandFrom (End.leg v 0) =
      some (End.leg v 0, w₀, End.cap c) := by
    change (d.edit E id).strandFrom (End.leg v 0) = _
    rw [strandFrom_edit id hE, hs, Option.map_some, hES]
  have hD' : DiscUnzippable v c ((d.edit E id).setVertices (d.vertices.modify v not)) := by
    refine ⟨?_, ?_, w₀, hs'⟩
    · change (d.edit E id).isOut (End.leg v 1) = true
      rw [isOut_edit id hE]
      exact hD.1
    · change (d.edit E id).isOut (End.leg v 2) = true
      rw [isOut_edit id hE]
      exact hD.2.1
  rw [map_sub, opLin_discTerms_single K hd hD hs, opLin_discTerms_single K hd' hD' hs',
    ArrowOp.splitSum_cons_wen, ← ArrowOp.splitSum_sub]
  refine ArrowOp.splitSum_mem fun p hp => ?_
  have hU : (discUnzipWith v c (Mark.wen :: p.1) (Mark.wen :: p.2) d).Valid :=
    valid_discUnzipWith hd hD hs (p := (Mark.wen :: p.1, Mark.wen :: p.2))
      (ArrowOp.mem_splitWord_cons_wen.2 ⟨p, hp, rfl⟩)
  have hU' := valid_discUnzipWith hd' hD' hs' hp
  refine single_sub_single_mem_span_of_cancelWens_eq K hU hU' ?_
  have hcw : ∀ t b : List Mark, Mark.cancelWens (t ++ [Mark.wen] ++ Mark.wen :: b) =
      Mark.cancelWens (t ++ b) := fun t b => by
    rw [List.append_assoc, List.singleton_append]
    exact Mark.cancelWensAux_append_wen_wen t false b
  have hmw : ∀ (e : ℕ) (vs : List Bool) (k : ℕ) (L : List Strand) (lo : List (List Mark))
      (ch : List Unit) (f : List Mark → List Mark),
      (Diagram.mk e vs k L lo ch).mapWords f =
        Diagram.mk e vs k (L.map fun s => (s.1, f s.2.1, s.2.2)) (lo.map f) ch :=
    fun _ _ _ _ _ _ _ => rfl
  have hsv : ∀ (e : ℕ) (vs : List Bool) (k : ℕ) (L : List Strand) (lo : List (List Mark))
      (ch : List Unit) (vs' : List Bool),
      (Diagram.mk e vs k L lo ch).setVertices vs' = Diagram.mk e vs' k L lo ch :=
    fun _ _ _ _ _ _ _ => rfl
  rw [ArrowFlow.discUnzipWith_eq hd hS hx1 hx2,
    discUnzipWith_setVertices (by rw [strandFrom_edit id hE, hs]; rfl),
    discUnzipWith_edit_eq hd hE hdE hS hx1 hx2, hE1, hE2, hrest, eraseIdx_modify_self, hsv,
    hmw, hmw, List.map_id, List.map_map, List.map_map, List.map_cons, List.map_cons,
    List.map_cons, List.map_cons]
  have e1 : ((fun s : Strand => (s.1, Mark.cancelWens s.2.1, s.2.2)) ∘ smap (dRho v))
        (a₁, t₁ ++ [Mark.wen] ++ Mark.wen :: p.1, End.cap c) =
      ((fun s : Strand => (s.1, Mark.cancelWens s.2.1, s.2.2)) ∘ smap (dRho v))
        (a₁, (a₁, t₁, End.leg v 1).2.1 ++ p.1, End.cap c) := by
    change (dRho v a₁, Mark.cancelWens (t₁ ++ [Mark.wen] ++ Mark.wen :: p.1), _) =
      (dRho v a₁, Mark.cancelWens (t₁ ++ p.1), _)
    rw [hcw]
    rfl
  have e2 : ((fun s : Strand => (s.1, Mark.cancelWens s.2.1, s.2.2)) ∘ smap (dRho v))
        (a₂, t₂ ++ [Mark.wen] ++ Mark.wen :: p.2, End.cap d.caps) =
      ((fun s : Strand => (s.1, Mark.cancelWens s.2.1, s.2.2)) ∘ smap (dRho v))
        (a₂, (a₂, t₂, End.leg v 2).2.1 ++ p.2, End.cap d.caps) := by
    change (dRho v a₂, Mark.cancelWens (t₂ ++ [Mark.wen] ++ Mark.wen :: p.2), _) =
      (dRho v a₂, Mark.cancelWens (t₂ ++ p.2), _)
    rw [hcw]
    rfl
  rw [e1, e2]

/-- The unzip of a capped edge sends the relation TV, three wens around a vertex being removed
and the type of the vertex changed, into the span of the relations. -/
theorem opLin_discTerms_dropAt_legs_mem_span (v c : ℕ) {d : Diagram Unit} {u : ℕ}
    (hd : d.Valid) (hu : u < d.vertices.length) (h0 : NextTo Mark.wen (End.leg u 0) d)
    (h1 : NextTo Mark.wen (End.leg u 1) (dropAt (End.leg u 0) d))
    (h2 : NextTo Mark.wen (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d)))
    (hd' : ((dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))).setVertices
      (d.vertices.modify u not)).Valid) :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single d 1 - Finsupp.single
      ((dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))).setVertices
        (d.vertices.modify u not)) 1) ∈ Submodule.span K (ArrowRel K false) := by
  by_cases hD : DiscUnzippable v c d
  · by_cases huv : u = v
    · subst huv
      exact opLin_discTerms_dropAt_legs_self K hd h0 h1 h2 hd' hD
    · exact opLin_discTerms_dropAt_legs_of_ne K hd hu h0 h1 h2 hd' hD huv
  · have hD' : ¬DiscUnzippable v c
        ((dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))).setVertices
          (d.vertices.modify u not)) := fun h => by
      have h' : DiscUnzippable v c
          (dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))) := h
      exact hD ((discUnzippable_dropAt _ v c d).1 ((discUnzippable_dropAt _ v c _).1
        ((discUnzippable_dropAt _ v c _).1 h')))
    rw [map_sub, opLin_discTerms_single_of_not K hd hD, opLin_discTerms_single_of_not K hd' hD']
    exact single_sub_single_dropAt_legs_mem_span K hd hu h0 h1 h2 hd'

end ArrowSpace

end WFoamB
