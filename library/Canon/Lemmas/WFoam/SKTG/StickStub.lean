import Canon.Lemmas.WFoam.SKTG.StickLoop

/-!
# Vertex boxes with an arrow end on the stuck edge

Summed over the directions of the arrows of the diagram that is stuck on, a term of the box at
the new vertex with an arrow end on the stuck edge gives zero: numbered after the chords of the
first diagram, its arrows become arrows of that diagram.

## Main results

* `WFoamB.StickShape.toOpened_stickRewire_stub`.
-/

namespace WFoamB.StickShape

open Diagram ChordRel ArrowFlow ArrowSpace

variable {K : Type*} [Field K] (S : StickShape)

/-- Exchange the blocks of `q` and of `r` numbers after the first `p`. -/
def swapBlocks (p q r i : ℕ) : ℕ :=
  if i < p then i else if i < p + q then i + r else if i < p + q + r then i - q else i

theorem swapBlocks_injective (p q r : ℕ) : Function.Injective (swapBlocks p q r) := by
  intro i j h
  unfold swapBlocks at h
  split_ifs at h <;> omega

theorem map_range_swapBlocks (p q r : ℕ) :
    ((List.range (p + q + r)).map (swapBlocks p q r)).Perm (List.range (p + q + r)) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_range.map (swapBlocks_injective p q r))
    List.nodup_range).2 fun i => ?_
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    unfold swapBlocks
    split_ifs <;> omega
  · intro hi
    refine ⟨swapBlocks p r q i, ?_, ?_⟩ <;> unfold swapBlocks <;> split_ifs <;> omega

/-- Renumbering the arrows of a valid diagram by a permutation keeps it valid. -/
theorem valid_mapMarks_perm {d : Diagram Unit} (hd : d.Valid) {σ : ℕ → ℕ}
    (hσ : ((List.range d.chords.length).map σ).Perm (List.range d.chords.length)) :
    (d.mapMarks (Mark.map σ)).Valid := by
  refine ⟨hasSkeleton_of_sameEdges (sameEdges_mapMarks _ d) hd.1, ?_⟩
  show ((d.mapMarks (Mark.map σ)).marks.filter _).Perm _
  rw [marks_mapMarks, List.filter_map]
  have e : ((fun x : Mark => decide (x ≠ Mark.wen)) ∘ Mark.map σ) =
      fun x : Mark => decide (x ≠ Mark.wen) := funext fun x =>
    decide_eq_decide.2 (not_congr (Mark.map_eq_wen σ x))
  rw [e]
  refine (hd.2.map (Mark.map σ)).trans ?_
  rw [List.map_flatMap]
  refine List.Perm.trans (List.Perm.of_eq ?_) (hσ.flatMap_right _)
  rw [List.flatMap_map]
  rfl

/-- Renaming commutes with directing, for an injective renaming. -/
theorem flipMark_image_map {σ : ℕ → ℕ} (hσ : Function.Injective σ) (T : Finset ℕ) (z : Mark) :
    SKTG.flipMark (T.image σ) (z.map σ) = (SKTG.flipMark T z).map σ := by
  have hm : ∀ c, σ c ∈ T.image σ ↔ c ∈ T := fun c => hσ.mem_finset_image
  rcases mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
  · show (if _ then _ else _) = (if _ then _ else _ : Mark).map _
    rw [apply_ite (Mark.map σ)]
    exact if_congr (hm c) rfl rfl
  · show (if _ then _ else _) = (if _ then _ else _ : Mark).map _
    rw [apply_ite (Mark.map σ)]
    exact if_congr (hm c) rfl rfl
  · rfl

/-- The marks put at an end are images of the marks of the vertex. -/
theorem map_words (f : Mark → Mark) (wx wy ws : List Mark) (e : End) :
    (S.words wx wy ws e).map f = S.words (wx.map f) (wy.map f) (ws.map f) e := by
  unfold words
  split_ifs <;> simp

variable {A b : Diagram Unit} {wx wy ws : List Mark} {cs : List Unit}

/-- Directing the arrows of the second diagram before or after the vertex is put on. -/
theorem marked_mapMarks_flipMark (hA : A.Valid) {T : Finset ℕ}
    (hT : T ⊆ Finset.range b.chords.length) (wx wy ws : List Mark) (cs : List Unit) :
    (S.marked A b wx wy ws cs).mapMarks (SKTG.flipMark (T.image (· + A.chords.length))) =
      S.marked A (b.mapMarks (SKTG.flipMark T)) wx wy ws cs := by
  have hN : ∀ b' : Diagram Unit, (Diagram.juxt A b').chords = A.chords ++ b'.chords := fun _ => rfl
  have hfix : ∀ z : Mark, SKTG.flipMark (T.image (· + A.chords.length))
      (z.map (· + (Diagram.juxt A b).chords.length)) =
      z.map (· + (Diagram.juxt A b).chords.length) := fun z => by
    have hm : ∀ c, c + (Diagram.juxt A b).chords.length ∉ T.image (· + A.chords.length) :=
      fun c h => by
      obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h
      have := Finset.mem_range.1 (hT hi)
      rw [hN, List.length_append] at e
      omega
    rcases mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · exact if_neg (hm c)
    · exact if_neg (hm c)
    · rfl
  unfold marked
  rw [Diagram.mapMarks_dress, ← juxt_mapMarks_flipMark hA T]
  simp only [map_words, List.map_map, Function.comp_def, hfix]
  simp only [dress, Diagram.mapMarks, setStrands, setLoops, strands_mk, loops_mk, ends_mk,
    vertices_mk, caps_mk, chords_mk, List.map_map, List.flatMap_singleton']
  congr 1
  · exact List.map_congr_left fun s _ => by
      simp [List.map_eq_flatMap]
  · exact List.map_congr_left fun w _ => by
      simp [List.map_eq_flatMap]

variable (hn : 0 < S.bd.length)

include hn

/-- **A term with an arrow end on the stuck edge gives zero**, summed over the directions of the
arrows of the second diagram. -/
theorem toOpened_stickRewire_stub (hA : A.Valid) (hAw : A.WenFree) (hAb : A.boundary = S.bdA)
    (hb : b.Valid) (hbc : b.caps = 0) (hbw : b.WenFree) (hbb : b.boundary = S.bdB)
    (hV : (S.vertexDiagram wx wy ws cs).Valid) (hVw : (S.vertexDiagram wx wy ws cs).WenFree)
    (hws : ws ≠ []) :
    toOpened K (S.stickRewire K (ArrowSpace.juxt K true
      (ArrowSpace.juxt K true (of K true A) (ArrowSpace.mk K true (Orientation.orientSum K b)))
      (of K true (S.vertexDiagram wx wy ws cs)))) = 0 := by
  classical
  set nA := A.chords.length with hnA
  set nb := b.chords.length with hnb
  set σ := swapBlocks nA nb cs.length with hσd
  set sh : List Mark → List Mark := List.map (Mark.map (· + nA)) with hsh
  have hσA : ∀ z ∈ A.marks, Mark.map σ z = z := fun z hz => by
    have hlt : ∀ c, z.chord = some c → σ c = c := fun c hc => if_pos (hA.chord_lt hz hc)
    rcases mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · exact congrArg Mark.over (hlt c rfl)
    · exact congrArg Mark.under (hlt c rfl)
    · rfl
  have hV' : ∀ z ∈ wx ++ wy ++ ws, z ∈ (S.vertexDiagram wx wy ws cs).marks := fun z hz => by
    cases hβ : S.β <;>
      simpa [vertexDiagram, Diagram.marks, Diagram.words, hβ, or_assoc] using hz
  have hσV : ∀ w, (∀ z ∈ w, z ∈ wx ++ wy ++ ws) →
      (w.map (Mark.map (· + (Diagram.juxt A b).chords.length))).map (Mark.map σ) = sh w := by
    intro w hw
    rw [hsh, List.map_map]
    refine List.map_congr_left fun z hz => ?_
    have hlt : ∀ c, z.chord = some c → σ (c + (Diagram.juxt A b).chords.length) = c + nA :=
      fun c hc => by
      have := hV.chord_lt (hV' z (hw z hz)) hc
      simp only [vertexDiagram, chords_mk] at this
      have hl : (Diagram.juxt A b).chords.length = nA + nb := List.length_append
      rw [hl, hσd]
      unfold swapBlocks
      split_ifs <;> omega
    rcases mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · exact congrArg Mark.over (hlt c rfl)
    · exact congrArg Mark.under (hlt c rfl)
    · rfl
  set A' := A.dress (fun z => [z]) (S.words (sh wx) (sh wy) []) (A.chords ++ cs) with hA'
  set fs := if S.β then (sh ws).reverse else sh ws with hfs
  obtain ⟨hYv, -⟩ := S.stickRewire_of (K := K) hA hAb hb hbb hV
  set Y := (S.closing (Diagram.juxt A b).vertices).finish (S.marked A b wx wy ws cs) with hY
  have hYc : Y.chords.length = nA + nb + cs.length := by
    rw [hY, Closing.chords_finish]
    show ((Diagram.juxt A b).chords ++ cs).length = _
    simp [Diagram.juxt, hnA, hnb]
    omega
  have hYv' : (Y.mapMarks (Mark.map σ)).Valid :=
    valid_mapMarks_perm hYv (hYc ▸ map_range_swapBlocks _ _ _)
  -- the renamed diagram has the marks of the vertex among those of the first one
  have hmain : (S.marked A b wx wy ws cs).mapMarks (Mark.map σ) =
      (Diagram.juxt A' b).dress (fun z => [z]) (fun e => if e = End.tangle S.endsA then fs else [])
        (Diagram.juxt A' b).chords := by
    have hA'e : S.endsA = A.ends := by rw [← Diagram.length_boundary, hAb, length_bdA]
    have hAe : ∀ e ∈ A.strandEnds, e ≠ End.tangle S.endsA := fun e he h => by
      have := tangle_lt_of_mem (hA.1.subset (h ▸ he))
      omega
    have hP : S.place = S.bd.length + 2 * S.below := rfl
    have hE : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
    have hbe : ∀ e : End, End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) e ≠
        End.tangle S.place ∧ End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) e ≠
        End.tangle (S.place + 1) := by
      rintro (i | ⟨v, l⟩ | c) <;> refine ⟨fun h => ?_, fun h => ?_⟩
      any_goals
        have := Sum.inl.inj h
        change i + A.ends = _ at this
        omega
      all_goals cases h
    have hgA : ∀ e ∈ A.strandEnds, (S.words
          (wx.map (Mark.map (· + (Diagram.juxt A b).chords.length)))
          (wy.map (Mark.map (· + (Diagram.juxt A b).chords.length)))
          (ws.map (Mark.map (· + (Diagram.juxt A b).chords.length))) e).map (Mark.map σ) =
        S.words (sh wx) (sh wy) [] e := fun e he => by
      rw [map_words, hσV wx fun z hz => by simp [hz], hσV wy fun z hz => by simp [hz],
        hσV ws fun z hz => by simp [hz]]
      unfold words
      simp [hAe e he]
    have hgb : ∀ e : End, (S.words (wx.map (Mark.map (· + (Diagram.juxt A b).chords.length)))
          (wy.map (Mark.map (· + (Diagram.juxt A b).chords.length)))
          (ws.map (Mark.map (· + (Diagram.juxt A b).chords.length)))
          (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) e)).map (Mark.map σ) =
        if End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) e = End.tangle S.endsA
          then fs else [] := fun e => by
      rw [map_words, hσV wx fun z hz => by simp [hz], hσV wy fun z hz => by simp [hz],
        hσV ws fun z hz => by simp [hz]]
      unfold words
      rw [if_neg (hbe e).1, if_neg (hbe e).2]
    have hσb : ∀ w : List Mark, (∀ z ∈ w, z ∈ b.marks) →
        (w.map (Mark.map (· + nA))).map (Mark.map σ) =
          w.map (Mark.map (· + (nA + cs.length))) := fun w hw => by
      rw [List.map_map]
      refine List.map_congr_left fun z hz => ?_
      have hlt : ∀ c, z.chord = some c → σ (c + nA) = c + (nA + cs.length) := fun c hc => by
        have := hb.chord_lt (hw z hz) hc
        rw [hσd]
        unfold swapBlocks
        split_ifs <;> omega
      rcases mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
      · exact congrArg Mark.over (hlt c rfl)
      · exact congrArg Mark.under (hlt c rfl)
      · rfl
    have hch : (Diagram.juxt A b).chords ++ cs = (Diagram.juxt A' b).chords :=
      List.ext_getElem (by simp [Diagram.juxt, hA', dress]; omega) fun _ _ _ => rfl
    rw [← hch]
    simp only [marked, hA', dress, Diagram.juxt, Diagram.mapMarks, setStrands, setLoops,
      strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_append,
      List.map_map, List.flatMap_singleton', List.length_append]
    simp only [show (Diagram.juxt A b).chords.length = nA + nb from List.length_append] at hgA hgb
    refine congrArg₂ (fun s l => Diagram.mk _ _ _ s l _) (congrArg₂ (· ++ ·)
      (List.map_congr_left fun s hs => ?_) (List.map_congr_left fun s hs => ?_))
      (congrArg₂ (· ++ ·) (List.map_congr_left fun w hw => ?_)
        (List.map_congr_left fun w hw => ?_))
    · have hm : s.2.1.map (Mark.map σ) = s.2.1 :=
        (List.map_congr_left fun z hz => hσA z (List.mem_flatten.2
          ⟨_, List.mem_append_left _ (List.mem_map_of_mem hs), hz⟩)).trans (List.map_id' _)
      have h1 : s.1 ∈ A.strandEnds := List.mem_flatMap.2 ⟨s, hs, by simp⟩
      have h2 : s.2.2 ∈ A.strandEnds := List.mem_flatMap.2 ⟨s, hs, by simp⟩
      simp only [Function.comp_apply, List.map_append, List.map_reverse, hm]
      rw [hgA _ h1, hgA _ h2, if_neg (hAe _ h1), if_neg (hAe _ h2)]
      simp
    · simp only [Function.comp_apply, List.map_append, List.map_reverse]
      rw [hgb, hgb, ← hnA, hσb _ fun z hz => List.mem_flatten.2
        ⟨_, List.mem_append_left _ (List.mem_map_of_mem hs), hz⟩]
    · simp only [Function.comp_apply]
      exact (List.map_congr_left fun z hz => hσA z (List.mem_flatten.2
        ⟨_, List.mem_append_right _ hw, hz⟩)).trans (List.map_id' _)
    · simp only [Function.comp_apply]
      rw [← hnA, hσb _ fun z hz => List.mem_flatten.2 ⟨_, List.mem_append_right _ hw, hz⟩]
  have hA's : A'.HasSkeleton := by
    show A'.strandEnds.Perm _
    rw [hA', strandEnds_dress]
    exact hA.1
  have hA'b : A'.boundary = S.bdA := by
    rw [← hAb]
    refine List.map_congr_left fun i _ => ?_
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
    simp [hA', dress, Diagram.stops]
  have hX : Y.mapMarks (Mark.map σ) = (S.closing (Diagram.juxt A' b).vertices).finish
      ((Diagram.juxt A' b).dress (fun z => [z]) (fun e => if e = End.tangle S.endsA then fs else [])
        (Diagram.juxt A' b).chords) := by
    rw [← hmain, hY, ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks,
      Closing.finish_bindMarks]
    rfl
  have hXw : (Y.mapMarks (Mark.map σ)).WenFree := fun h => by
    rw [marks_mapMarks] at h
    obtain ⟨z, hz, e⟩ := List.mem_map.1 h
    rw [Mark.map_eq_wen] at e
    subst e
    exact S.wenFree_finish_marked hAw hbw hVw hz
  have hfs0 : fs ≠ [] := by
    rw [hfs]
    split_ifs <;> simp [hsh, hws]
  have h0 := S.toOpened_flipSum_stub (K := K) hn fs hfs0 hA's hA'b hb hbc hbw hbb hX hYv' hXw
  rw [flipSum, if_pos hYv', shiftedChords, Finset.powerset_image, Finset.sum_image
    (Finset.image_injective (add_left_injective _)).injOn, map_sum] at h0
  rw [Orientation.mk_orientSum]
  simp only [map_sum, LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun T hT => ?_) h0
  have hTb : (b.mapMarks (SKTG.flipMark T)).boundary = S.bdB :=
    (sameEdges_mapMarks _ b).boundary_eq.trans hbb
  obtain ⟨hv, he⟩ := S.stickRewire_of (K := K) hA hAb (Orientation.valid_flip hb T) hTb hV
  rw [he]
  refine congrArg _ ?_
  have e1 : (S.closing (Diagram.juxt A (b.mapMarks (SKTG.flipMark T))).vertices).finish
      (S.marked A (b.mapMarks (SKTG.flipMark T)) wx wy ws cs) =
      Y.mapMarks (SKTG.flipMark (T.image (· + nA))) := by
    rw [← S.marked_mapMarks_flipMark hA (Finset.mem_powerset.1 hT), hY,
      ChordRel.mapMarks_eq_bindMarks (SKTG.flipMark (T.image (· + nA))),
      ChordRel.mapMarks_eq_bindMarks (SKTG.flipMark (T.image (· + A.chords.length))),
      Closing.finish_bindMarks]
    rfl
  rw [e1]
  have hTimg : (T.image (· + nA)).image σ = T.image (· + A'.chords.length) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun c hc => ?_
    have := Finset.mem_range.1 (Finset.mem_powerset.1 hT hc)
    simp only [Function.comp_apply, hσd, hA', dress, chords_mk, List.length_append]
    unfold swapBlocks
    split_ifs <;> omega
  refine (of_eq_of_rename true (e1 ▸ hv) (Orientation.valid_flip hYv' _) σ ?_)
  rw [← hTimg, ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks,
    ChordRel.mapMarks_eq_bindMarks,
    ChordRel.mapMarks_eq_bindMarks, Orientation.bindMarks_bindMarks,
      Orientation.bindMarks_bindMarks]
  refine congrArg (fun f => Y.bindMarks f) (funext fun z => ?_)
  simp [flipMark_image_map (swapBlocks_injective _ _ _), hσd]

end WFoamB.StickShape
