/-
The picture of a Gauss diagram, and the words that present it.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DrawnWord
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.NamedNodes

/-!
# Words that present the picture of a Gauss diagram

The picture of a Gauss diagram has a node for each crossing, each vertex and each closed component
without crossings. Words of simple tangles that present it are isotopic: they differ in the names of
the pieces only. The order of the edges, the beginnings of the closed components and the numbers of
the crossings do not matter.

## Main definition

* `RefinedNotions.TrivalentIsotopy.IsPictureOf`: a word presents the picture of a Gauss diagram.

## Main results

* `RefinedNotions.TrivalentIsotopy.IsPictureOf.relisted`, `.renumber`: the picture of a diagram that is
  written in another way.
* `RefinedNotions.TrivalentIsotopy.IsPictureOf.isotopic`: two words that present it are isotopic.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered
open BordismPresentation.StringNets Function

variable {κ κ' : Type*} {w : List (SimpleTangle Label Vertex)} {d d' : Diagram Bool} {g : Port → κ}
  {z : ℕ → κ}

/-- The nodes of the picture of a Gauss diagram, with the names `g` at the places and `z` at the
closed components without crossings. -/
def diagramNodes (d : Diagram Bool) (g : Port → κ) (z : ℕ → κ) : Multiset (PictureNode κ) :=
  pictureNodes (fun x i => (placeEnd d (Sum.inl (x, i)), g (Sum.inl (x, i))))
    (fun e => (placeEnd d (Sum.inr e), g (Sum.inr e))) d.chords
    ((List.range d.vertices.length).map (coupon d)) ((bareLoops d).map fun k => (.loop k, z k))

/-- The legs of the picture of a Gauss diagram. -/
def diagramLegs (d : Diagram Bool) (g : Port → κ) : List (TangleEnd Label × κ) :=
  topRow (fun e => (placeEnd d (Sum.inr e), g (Sum.inr e))) d.ends

/-- The word `w` presents the picture of the Gauss diagram `d`: the names `g` are the same at the
two ends of every piece. -/
def IsPictureOf (w : List (SimpleTangle Label Vertex)) (d : Diagram Bool) (g : Port → κ)
    (z : ℕ → κ) : Prop :=
  (∀ l ∈ links d, g l.2 = g l.1) ∧ IsPictured w (diagramNodes d g z) (diagramLegs d g)

/-- The first closed component through a mark. -/
theorem findIdx_loops_congr {L M : List (List Mark)} {x y : Mark}
    (h : List.Forall₂ (fun u v => x ∈ u ↔ y ∈ v) L M) :
    L.findIdx? (x ∈ ·) = M.findIdx? (y ∈ ·) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.findIdx?_cons, h, ih]

/-- The picture of a diagram whose edges and closed components are listed in another way. -/
theorem IsPictureOf.relisted (h : IsPictureOf w d g z) (hr : Relisted d d') :
    IsPictureOf w d' g z := by
  obtain ⟨h1, h2⟩ := h
  have hs := ChordRel.same_of_relisted hr
  obtain ⟨he, hv, hc, hch, hst, hl⟩ := (ChordRel.relisted_iff _ _).1 hr
  have hF : List.Forall₂ (fun u v : List Mark => u ~r v) d'.loops d.loops := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at hl
    exact hl.imp fun _ _ => Cycle.coe_eq_coe.1
  have ho : d'.isOut = d.isOut := funext fun e => by
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
    exact (hst.map _).mem_iff
  have hp : placeEnd d' = placeEnd d := by
    funext p
    rcases p with ⟨x, i⟩ | e
    · simp only [placeEnd]
      rw [findIdx_loops_congr (hF.imp fun u v h => h.mem_iff)]
    · simp only [placeEnd, ho]
  have hb : bareLoops d' = bareLoops d := by
    rw [bareLoops, hF.length_eq, bareLoops]
    refine List.filter_congr fun k hk => decide_eq_decide.2 ?_
    have hk := List.mem_range.1 hk
    have h3 : d'.loops[k]'(hF.length_eq ▸ hk) ~r d.loops[k] := hF.get _ _
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hF.length_eq ▸ hk), Option.some_inj,
      Option.some_inj]
    exact ⟨fun e => (List.isRotated_nil_iff'.1 (e ▸ h3)).symm,
      fun e => List.isRotated_nil_iff.1 (e ▸ h3)⟩
  have hcp : coupon d' = coupon d := by
    funext v
    simp only [coupon, hv, ho]
  refine ⟨?_, ?_⟩
  · exact (forall_mem_links_iff (ι := id) fun _ => rfl).2 ((follows_same (fun _ => rfl) hs).1
      ((forall_mem_links_iff (ι := id) fun _ => rfl).1 h1))
  · rw [diagramNodes, diagramLegs, hp, hb, hcp, hv, he, hch]
    exact h2

/-- The picture of a diagram whose crossings get other numbers. -/
theorem IsPictureOf.renumber (h : IsPictureOf w d g z) (hr : WFoamB.Renumber d d') :
    ∃ g, IsPictureOf w d' g z := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hr
  obtain ⟨h1, h2⟩ := h
  have ha := List.mem_range.1 ha
  have hb := List.mem_range.1 hb
  -- `π` exchanges the numbers, `m` the places at the crossings
  set π : ℕ → ℕ := fun c => if c = a then b else if c = b then a else c with hπ
  let m : Port → Port := Sum.map (Prod.map (Mark.map π) id) id
  have hππ : ∀ c, π (π c) = c := fun c => by
    simp only [hπ]
    split_ifs <;> simp_all
  have hlt : ∀ c < d.chords.length, π c < d.chords.length := fun c hc => by
    simp only [hπ]
    split_ifs <;> assumption
  have hlen : (d.swapChords a b).chords.length = d.chords.length := length_filterMap_swap ha hb
  have hg : ∀ c, (d.swapChords a b).chords.getD c true = d.chords.getD (π c) true := fun c => by
    simp only [List.getD_eq_getElem?_getD]
    exact congrArg (Option.getD · true) (getElem?_filterMap_swap ha hb c)
  have hM : ∀ x, Mark.map π (Mark.map π x) = x := by
    rintro ((c | c) | ⟨⟩)
    exacts [congrArg Mark.over (hππ c), congrArg Mark.under (hππ c), rfl]
  have hm : ∀ x w, x ∈ List.map (Mark.map π) w ↔ Mark.map π x ∈ w := fun x w => by
    conv_lhs => rw [← hM x]
    exact List.mem_map_of_injective (LeftInverse.injective hM)
  have hL : (d.swapChords a b).loops = d.loops.map (List.map (Mark.map π)) := rfl
  have ho : (d.swapChords a b).isOut = d.isOut := funext fun e => by
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff,
      show (d.swapChords a b).stops = d.stops from List.map_map]
  have hp : ∀ p, placeEnd (d.swapChords a b) p = placeEnd d (m p) := by
    rintro (⟨x, i⟩ | e)
    · simp only [placeEnd, hL, m, Sum.map_inl, Prod.map, id]
      rw [findIdx_loops_congr (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun w _ => hm x w))]
    · simp only [placeEnd, ho, m, Sum.map_inr, id]
  have hb' : bareLoops (d.swapChords a b) = bareLoops d := by
    rw [bareLoops, hL, List.length_map, bareLoops]
    refine List.filter_congr fun k _ => decide_eq_decide.2 ?_
    rw [List.getElem?_map]
    simp
  have hcp : coupon (d.swapChords a b) = coupon d := by
    funext v
    simp only [coupon, ho]
    rfl
  refine ⟨g ∘ m, (forall_mem_links_iff (ι := id) fun _ => rfl).2 ?_, ?_⟩
  · have h3 := (forall_mem_links_iff (ι := id) fun _ => rfl).1 h1
    have h4 := (follows_mapMarks (f := Mark.map π) (d := d) (ι := id) (F := fun x i =>
      (g ∘ m) (Sum.inl (x, i))) (E₀ := fun e => g (Sum.inr e)) (E₁ := fun e => g (Sum.inr e))).2
        (by simpa only [comp_apply, m, Sum.map_inl, Prod.map, hM, id] using h3)
    exact ⟨h4.1, h4.2⟩
  · have e₁ : diagramNodes (d.swapChords a b) (g ∘ m) z = diagramNodes d g z := by
      rw [diagramNodes, hb', hcp, diagramNodes, pictureNodes, pictureNodes, Multiset.coe_eq_coe]
      refine List.Perm.append (List.Perm.append ?_ (List.Perm.refl _)) (List.Perm.refl _)
      have h3 : ((List.range d.chords.length).map π).Perm (List.range d.chords.length) :=
        (List.perm_ext_iff_of_nodup (List.nodup_range.map (LeftInverse.injective hππ))
          List.nodup_range).2 fun c => by
            rw [List.mem_map, List.mem_range]
            exact ⟨fun ⟨c', h, e⟩ => e ▸ hlt _ (List.mem_range.1 h),
              fun h => ⟨π c, List.mem_range.2 (hlt c h), hππ c⟩⟩
      refine List.Perm.trans (List.Perm.of_eq ?_) (h3.map _)
      rw [hlen, List.map_map]
      refine List.map_congr_left fun c _ => ?_
      rw [hg, comp_apply]
      refine crossingNode_congr (fun o => funext fun i => ?_) _
      rw [hp]
      cases o <;> rfl
    have e₂ : diagramLegs (d.swapChords a b) (g ∘ m) = diagramLegs d g :=
      List.map_congr_left fun i _ => Prod.ext (hp (Sum.inr (End.tangle i))) rfl
    rw [e₁, e₂]
    exact h2

/-- Different names are changed into given ones. -/
theorem exists_comp_eq {β : Type*} [Nonempty κ'] {f : β → κ} {L : List β} (h : (L.map f).Nodup)
    (f' : β → κ') : ∃ σ : κ → κ', ∀ x ∈ L, σ (f x) = f' x := by
  classical
  refine ⟨fun k => if h : ∃ x ∈ L, f x = k then f' h.choose else Classical.arbitrary κ',
    fun x hx => ?_⟩
  have h1 : ∃ y ∈ L, f y = f x := ⟨x, hx, rfl⟩
  exact (dif_pos h1).trans
    (congrArg f' (List.inj_on_of_nodup_map h h1.choose_spec.1 hx h1.choose_spec.2))

/-- The names in the picture of a Gauss diagram. -/
theorem IsPictureOf.pictureKeys_eq (hd : d.Valid) (hcap : d.caps = 0) (hwen : Mark.wen ∉ d.marks)
    (h : IsPictureOf w d g z) :
    pictureKeys PictureNode.ends (diagramNodes d g z) (diagramLegs d g) =
      ((links d).flatMap (fun l => [g l.1, g l.1]) ++
        ((bareLoops d).map fun k => (Label.loop k, z k)).flatMap fun a => [a.2, a.2] : List κ) := by
  refine pictureKeys_pictureNodes (hd.1.trans (List.Perm.of_eq ?_)) (marks_perm_passages hd hwen)
    h.1 (fun _ _ => rfl) fun _ => rfl
  rw [skeletonEnds, hcap, List.range_zero, List.map_nil, List.append_nil, List.map_map,
    show Vertex.number ∘ coupon d = id from rfl, List.map_id]

/-- **Words that present the picture of one Gauss diagram are isotopic.** -/
theorem IsPictureOf.isotopic {t : List (TangleEnd Label)} {w w' : Picture [] t} (hd : d.Valid)
    (hcap : d.caps = 0) (hwen : Mark.wen ∉ d.marks) {g' : Port → κ} {z' : ℕ → κ}
    (h : IsPictureOf w.1 d g z) (h' : IsPictureOf w'.1 d g' z') : w.Isotopic w' := by
  have e := h.pictureKeys_eq hd hcap hwen
  let L : List (Port ⊕ ℕ) := (links d).map (fun l => Sum.inl l.1) ++ (bareLoops d).map Sum.inr
  have hL : ∀ g z, L.map (Sum.elim g z) = (links d).map (fun l => g l.1) ++
      ((bareLoops d).map fun k => (Label.loop k, z k)).map Prod.snd := fun g (z : ℕ → κ) => by
    simp [L, Function.comp_def]
  have hn := nodup_names h.2 e
  have hn' := nodup_names h'.2 (h'.pictureKeys_eq hd hcap hwen)
  rw [← hL] at hn hn'
  have : Nonempty κ := ⟨z 0⟩
  obtain ⟨σ, hσ⟩ := exists_comp_eq hn (Sum.elim g' z')
  have h1 : ∀ l ∈ links d, σ (g l.1) = g' l.1 := fun l hl =>
    hσ (Sum.inl l.1) (List.mem_append_left _ (List.mem_map_of_mem hl))
  have h2 : ∀ k ∈ bareLoops d, σ (z k) = z' k := fun k hk =>
    hσ (Sum.inr k) (List.mem_append_right _ (List.mem_map_of_mem hk))
  have h3 : ∀ p ∈ ports d, σ (g p) = g' p := fun p hp => by
    obtain ⟨l, hl, rfl | rfl⟩ := exists_mem_links hd hwen hp
    · exact h1 l hl
    · rw [h.1 l hl, h'.1 l hl, h1 l hl]
  have h4 : ∀ k ∈ pictureKeys PictureNode.ends (diagramNodes d g z) (diagramLegs d g),
      ∃ x ∈ L, Sum.elim g z x = k := fun k hk => by
    rw [e, Multiset.mem_coe, List.mem_append, List.mem_flatMap, List.mem_flatMap] at hk
    rw [← List.mem_map, hL, List.mem_append, List.mem_map, List.mem_map]
    exact hk.imp (fun ⟨l, hl, h⟩ => ⟨l, hl, by simpa [eq_comm] using h⟩)
      fun ⟨l, hl, h⟩ => ⟨l, hl, by simpa [eq_comm] using h⟩
  have h5 := h.2.rename (σ := σ) fun k hk k' hk' hkk => by
    obtain ⟨x, hx, rfl⟩ := h4 k hk
    obtain ⟨x', hx', rfl⟩ := h4 k' hk'
    rw [hσ x hx, hσ x' hx'] at hkk
    rw [List.inj_on_of_nodup_map hn' hx hx' hkk]
  have e₁ : (diagramNodes d g z).map (PictureNode.map σ) = diagramNodes d g' z' := by
    have h6 : (bareLoops d).map (Prod.map id σ ∘ fun k => (Label.loop k, z k)) =
        (bareLoops d).map fun k => (Label.loop k, z' k) :=
      List.map_congr_left fun k hk => Prod.ext rfl (h2 k hk)
    rw [diagramNodes, map_pictureNodes, List.map_map, h6, diagramNodes]
    refine pictureNodes_congr (fun c hc o => funext fun i => Prod.ext rfl (h3 _ ?_))
      fun v hv l => Prod.ext rfl (h3 _ ?_)
    · exact (mark_mem_ports hcap hc o i).1
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hv
      exact leg_mem_ports hcap (List.mem_range.1 hn) l
  have e₂ : mapKeys σ (diagramLegs d g) = diagramLegs d g' := by
    rw [mapKeys, diagramLegs, topRow, List.map_map]
    refine List.map_congr_left fun i hi => Prod.ext rfl (h3 _ ?_)
    exact (mem_ports_iff_exists hcap).2 (.inr (.inr ⟨i, List.mem_range.1 hi, rfl⟩))
  rw [e₁, e₂] at h5
  exact h5.isotopic h'.2

end RefinedNotions.TrivalentIsotopy
