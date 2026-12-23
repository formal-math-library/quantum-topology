/-
The labels of a diagram are determined by its tracks.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.PageBox
import Canon.Lemmas.Supplements.GraphHQFT.Diagram.Row
import Canon.Lemmas.Supplements.GraphHQFT.Diagram.Slots

/-!
# The labels of a diagram

In a diagram of a surgery presentation every strand leads to a coupon.  So the labels of the strands
are determined by the tracks: at a coupon by its track, and along a strand by the degrees of the
strands in front of it.

## Main results

* `Supplements.GraphHQFT.labels_unique`: labels of two diagrams with the same tracks agree.
* `Supplements.GraphHQFT.drawing_ext`: a drawing is determined by its diagram and its tracks.
-/

open Set Braid DefectTQFT

universe w' v'

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT
open FieldTheoryResults.SurgeryHQFT (LiesAlong)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : SurgeryPresentation P}
  {D : ClosedBraidDiagram Q} {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}
  {t : P.TrackSystem} {turn turn' : P.graph.Turn → G × Bool}
  {page page' : List (P.Box Q.components ⊕ (G × (Fin P.graph.arcs ⊕ Fin Q.components) × Bool))}

/-- The labels of the slots of a box on an edge of the page. -/
theorem getElem?_of_takes (hp : page.map Sum.getLeft? = D.boxes) {top : Bool}
    {c : P.Box Q.components} {i : ℕ} (h : Takes D top c i) :
    (pageLabels (GGraph.labels φ t turn top) page)[i]? =
      (GGraph.labels φ t turn top c)[i - slotsBefore (boxWidth P top) D.boxes c]? := by
  obtain ⟨j, hj, rfl⟩ := h
  rw [Nat.add_sub_cancel_left]
  obtain ⟨q, hq, -⟩ := D.existsUnique_boxes c
  rw [slotsBefore_eq _ hq (D.existsUnique_boxes c), ← hp]
  rw [← hp, List.getElem?_map, Option.map_eq_some_iff] at hq
  obtain ⟨a, ha, hc⟩ := hq
  obtain rfl : a = .inl c := by simpa using hc
  exact getElem?_pageLabels _ (length_labels_eq_width t turn top) page ha hj

/-- The label of a strand that passes is the same on both edges of the page. -/
theorem getElem?_of_free (hp : page.map Sum.getLeft? = D.boxes) {top : Bool} {i : ℕ}
    (hi : i < D.slots) (h : ∀ c, ¬ Takes D top c i) :
    (pageLabels (GGraph.labels φ t turn false) page)[i]? =
      (pageLabels (GGraph.labels φ t turn true) page)[i]? := by
  obtain ⟨q, hq, hi⟩ := (exists_none_iff D top i).2 ⟨hi, h⟩
  have hs (top : Bool) : slotStart (boxWidth P top) (page.map Sum.getLeft?) q = i := by
    rw [hp, ← hi]
    cases top <;> cases ‹Bool› <;> simp [slotStart_eq D hq]
  rw [← hp, List.getElem?_map, Option.map_eq_some_iff] at hq
  obtain ⟨a, ha, hc⟩ := hq
  obtain ⟨b, rfl⟩ := Sum.isRight_iff.1 (by simpa using hc)
  have key (top : Bool) : (pageLabels (GGraph.labels φ t turn top) page)[i]? = some b := by
    have := getElem?_pageLabels _ (length_labels_eq_width (φ := φ) t turn top) page ha (j := 0)
      (Nat.lt_succ_self 0)
    rwa [hs, add_zero] at this
  rw [key, key]

/-- The row over a word depends on the letters as numbers only. -/
theorem wordRow_congr {ι : Type} {d : ι → G} (r : List (G × ι)) {n n' : ℕ} :
    ∀ {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)},
      (w.map fun a => ((a.1 : ℕ), a.2)) = w'.map (fun a => ((a.1 : ℕ), a.2)) →
        wordRow d w r = wordRow d w' r
  | [], [], _ => rfl
  | a :: w, a' :: w', h => by
    obtain ⟨⟨h₀, h₁⟩, h⟩ : ((a.1 : ℕ) = a'.1 ∧ a.2 = a'.2) ∧ _ := by simpa using h
    rw [wordRow, wordRow, h₀, h₁, wordRow_congr r h]

/-- Two diagrams have a box over the same first slot. -/
theorem slotsBefore_congr (D' : ClosedBraidDiagram Q) {top : Bool} {c : P.Box Q.components} {i : ℕ}
    (h : Takes D top c i) :
    slotsBefore (boxWidth P top) D.boxes c = slotsBefore (boxWidth P top) D'.boxes c := by
  obtain ⟨j, hj, -⟩ := h
  have hj : 0 < boxWidth P top c := by omega
  obtain ⟨l, -, hl⟩ := takes_of_takes D D' (c := c) (top := top) ⟨0, hj, rfl⟩
  obtain ⟨m, -, hm⟩ := takes_of_takes D' D (c := c) (top := top) ⟨0, hj, rfl⟩
  omega

/-- **The labels of a diagram are determined by its tracks** and the degrees of the strands. -/
theorem labels_unique (D D' : ClosedBraidDiagram Q)
    {d : (Fin P.graph.arcs ⊕ Fin Q.components) × Bool → G}
    {row row' : List (G × (Fin P.graph.arcs ⊕ Fin Q.components) × Bool)}
    (hp : page.map Sum.getLeft? = D.boxes) (hp' : page'.map Sum.getLeft? = D'.boxes)
    (hr : pageLabels (GGraph.labels φ t turn false) page = row)
    (hr' : pageLabels (GGraph.labels φ t turn' false) page' = row')
    (hw : wordRow d D.word (pageLabels (GGraph.labels φ t turn true) page) = row)
    (hw' : wordRow d D'.word (pageLabels (GGraph.labels φ t turn' true) page') = row')
    (hd : row.map (strandDegree d) = row'.map (strandDegree d)) :
    turn = turn' ∧ row = row' ∧ pageLabels (GGraph.labels φ t turn true) page =
      pageLabels (GGraph.labels φ t turn' true) page' := by
  rw [← wordRow_congr _ (DiagramPicture.word_eq D D')] at hw'
  have hlen (turn page) {D : ClosedBraidDiagram Q} (hp : page.map Sum.getLeft? = D.boxes)
      (top : Bool) : (pageLabels (GGraph.labels φ t turn top) page).length = D.slots := by
    rw [← sum_width_labels (φ := φ) t turn top page, hp, D.sum_width]
  have hlen' (top : Bool) : (pageLabels (GGraph.labels φ t turn' top) page').length = D.slots :=
    (hlen turn' page' hp' top).trans (DiagramPicture.slots_eq D' D)
  -- a strand has the same labels at one end if it has at the other end
  have hword (y : Fin D.slots) : row[(y : ℕ)]? = row'[(y : ℕ)]? ↔
      (pageLabels (GGraph.labels φ t turn true) page)[(strandPerm D.word y : ℕ)]? =
        (pageLabels (GGraph.labels φ t turn' true) page')[(strandPerm D.word y : ℕ)]? := by
    have h := getElem?_wordRow_eq_iff (d := d) D.word _ _ (hlen turn page hp true) (hlen' true)
      (by rwa [hw, hw']) y
    rwa [hw, hw'] at h
  have hcoupon {top : Bool} {c : Fin P.graph.coupons ⊕ Fin Q.components} {i : ℕ}
      (h : Takes D top (c.map .inl id) i) :
      (pageLabels (GGraph.labels φ t turn top) page)[i]? =
        (pageLabels (GGraph.labels φ t turn' top) page')[i]? := by
    rw [getElem?_of_takes hp h, getElem?_of_takes hp' (takes_of_takes D D' h),
      slotsBefore_congr D' h]
    cases c <;> rfl
  have hfree {i : ℕ} (hi : i < D.slots) (h : ∀ c, ¬ Takes D false c i) : row[i]? = row'[i]? ↔
      (pageLabels (GGraph.labels φ t turn true) page)[i]? =
        (pageLabels (GGraph.labels φ t turn' true) page')[i]? := by
    rw [← hr, ← hr', getElem?_of_free hp hi h, getElem?_of_free hp'
      (hi.trans_eq (DiagramPicture.slots_eq D D')) fun c hc => h c (takes_of_takes D' D hc)]
  -- every strand leads to a coupon
  have hall := slot_induction hword (fun i => hfree i.2) (fun c i hc => hr ▸ hr' ▸ hcoupon hc)
    fun c i hc => hcoupon hc
  have hext {r r' : List (G × (Fin P.graph.arcs ⊕ Fin Q.components) × Bool)}
      (hr : r.length = D.slots) (hr' : r'.length = D.slots)
      (h : ∀ i : Fin D.slots, r[(i : ℕ)]? = r'[(i : ℕ)]?) : r = r' := List.ext_getElem? fun p => by
    rcases lt_or_ge p D.slots with hp | hp
    · exact h ⟨p, hp⟩
    · rw [List.getElem?_eq_none (by rwa [hr]), List.getElem?_eq_none (by rwa [hr'])]
  have hup := hext (hlen turn page hp true) (hlen' true) fun i => by
    have := (hword ((strandPerm D.word).symm i)).1 (hall _)
    rwa [Equiv.apply_symm_apply] at this
  have hrow : row = row' := hext (hr ▸ hlen turn page hp false) (hr' ▸ hlen' false) hall
  refine ⟨funext fun a => ?_, hrow, hup⟩
  -- the element and the sign at a turn are those of its first slot
  have hboth (top : Bool) : pageLabels (GGraph.labels φ t turn top) page =
      pageLabels (GGraph.labels φ t turn' top) page' := by
    cases top
    exacts [hr.trans (hrow.trans hr'.symm), hup]
  have ha : (a.1.2 == !a.1.2) = false := by cases a.1.2 <;> rfl
  have hT : Takes D (!a.1.2) (.inl (.inr a)) _ := ⟨0, by simp [boxWidth, ha], rfl⟩
  have h := congrArg (·[slotsBefore (boxWidth P !a.1.2) D.boxes (.inl (.inr a)) + 0]?)
    (hboth !a.1.2)
  rw [getElem?_of_takes hp hT, getElem?_of_takes hp' (takes_of_takes D D' hT),
    slotsBefore_congr D' hT] at h
  simp only [add_zero, Nat.sub_self, GGraph.labels, ha, cond_false, List.getElem?_cons_zero,
    Option.some.injEq, Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.2

/-- The entry of a page at a slot: a box or the label of a strand. -/
theorem exists_getElem?_entryRow (hp : page.map Sum.getLeft? = D.boxes) {top : Bool} {i : ℕ}
    (hi : i < D.slots) : ∃ a, (entryRow (boxWidth P top) page)[i]? = some a ∧
      (∀ c, a = .inl c ↔ Takes D top c i) ∧
        ∀ b, a = .inr b → (pageLabels (GGraph.labels φ t turn top) page)[i]? = some b := by
  obtain ⟨q, a, hq, h₀, h₁⟩ := exists_entry (boxWidth P top) D.boxes (i := i)
    (by rwa [D.sum_width])
  have hq' := hq
  rw [← hp, List.getElem?_map, Option.map_eq_some_iff] at hq
  obtain ⟨a, ha, rfl⟩ := hq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₀
  have hj : j < a.getLeft?.elim 1 (boxWidth P top) := by omega
  have hT (c) (h : a = .inl c) : Takes D top c (slotStart (boxWidth P top) D.boxes q + j) := by
    subst h
    exact ⟨j, hj, by rw [slotsBefore_eq _ hq' (D.existsUnique_boxes c)]⟩
  refine ⟨a, ?_, fun c => ⟨hT c, fun hc => ?_⟩, ?_⟩
  · rw [← hp]
    exact getElem?_entryRow _ page ha (by cases a <;> exact hj)
  · rcases a with c' | b
    · rw [(hT c' rfl).eq hc]
    · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      exact (((exists_none_iff D top _).1 ⟨q, hq', rfl⟩).2 c hc).elim
  · rintro b rfl
    rw [← hp]
    have := getElem?_pageLabels _ (length_labels_eq_width (φ := φ) t turn top) page ha hj
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    exact this

/-- **Pages with the same boxes in the same slots and the same labels** have the same entries. -/
theorem entryRow_eq (D D' : ClosedBraidDiagram Q) (hp : page.map Sum.getLeft? = D.boxes)
    (hp' : page'.map Sum.getLeft? = D'.boxes) {top : Bool}
    (h : pageLabels (GGraph.labels φ t turn top) page =
      pageLabels (GGraph.labels φ t turn' top) page') :
    entryRow (boxWidth P top) page = entryRow (boxWidth P top) page' := by
  have hlen {page : List (P.Box Q.components ⊕ (G × (Fin P.graph.arcs ⊕ Fin Q.components) × Bool))}
      {D : ClosedBraidDiagram Q} (hp : page.map Sum.getLeft? = D.boxes) :
      (entryRow (boxWidth P top) page).length = D.slots := by
    rw [length_entryRow, hp, D.sum_width]
  refine List.ext_getElem? fun i => ?_
  rcases lt_or_ge i D.slots with hi | hi
  · obtain ⟨a, ha, hb, hr⟩ := exists_getElem?_entryRow (φ := φ) (t := t) (turn := turn) hp
      (top := top) hi
    obtain ⟨a', ha', hb', hr'⟩ := exists_getElem?_entryRow (φ := φ) (t := t) (turn := turn') hp'
      (top := top) (hi.trans_eq (DiagramPicture.slots_eq D D'))
    rw [ha, ha']
    rcases a with c | b
    · rw [(hb' c).2 (takes_of_takes D D' ((hb c).1 rfl))]
    rcases a' with c' | b'
    · exact absurd ((hb c').2 (takes_of_takes D' D ((hb' c').1 rfl))) (by simp)
    · have := (hr b rfl).symm.trans ((congrArg (·[i]?) h).trans (hr' b' rfl))
      rw [Option.some.inj this]
  · rw [List.getElem?_eq_none (by rwa [hlen hp]), List.getElem?_eq_none
      (by rwa [hlen hp', DiagramPicture.slots_eq D' D])]

/-- A path that lies along a curve is determined by it. -/
theorem path_eq_of_liesAlong {W : Type} [TopologicalSpace W] {Ω : Set W} {g : C(↥Ωᶜ, X)}
    {γ : ℝ → W} {y z : X} {p q : Path y z} (hp : LiesAlong g γ p) (hq : LiesAlong g γ q) :
    p = q := by
  ext s
  obtain ⟨h, hs⟩ := hp s
  obtain ⟨h', hs'⟩ := hq s
  exact hs.trans hs'.symm

/-- **A drawing is determined by its diagram and its tracks.** -/
theorem drawing_ext {D D' : Q.Drawing φ} (h : D.toClosedBraidDiagram = D'.toClosedBraidDiagram)
    (ht : D.tracks = D'.tracks) (hl : D.linkTrack = D'.linkTrack) : D = D' := by
  obtain ⟨D, t, l, turn, label, page, hp, hr, hw, hm, h₁, h₂⟩ := D
  obtain ⟨D', t', l', turn', label', page', hp', hr', hw', hm', h₁', h₂'⟩ := D'
  obtain rfl : D = D' := h
  obtain rfl : t = t' := ht
  obtain rfl : l = l' := hl
  obtain ⟨rfl, hrow, -⟩ := labels_unique D D hp hp' hr hr' hw hw' (by
    simp only [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    obtain ⟨p, hp, h⟩ := hm i
    obtain ⟨p', hp', h'⟩ := hm' i
    exact h.symm.trans ((congrArg (fun p => φ (FundamentalGroup.Concat.mk p))
      (path_eq_of_liesAlong hp hp')).trans h'))
  obtain rfl := List.ofFn_injective hrow
  obtain ⟨rfl, -⟩ := eq_of_pageLabels_eq (fun _ => rfl) (hp.trans hp'.symm) (hr.trans hr'.symm)
  rfl

end Supplements.GraphHQFT

end
