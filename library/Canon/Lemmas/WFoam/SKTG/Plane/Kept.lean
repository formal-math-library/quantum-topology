import Canon.Lemmas.WFoam.SKTG.Plane.Pieces
import Canon.Lemmas.WFoam.Symbol.Kept

/-!
# Values along a diagram from which marks are erased

The values that follow a diagram from which some marks are erased are those that follow the diagram
and pass straight through these marks. The same holds when crossings are taken out of a diagram and
the others are numbered anew.

## Main results

* `WFoamB.SKTG.Follows.filter`, `WFoamB.SKTG.Follows.exists_of_filter`: marks are erased.
* `WFoamB.SKTG.Follows.kept`, `WFoamB.SKTG.Follows.exists_of_kept`: crossings are taken out.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {α : Type*} {ι : α → α} {F G : Mark → Bool → α} {E : End → α} {d : Diagram Bool}
  {P : Mark → Bool} {S : Finset ℕ} {u v : α} {w : List Mark}

/-- Values that pass straight through some marks run along a word without these marks. -/
theorem Runs.filter (hι : Involutive ι) (h : Runs ι F u w v)
    (hF : ∀ x ∈ w, P x = false → F x true = ι (F x false)) : Runs ι F u (w.filter P) v := by
  induction w generalizing u with
  | nil => exact h
  | cons x t ih =>
    have ih := ih h.2 fun y hy => hF y (List.mem_cons_of_mem _ hy)
    cases hx : P x with
    | true =>
      rw [List.filter_cons_of_pos hx]
      exact ⟨h.1, ih⟩
    | false =>
      rw [List.filter_cons_of_neg (by simp [hx])]
      rwa [hF x List.mem_cons_self hx, h.1, hι] at ih

/-- Values that pass straight through some marks follow the diagram without these marks. -/
theorem Follows.filter (h : Follows ι F E E d) (hι : Involutive ι)
    (hF : ∀ x ∈ d.marks, P x = false → F x true = ι (F x false)) :
    Follows ι F E E (d.mapWords (List.filter P)) := by
  refine ⟨fun s hs => ?_, fun w hw => ?_⟩
  · obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hs
    exact (h.1 s hs').filter hι fun x hx => hF x (mem_marks.2 (Or.inl ⟨s, hs', hx⟩))
  · obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
    exact (h.2 w hw').imp fun u hu => hu.filter hι fun x hx =>
      hF x (mem_marks.2 (Or.inr ⟨w, hw', hx⟩))

/-- Values chosen for words without common marks are those of one function. -/
theorem exists_common {β γ : Type*} [Nonempty γ] {L : List β} {f : β → List Mark}
    (hn : (L.flatMap f).Nodup) {Q : β → (Mark → γ) → Prop}
    (hQ : ∀ b M M', (∀ x ∈ f b, M x = M' x) → Q b M → Q b M') (h : ∀ b ∈ L, ∃ M, Q b M) :
    ∃ M, ∀ b ∈ L, Q b M := by
  induction L with
  | nil => exact ⟨fun _ => Classical.arbitrary γ, by simp⟩
  | cons b L ih =>
    rw [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨M, hM⟩ := h b List.mem_cons_self
    obtain ⟨M', hM'⟩ := ih hn.2.1 fun c hc => h c (List.mem_cons_of_mem _ hc)
    refine ⟨fun x => if x ∈ f b then M x else M' x, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hQ _ M _ (fun x hx => (if_pos hx).symm) hM
    · exact hQ _ M' _ (fun x hx =>
        (if_neg fun h => hn.2.2 x h x (List.mem_flatMap.2 ⟨c, hc, hx⟩) rfl).symm)
        (hM' c hc)

/-- The values `F` on the marks that are kept and, at the others, values `M` that pass straight
through. -/
def through (ι : α → α) (P : Mark → Bool) (F : Mark → Bool → α) (M : Mark → α) (x : Mark)
    (i : Bool) : α :=
  if P x then F x i else if i then ι (M x) else M x

theorem Runs.exists_through (hι : Involutive ι) (hn : w.Nodup) (h : Runs ι F u (w.filter P) v) :
    ∃ M, Runs ι (through ι P F M) u w v := by
  induction w generalizing u with
  | nil => exact ⟨fun _ => u, h⟩
  | cons x t ih =>
    rw [List.nodup_cons] at hn
    cases hx : P x with
    | true =>
      rw [List.filter_cons_of_pos hx] at h
      obtain ⟨M, hM⟩ := ih hn.2 h.2
      exact ⟨M, by simpa [through, hx] using h.1, by simpa [through, hx] using hM⟩
    | false =>
      rw [List.filter_cons_of_neg (by simp [hx])] at h
      obtain ⟨M, hM⟩ := ih hn.2 h
      refine ⟨update M x (ι u), by simp [through, hx], ?_⟩
      rw [show through ι P F (update M x (ι u)) x true = u by simp [through, hx, hι u]]
      refine (runs_congr fun y hy => ?_).1 hM
      have hyx : y ≠ x := fun e => hn.1 (e ▸ hy)
      funext i
      simp [through, hyx]

/-- Values that follow a diagram without some marks extend to values that follow the diagram and
pass straight through these marks. -/
theorem Follows.exists_of_filter [Nonempty α] (hι : Involutive ι) (hn : d.marks.Nodup)
    (h : Follows ι F E E (d.mapWords (List.filter P))) :
    ∃ F', Follows ι F' E E d ∧ ∀ x, if P x then F' x = F x else F' x true = ι (F' x false) := by
  let L : List (Strand ⊕ List Mark) := d.strands.map Sum.inl ++ d.loops.map Sum.inr
  let f : Strand ⊕ List Mark → List Mark := Sum.elim (fun s => s.2.1) id
  let Q : Strand ⊕ List Mark → (Mark → α) → Prop := Sum.elim
    (fun s M => Runs ι (through ι P F M) (E s.1) s.2.1 (E s.2.2))
    fun w M => ∃ u, Runs ι (through ι P F M) u w (ι u)
  have hL : L.flatMap f = d.marks := by
    simp [L, f, marks, words, List.flatMap_def]
  have hcongr : ∀ {M M' : Mark → α} {w : List Mark}, (∀ x ∈ w, M x = M' x) → ∀ x ∈ w,
      through ι P F M x = through ι P F M' x := fun h x hx => by
    funext i
    simp [through, h x hx]
  have hwn : ∀ w ∈ d.words, w.Nodup := fun w hw => (List.sublist_flatten_of_mem hw).nodup hn
  obtain ⟨M, hM⟩ := exists_common (L := L) (f := f) (hL ▸ hn) (Q := Q)
    (fun b M M' hMM => by
      rcases b with s | w
      · exact (runs_congr (hcongr hMM)).1
      · exact fun ⟨u, hu⟩ => ⟨u, (runs_congr (hcongr hMM)).1 hu⟩)
    (fun b hb => by
      rcases List.mem_append.1 hb with hb | hb <;> obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
      · exact (h.1 _ (List.mem_map_of_mem hs)).exists_through hι
          (hwn _ (List.mem_append_left _ (List.mem_map_of_mem hs)))
      · obtain ⟨u, hu⟩ := h.2 _ (List.mem_map_of_mem hs)
        exact (hu.exists_through hι (hwn _ (List.mem_append_right _ hs))).imp fun M hM => ⟨u, hM⟩)
  refine ⟨through ι P F M, ⟨fun s hs => hM _ (List.mem_append_left _ (List.mem_map_of_mem hs)),
    fun w hw => hM _ (List.mem_append_right _ (List.mem_map_of_mem hw))⟩, fun x => ?_⟩
  split_ifs with hx
  · funext i
    simp [through, hx]
  · simp [through, hx]

theorem follows_kept : Follows ι G E E (d.kept S) ↔
    Follows ι (fun x => G (x.map (rank S))) E E (d.mapWords (List.filter (Mark.within S))) := by
  rw [← follows_mapMarks (f := Mark.map (rank S))]
  simp only [Follows, strands_kept, loops_kept, mapMarks, mapWords, setStrands, setLoops,
    strands_mk, loops_mk, List.forall_mem_map, Mark.keep]

/-- Values that pass straight through some crossings follow the diagram without these crossings. -/
theorem Follows.kept (h : Follows ι F E E d) (hι : Involutive ι)
    (hF : ∀ x ∈ d.marks, if Mark.within S x then G (x.map (rank S)) = F x
      else F x true = ι (F x false)) :
    Follows ι G E E (d.kept S) := by
  rw [follows_kept]
  refine (follows_congr (fun x hx => ?_) (fun _ _ => rfl) fun _ _ => rfl).2
    (h.filter (P := Mark.within S) hι fun x hx hP => ?_)
  · have := List.mem_filter.1 (marks_filterWords _ d ▸ hx)
    simpa [this.2] using hF x this.1
  · have := hF x hx
    rwa [if_neg (by simp [hP])] at this

/-- Values that follow a diagram without some crossings extend to values that follow the diagram and
pass straight through these crossings. -/
theorem Follows.exists_of_kept [Nonempty α] (hι : Involutive ι) (hn : d.marks.Nodup)
    (h : Follows ι G E E (d.kept S)) : ∃ F, Follows ι F E E d ∧ ∀ x,
      if Mark.within S x then F x = G (x.map (rank S)) else F x true = ι (F x false) :=
  (follows_kept.1 h).exists_of_filter hι hn

end WFoamB.SKTG
