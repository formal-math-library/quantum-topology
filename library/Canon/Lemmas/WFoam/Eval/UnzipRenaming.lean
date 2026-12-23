import Canon.Lemmas.WFoam.Symbol.Kept
import Canon.Lemmas.WFoam.ArrowOperationSame

/-!
# Renamed crossings give recoded diagrams

A bijection between the numbers of the crossings of a valid diagram is a composite of exchanges
of two numbers, so the diagram with its crossings so renamed is reached by renumberings. Hence
two diagrams that differ by an injective renaming of the crossings that have a mark, with the
same signs, have recoded compactifications.

## Main definitions

* `WFoamB.Diagram.Recode`: reached by equalities of diagrams on a skeleton and renumberings.

## Main results

* `WFoamB.Diagram.Recode.rename`, `WFoamB.Diagram.Recode.compact_rename`.
-/

namespace WFoamB

namespace Diagram

/-- The valid diagram `d'` is reached from the valid diagram `d` by equalities of diagrams on
a skeleton and renumberings of the crossings. -/
def Recode : Diagram Bool → Diagram Bool → Prop :=
  Relation.ReflTransGen fun a b => a.Valid ∧ b.Valid ∧ (Same a b ∨ Renumber a b)

/-- A diagram equal to a valid one on the skeleton is a recoding of it. -/
theorem Recode.of_same {d d' : Diagram Bool} (hd : d.Valid) (hd' : d'.Valid) (h : Same d d') :
    Recode d d' :=
  Relation.ReflTransGen.single ⟨hd, hd', Or.inl h⟩

/-- A renaming that fixes the numbers of the chords changes nothing. -/
theorem mapMarks_eq_self {σ : Type} {d : Diagram σ} (hd : d.Valid) {f : ℕ → ℕ}
    (hf : ∀ i < d.chords.length, f i = i) : d.mapMarks (Mark.map f) = d := by
  have hid : ∀ x ∈ d.marks, Mark.map f x = x := by
    intro x hx
    rcases x with (a | a) | u
    · exact congrArg Mark.over (hf a (hd.chord_lt hx rfl))
    · exact congrArg Mark.under (hf a (hd.chord_lt hx rfl))
    · rfl
  unfold mapMarks setStrands setLoops
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, chords_mk]
  have e1 : (d.strands.map fun s => (s.1, s.2.1.map (Mark.map f), s.2.2)) = d.strands := by
    conv_rhs => rw [← List.map_id d.strands]
    refine List.map_congr_left fun s hs => ?_
    have : s.2.1.map (Mark.map f) = s.2.1 := by
      conv_rhs => rw [← List.map_id s.2.1]
      exact List.map_congr_left fun x hx => hid x (mem_marks.2 (Or.inl ⟨s, hs, hx⟩))
    rw [this]
    rfl
  have e2 : (d.loops.map fun w => w.map (Mark.map f)) = d.loops := by
    conv_rhs => rw [← List.map_id d.loops]
    refine List.map_congr_left fun w hw => ?_
    conv_rhs => rw [id_eq, ← List.map_id w]
    exact List.map_congr_left fun x hx => hid x (mem_marks.2 (Or.inr ⟨w, hw, hx⟩))
  rw [e1, e2]
  rfl

/-- Renaming the chords of a valid diagram by a bijection of their numbers keeps it valid. -/
theorem valid_rename {σ : Type} {d : Diagram σ} (hd : d.Valid) {f : ℕ → ℕ}
    (hlt : ∀ i < d.chords.length, f i < d.chords.length)
    (hinj : ∀ i < d.chords.length, ∀ j < d.chords.length, f i = f j → i = j) {cs : List σ}
    (hcs : cs.length = d.chords.length) : ((d.mapMarks (Mark.map f)).setChords cs).Valid := by
  refine ⟨?_, ?_⟩
  · refine (List.Perm.of_eq ?_).trans hd.1
    change (d.strands.map fun s => (s.1, s.2.1.map (Mark.map f), s.2.2)).flatMap
      (fun s => [s.1, s.2.2]) = d.strands.flatMap fun s => [s.1, s.2.2]
    rw [List.flatMap_map]
  · have hm : ((d.mapMarks (Mark.map f)).setChords cs).marks = d.marks.map (Mark.map f) := by
      unfold marks words mapMarks setStrands setLoops setChords
      simp only [strands_mk, loops_mk, List.map_map, List.map_flatten, List.map_append]
      rfl
    rw [hm, List.filter_map]
    have hw : (fun x : Mark => decide (x ≠ Mark.wen)) ∘ Mark.map f =
        fun x => decide (x ≠ Mark.wen) := funext fun x => by
      rcases x with (a | a) | u <;> rfl
    rw [hw]
    refine (hd.2.map _).trans ?_
    change List.Perm _ ((List.range cs.length).flatMap fun c => [Mark.over c, Mark.under c])
    rw [hcs, List.map_flatMap]
    have hp : ((List.range d.chords.length).map f).Perm (List.range d.chords.length) :=
      (List.perm_ext_iff_of_nodup (List.nodup_range.map_on fun i hi j hj =>
        hinj i (List.mem_range.1 hi) j (List.mem_range.1 hj)) List.nodup_range).2 fun x => by
        rw [List.mem_map, List.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hlt i (List.mem_range.1 hi)
        · intro hx
          have := Finset.surjOn_of_injOn_of_card_le (s := Finset.range d.chords.length)
            (t := Finset.range d.chords.length) f
            (fun i hi => Finset.mem_range.2 (hlt i (Finset.mem_range.1 hi)))
            (fun i hi j hj => hinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)) le_rfl
            (Finset.mem_range.2 hx)
          obtain ⟨i, hi, e⟩ := this
          exact ⟨i, List.mem_range.2 (Finset.mem_range.1 hi), e⟩
    refine List.Perm.trans (List.Perm.of_eq ?_)
      (hp.flatMap_right fun c => [Mark.over c, Mark.under c])
    rw [List.flatMap_map]
    rfl

/-- A diagram with its crossings renamed by a bijection of their numbers is a recoding. -/
theorem Recode.rename {d : Diagram Bool} (hd : d.Valid) {f : ℕ → ℕ}
    (hlt : ∀ i < d.chords.length, f i < d.chords.length)
    (hinj : ∀ i < d.chords.length, ∀ j < d.chords.length, f i = f j → i = j) {cs : List Bool}
    (hcs : cs.length = d.chords.length) (hget : ∀ i < d.chords.length, cs[f i]? = d.chords[i]?) :
    Recode d ((d.mapMarks (Mark.map f)).setChords cs) := by
  obtain ⟨k, hk⟩ : ∃ k, ((Finset.range d.chords.length).filter fun i => f i ≠ i).card ≤ k :=
    ⟨_, le_rfl⟩
  induction k generalizing d f with
  | zero =>
    have hfix : ∀ i < d.chords.length, f i = i := fun i hi => by
      by_contra h
      have := Finset.card_pos.2 (⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h⟩⟩ :
        ((Finset.range d.chords.length).filter fun i => f i ≠ i).Nonempty)
      omega
    have e : cs = d.chords := List.ext_getElem? fun i => by
      by_cases hi : i < d.chords.length
      · have := hget i hi
        rwa [hfix i hi] at this
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [mapMarks_eq_self hd hfix, e]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    by_cases hall : ∀ i < d.chords.length, f i = i
    · exact ih hd hlt hinj hcs hget (le_trans (le_of_eq (Finset.card_eq_zero.2
        (Finset.filter_eq_empty_iff.2 fun i hi => not_not.2 (hall i (Finset.mem_range.1 hi)))))
        (Nat.zero_le _))
    push Not at hall
    obtain ⟨i, hi, hij⟩ := hall
    obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℕ,
        τ = fun x => if x = i then f i else if x = f i then i else x := ⟨_, rfl⟩
    have hj := hlt i hi
    have hτlt : ∀ x < d.chords.length, τ x < d.chords.length := fun x hx => by
      rw [hτ]; dsimp only; split_ifs <;> omega
    have hττ : ∀ x, τ (τ x) = x := fun x => by
      rw [hτ]; dsimp only; split_ifs <;> omega
    obtain ⟨d1, hd1⟩ : ∃ d1, d1 = d.swapChords i (f i) := ⟨_, rfl⟩
    have hcs1 : d1.chords = (List.range d.chords.length).filterMap fun x => d.chords[τ x]? := by
      rw [hd1, hτ]; rfl
    have hget1 : ∀ x < d.chords.length, d1.chords[x]? = d.chords[τ x]? := fun x hx => by
      rw [hcs1, List.filterMap_congr (g := fun y => some (d.chords.getD (τ y) true))
        fun y hy => by
          have hy' := hτlt y (List.mem_range.1 hy)
          rw [List.getD_eq_getElem _ _ hy', List.getElem?_eq_getElem hy'],
        List.filterMap_eq_map', List.getElem?_map, List.getElem?_range hx, Option.map_some,
        List.getD_eq_getElem _ _ (hτlt x hx), List.getElem?_eq_getElem (hτlt x hx)]
    have hlen1 : d1.chords.length = d.chords.length := by
      rw [hcs1, List.filterMap_congr (g := fun y => some (d.chords.getD (τ y) true))
        fun y hy => by
          have hy' := hτlt y (List.mem_range.1 hy)
          rw [List.getD_eq_getElem _ _ hy', List.getElem?_eq_getElem hy'],
        List.filterMap_eq_map', List.length_map, List.length_range]
    have e1 : d1 = (d.mapMarks (Mark.map τ)).setChords d1.chords := by
      rw [hd1, hτ]; rfl
    have hv1 : d1.Valid := by
      rw [e1]
      exact valid_rename hd hτlt (fun a _ b _ h => by rw [← hττ a, h, hττ b]) hlen1
    have hstep : Recode d d1 := Relation.ReflTransGen.single ⟨hd, hv1, Or.inr
      ⟨i, List.mem_range.2 hi, f i, List.mem_range.2 hj, hd1⟩⟩
    have e2 : (d1.mapMarks (Mark.map (f ∘ τ))).setChords cs =
        (d.mapMarks (Mark.map f)).setChords cs := by
      rw [e1]
      have : ∀ (e : Diagram Bool) (g : Mark → Mark) (l l' : List Bool),
          ((e.setChords l).mapMarks g).setChords l' = (e.mapMarks g).setChords l' :=
        fun _ _ _ _ => rfl
      rw [this, mapMarks_mapMarks]
      refine congrArg (fun g => (d.mapMarks g).setChords cs) (funext fun x => ?_)
      change Mark.map (f ∘ τ) (Mark.map τ x) = _
      rw [Mark.map_map_eq]
      exact congrArg (fun g => Mark.map g x) (funext fun y => congrArg f (hττ y))
    refine e2 ▸ hstep.trans (ih hv1 (f := f ∘ τ) ?_ ?_ ?_ ?_ ?_)
    · rw [hlen1]; exact fun x hx => hlt _ (hτlt x hx)
    · rw [hlen1]
      intro a ha b hb h
      rw [← hττ a, hinj _ (hτlt a ha) _ (hτlt b hb) h, hττ b]
    · rw [hlen1]; exact hcs
    · rw [hlen1]
      intro x hx
      rw [hget1 x hx]
      exact hget _ (hτlt x hx)
    · have hsub : ((Finset.range d1.chords.length).filter fun x => (f ∘ τ) x ≠ x) ⊆
          ((Finset.range d.chords.length).filter fun x => f x ≠ x).erase (f i) := by
        intro x hx
        rw [Finset.mem_filter, Finset.mem_range, hlen1] at hx
        obtain ⟨hx1, hx2⟩ := hx
        rw [Function.comp_apply, hτ] at hx2
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
        by_cases h1 : x = i
        · exact ⟨by omega, hx1, h1 ▸ hij⟩
        · by_cases h2 : x = f i
          · exact absurd (by simp [h2, hij]) hx2
          · exact ⟨h2, hx1, by simpa [h1, h2] using hx2⟩
      refine Nat.le_of_lt_succ (lt_of_le_of_lt (Finset.card_le_card hsub) ?_)
      refine lt_of_lt_of_le (Finset.card_erase_lt_of_mem (Finset.mem_filter.2
        ⟨Finset.mem_range.2 hj, fun h => hij (hinj _ hj i hi h)⟩)) hk

/-- An injective renaming of the crossings with a mark gives a recoded compactification. -/
theorem Recode.compact_rename {X : Diagram Bool} {ρ : ℕ → ℕ} {cs : List Bool}
    (hX : ∀ x ∈ X.marks, ∀ c, x.chord = some c → c < X.chords.length)
    (hρ : ∀ c < X.chords.length, ρ c < cs.length)
    (hinj : ∀ a < X.chords.length, ∀ b < X.chords.length, ρ a = ρ b → a = b)
    (hget : ∀ c < X.chords.length, cs[ρ c]? = X.chords[c]?) (hv : (compact X).Valid) :
    Recode (compact X) (compact ((X.mapMarks (Mark.map ρ)).setChords cs)) := by
  set Y := (X.mapMarks (Mark.map ρ)).setChords cs with hY
  have hYm : Y.marks = X.marks.map (Mark.map ρ) := by
    unfold Y marks words mapMarks setStrands setLoops setChords
    simp only [strands_mk, loops_mk, List.map_map, List.map_flatten, List.map_append]
    rfl
  have hYc : ∀ x ∈ Y.marks, ∀ c, x.chord = some c → c < Y.chords.length := by
    intro x hx c hc
    rw [hYm, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rcases y with (a | a) | u <;> cases hc <;> exact hρ a (hX _ hy a rfl)
  set U := X.usedChords with hU
  have hUlt : ∀ c ∈ U, c < X.chords.length := fun c hc => (mem_usedChords.1 hc).1
  have hinjU : Set.InjOn ρ ↑U := fun a ha b hb => hinj a (hUlt a ha) b (hUlt b hb)
  have hUY : Y.usedChords = U.image ρ := by
    ext c
    rw [Finset.mem_image, mem_usedChords]
    constructor
    · rintro ⟨-, h | h⟩ <;>
      · rw [hYm, List.mem_map] at h
        obtain ⟨y, hy, e⟩ := h
        rcases y with (a | a) | u <;> cases e
        exact ⟨a, mem_usedChords.2 ⟨hX _ hy a rfl, by tauto⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨h1, h2⟩ := mem_usedChords.1 ha
      refine ⟨hρ a h1, h2.imp ?_ ?_⟩ <;> intro h <;> rw [hYm] <;>
        exact List.mem_map.2 ⟨_, h, rfl⟩
  rw [compact_eq_kept hX, compact_eq_kept hYc, ← hU, hUY]
  set f : ℕ → ℕ := fun r => rank (U.image ρ) (ρ (Function.invFunOn (rank U) ↑U r)) with hf
  have hfr : ∀ c ∈ U, f (rank U c) = rank (U.image ρ) (ρ c) := fun c hc => by
    rw [hf]
    exact congrArg (fun z => rank (U.image ρ) (ρ z))
      ((rank_injOn U).leftInvOn_invFunOn (Finset.mem_coe.2 hc))
  have hm : (X.kept U).chords.length = U.card := by
    rw [chords_kept, length_keptAttrs, rank_eq_card hUlt]
  have hsurj : ∀ r < U.card, ∃ c ∈ U, rank U c = r := fun r hr => by
    rw [← Finset.mem_range, ← image_rank_eq_range] at hr
    exact Finset.mem_image.1 hr
  have hlenY : (keptAttrs (U.image ρ) cs).length = U.card := by
    rw [length_keptAttrs, rank_eq_card fun k hk => ?_, Finset.card_image_of_injOn hinjU]
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hk
    exact hρ a (hUlt a ha)
  have e : Y.kept (U.image ρ) =
      ((X.kept U).mapMarks (Mark.map f)).setChords (keptAttrs (U.image ρ) cs) := by
    have key : ∀ w : List Mark, (∀ x ∈ w, x ∈ X.marks) →
        Mark.keep (U.image ρ) (w.map (Mark.map ρ)) = (Mark.keep U w).map (Mark.map f) := by
      intro w hw
      have hin : ∀ x ∈ w, Mark.within U x = true := by
        intro x hx
        rcases x with (a | a) | u
        · exact decide_eq_true (mem_usedChords.2 ⟨hX _ (hw _ hx) a rfl, Or.inl (hw _ hx)⟩)
        · exact decide_eq_true (mem_usedChords.2 ⟨hX _ (hw _ hx) a rfl, Or.inr (hw _ hx)⟩)
        · rfl
      have hin' : ∀ x ∈ w.map (Mark.map ρ), Mark.within (U.image ρ) x = true := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := hin y hy
        rcases y with (a | a) | u
        · exact decide_eq_true (Finset.mem_image_of_mem ρ (of_decide_eq_true this))
        · exact decide_eq_true (Finset.mem_image_of_mem ρ (of_decide_eq_true this))
        · rfl
      unfold Mark.keep
      rw [List.filter_eq_self.2 hin, List.filter_eq_self.2 hin', List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      have := hin x hx
      rcases x with (a | a) | u
      · exact congrArg Mark.over (hfr a (of_decide_eq_true this)).symm
      · exact congrArg Mark.under (hfr a (of_decide_eq_true this)).symm
      · rfl
    unfold Y kept reword mapMarks setStrands setLoops setChords
    simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_map]
    congr 1
    · exact List.map_congr_left fun s hs => congrArg (fun w => (s.1, w, s.2.2))
        (key _ fun x hx => mem_marks.2 (Or.inl ⟨s, hs, hx⟩))
    · exact List.map_congr_left fun w hw => key w fun x hx => mem_marks.2 (Or.inr ⟨w, hw, hx⟩)
  rw [e]
  refine Recode.rename (compact_eq_kept hX ▸ hv) ?_ ?_ ?_ ?_ <;> rw [hm]
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := hsurj r hr
    rw [hfr c hc, ← Finset.card_image_of_injOn hinjU, ← Finset.mem_range, ← image_rank_eq_range]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem ρ hc)
  · intro a ha b hb h
    obtain ⟨p, hp, rfl⟩ := hsurj a ha
    obtain ⟨q, hq, rfl⟩ := hsurj b hb
    rw [hfr p hp, hfr q hq] at h
    rw [hinjU hp hq (rank_injOn _ (Finset.mem_coe.2 (Finset.mem_image_of_mem ρ hp))
      (Finset.mem_coe.2 (Finset.mem_image_of_mem ρ hq)) h)]
  · exact hlenY
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := hsurj r hr
    rw [hfr c hc, chords_kept, getElem?_keptAttrs (Finset.mem_image_of_mem ρ hc)
      (hρ c (hUlt c hc)), getElem?_keptAttrs hc (hUlt c hc)]
    exact hget c (hUlt c hc)

end Diagram

end WFoamB
