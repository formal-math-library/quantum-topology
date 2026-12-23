import Canon.Lemmas.StatementNotions.WFoam.FoamMap.Planar
import Canon.Lemmas.WFoam.SKTG.Isotopy.Moves

/-!
# A piece laid across a plane diagram

A diagram `D` has a gap, marked by a wen, in one of its edges. A piece that crosses other pieces of
`D`, all over or all under, fills the gap.

## Main definitions

* `WFoamB.SKTG.weave`: marks put on the pieces of a diagram and into its gap.

## Main results

* `WFoamB.SKTG.relisted_weave`: only the marks on every piece matter, not the end of the piece near
  which they are put.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {s : ℕ → Bool} {κ : ℕ} {D : Diagram Bool} {I I' : Port → List Mark} {w : List Mark}
  {x y : Mark}

/-- What is put in place of a mark: the word `w` in place of a wen, and nothing in place of the two
marks with the name `κ`. -/
def core (κ : ℕ) (w : List Mark) (z : Mark) : List Mark :=
  if z = Mark.wen then w else if z.chord = some κ then [] else [z]

theorem core_of_ne {κ : ℕ} {w : List Mark} {z : Mark} (h : z ≠ Mark.wen) (hκ : z.chord ≠ some κ) :
    core κ w z = [z] := by
  rw [core, if_neg h, if_neg hκ]

/-- The diagram `D` with the marks `I q` next to every place `q`, the nearest first, with the word
`w` in place of the wen and without the marks with the name `κ`, which only serve to name places. -/
def weave (κ : ℕ) (I : Port → List Mark) (w : List Mark) (D : Diagram Bool) : Diagram Bool :=
  D.dress (fun z => (I (Sum.inl (z, false))).reverse ++ core κ w z ++ I (Sum.inl (z, true)))
    (fun ε => I (Sum.inr ε)) D.chords

/-- The marks on a piece may be put next to either end of it. -/
theorem relisted_weave
    (h : ∀ l ∈ links D, I l.1 ++ (I l.2).reverse = I' l.1 ++ (I' l.2).reverse) :
    Relisted (weave κ I w D) (weave κ I' w D) := by
  set F : (Port → List Mark) → Mark → List Mark := fun I z =>
    (I (Sum.inl (z, false))).reverse ++ core κ w z ++ I (Sum.inl (z, true))
  have key : ∀ (t : List Mark) (a b : Port), (∀ l ∈ wordLinks a t b,
      I l.1 ++ (I l.2).reverse = I' l.1 ++ (I' l.2).reverse) →
      I a ++ t.flatMap (F I) ++ (I b).reverse = I' a ++ t.flatMap (F I') ++ (I' b).reverse := by
    intro t
    induction t with
    | nil => intro a b h; simpa using h (a, b) (by simp [wordLinks])
    | cons x t ih =>
      intro a b h
      have h1 := h (a, Sum.inl (x, false)) (by simp [wordLinks])
      have h2 := ih (Sum.inl (x, true)) b fun l hl => h l (by simp [wordLinks, hl])
      dsimp only at h1
      have e : ∀ I : Port → List Mark, I a ++ (x :: t).flatMap (F I) ++ (I b).reverse =
          (I a ++ (I (Sum.inl (x, false))).reverse) ++ core κ w x ++
            (I (Sum.inl (x, true)) ++ t.flatMap (F I) ++ (I b).reverse) := fun I => by
        simp [F, List.append_assoc]
      rw [e, e, h1, h2]
  rw [ChordRel.relisted_iff]
  refine ⟨rfl, rfl, rfl, rfl, List.Perm.of_eq ?_, ?_⟩
  · refine List.map_congr_left fun t ht => ?_
    rw [key t.2.1 (Sum.inr t.1) (Sum.inr t.2.2) fun l hl => h l
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, hl⟩))]
  · show (D.loops.map _).map _ = (D.loops.map _).map _
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun t ht => Cycle.coe_eq_coe.2 ?_
    rcases t with - | ⟨x, t⟩
    · exact List.IsRotated.refl _
    · have h1 := key t (Sum.inl (x, true)) (Sum.inl (x, false)) fun l hl => h l
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, ht, hl⟩))
      have e : ∀ I : Port → List Mark, (x :: t).flatMap (F I) ~r
          core κ w x ++
            (I (Sum.inl (x, true)) ++ t.flatMap (F I) ++ (I (Sum.inl (x, false))).reverse) :=
              fun I => by
        have := List.isRotated_append (l := (I (Sum.inl (x, false))).reverse)
          (l' := core κ w x ++ (I (Sum.inl (x, true)) ++ t.flatMap (F I)))
        simpa [F, List.append_assoc] using this
      exact (e I').trans (h1 ▸ (e I).symm)

/-- The pieces of a diagram join the ends of its edges and the sides of its marks, each once. -/
theorem links_places_perm {σ : Type} (d : Diagram σ) :
    ((links d).flatMap fun l => [l.1, l.2]).Perm (d.strandEnds.map Sum.inr ++
      d.marks.flatMap fun x => [Sum.inl (x, false), Sum.inl (x, true)]) := by
  let g : Mark → List Port := fun x => [Sum.inl (x, false), Sum.inl (x, true)]
  have h₁ : ((d.strands.flatMap fun s => wordLinks (Sum.inr s.1) s.2.1 (Sum.inr s.2.2)).flatMap
      fun l => [l.1, l.2]).Perm
      (d.strandEnds.map Sum.inr ++ d.strands.flatMap fun s => s.2.1.flatMap g) := by
    rw [List.flatMap_assoc, strandEnds, List.map_flatMap]
    refine (List.Perm.flatMap_left _ fun s _ => wordLinks_places_perm _ _ _).trans ?_
    exact (List.flatMap_append_perm d.strands (fun s => [Sum.inr s.1, Sum.inr s.2.2])
      (fun s => s.2.1.flatMap g)).symm
  have h₂ : ((d.loops.flatMap fun w => match w with
      | [] => []
      | x :: t => wordLinks (Sum.inl (x, true)) t (Sum.inl (x, false))).flatMap
      fun l => [l.1, l.2]).Perm (d.loops.flatMap fun w => w.flatMap g) := by
    rw [List.flatMap_assoc]
    refine List.Perm.flatMap_left _ fun w _ => ?_
    cases w with
    | nil => exact List.Perm.refl _
    | cons x t => exact (wordLinks_places_perm _ _ t).trans (List.Perm.swap ..)
  have h₃ : (d.strands.flatMap fun s => s.2.1.flatMap g) ++ d.loops.flatMap (fun w => w.flatMap g) =
      d.marks.flatMap g := by
    simp [marks, words, ← List.flatMap_id, List.flatMap_assoc, List.flatMap_map]
  unfold links
  rw [List.flatMap_append]
  refine (h₁.append h₂).trans (List.Perm.of_eq ?_)
  rw [List.append_assoc, h₃]

/-- Every end of the skeleton belongs to one edge and every mark occurs once. -/
structure IsOpen (D : Diagram Bool) : Prop where
  marks : D.marks.Nodup
  ends : D.strandEnds.Nodup

namespace IsOpen

theorem nodup (h : IsOpen D) : ((links D).flatMap fun l => [l.1, l.2]).Nodup := by
  refine (links_places_perm D).nodup_iff.2 (List.nodup_append.2
    ⟨h.ends.map Sum.inr_injective, ?_, ?_⟩)
  · refine List.nodup_flatMap.2 ⟨fun x _ => by simp, h.marks.imp fun {a b} hab => ?_⟩
    refine List.disjoint_left.2 fun p hp hp' => hab ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hp'
    rcases hp with rfl | rfl <;> rcases hp' with h | h <;> cases h <;> rfl
  · intro p hp q hq e
    obtain ⟨ε, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨x, -, hq⟩ := List.mem_flatMap.1 hq
    subst e
    simp at hq

/-- The step across a piece exchanges the two places that the piece joins, which are different. -/
theorem across (h : IsOpen D) {l : Port × Port} (hl : l ∈ links D) :
    across D l.1 = l.2 ∧ SKTG.across D l.2 = l.1 ∧ l.1 ≠ l.2 := by
  have hperm : ∀ L : List (Port × Port),
      (L.flatMap fun l => [l.1, l.2]).Perm (L.map Prod.fst ++ L.map Prod.snd) := by
    intro L
    induction L with
    | nil => exact List.Perm.refl _
    | cons a L ih => exact ((ih.cons a.2).trans List.perm_middle.symm).cons a.1
  obtain ⟨hf, hs, hfs⟩ := List.nodup_append.1 ((hperm _).nodup_iff.1 h.nodup)
  have hsame : (links D).find? (fun m => m.1 = l.1) = some l ∧
      (links D).find? (fun m => m.2 = l.2) = some l := by
    constructor
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1
        ((List.find?_isSome (p := fun m => decide (m.1 = l.1))).2 ⟨l, hl, decide_eq_true rfl⟩)
      rw [hm, List.inj_on_of_nodup_map hf (List.mem_of_find?_eq_some hm) hl
        (of_decide_eq_true (List.find?_some hm :))]
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1
        ((List.find?_isSome (p := fun m => decide (m.2 = l.2))).2 ⟨l, hl, decide_eq_true rfl⟩)
      rw [hm, List.inj_on_of_nodup_map hs (List.mem_of_find?_eq_some hm) hl
        (of_decide_eq_true (List.find?_some hm :))]
  have hnone : (links D).find? (fun m => m.1 = l.2) = none :=
    List.find?_eq_none.2 fun m hm he => hfs _ (List.mem_map_of_mem hm) _ (List.mem_map_of_mem hl)
      (of_decide_eq_true he)
  refine ⟨?_, ?_, fun e => hfs _ (List.mem_map_of_mem hl) _ (List.mem_map_of_mem hl) e⟩
  · rw [SKTG.across, hsame.1]
  · rw [SKTG.across, hnone, hsame.2]
    rfl

end IsOpen

/-- Whether the edge or the passage at a place leaves it. -/
def leaves (D : Diagram Bool) : Port → Bool
  | Sum.inl (_, i) => i
  | Sum.inr ε => (D.strandFrom ε).isSome

/-- The places of a diagram in which the edges may have free ends. -/
def IsPlace (D : Diagram Bool) (q : Port) : Prop :=
  ∃ l ∈ links D, q = l.1 ∨ q = l.2

theorem isPlace_iff {q : Port} : IsPlace D q ↔
    (∃ ε ∈ D.strandEnds, q = Sum.inr ε) ∨ ∃ x ∈ D.marks, ∃ i, q = Sum.inl (x, i) := by
  have h1 := (links_places_perm D).mem_iff (a := q)
  simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at h1
  refine h1.trans (or_congr ⟨fun ⟨ε, h, e⟩ => ⟨ε, h, e.symm⟩, fun ⟨ε, h, e⟩ => ⟨ε, h, e.symm⟩⟩
    (exists_congr fun x => and_congr_right fun _ => ?_))
  exact ⟨fun h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩, fun ⟨i, h⟩ => by cases i <;> simp [h]⟩

theorem mem_wordLinks_leaves {l : Port × Port} {a b : Port} {t : List Mark}
    (h : l ∈ wordLinks a t b) (ha : leaves D a = true) (hb : leaves D b = false) :
    leaves D l.1 = true ∧ leaves D l.2 = false := by
  induction t generalizing a with
  | nil =>
    obtain rfl : l = (a, b) := by simpa [wordLinks] using h
    exact ⟨ha, hb⟩
  | cons x t ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨ha, rfl⟩
    · exact ih h rfl

namespace IsOpen

variable {q : Port}

theorem across_across (h : IsOpen D) (q : Port) : SKTG.across D (SKTG.across D q) = q := by
  by_cases hq : IsPlace D q
  · obtain ⟨l, hl, rfl | rfl⟩ := hq
    · rw [(h.across hl).1, (h.across hl).2.1]
    · rw [(h.across hl).2.1, (h.across hl).1]
  · have hq' : ∀ l ∈ links D, ¬ q = l.1 ∧ ¬ q = l.2 := fun l hl =>
      ⟨fun e => hq ⟨l, hl, Or.inl e⟩, fun e => hq ⟨l, hl, Or.inr e⟩⟩
    have e : SKTG.across D q = q := by
      rw [SKTG.across, List.find?_eq_none.2 fun l hl e => (hq' l hl).1 (of_decide_eq_true e).symm,
        List.find?_eq_none.2 fun l hl e => (hq' l hl).2 (of_decide_eq_true e).symm]
      rfl
    rw [e, e]

theorem across_ne (h : IsOpen D) (hq : IsPlace D q) : SKTG.across D q ≠ q := by
  obtain ⟨l, hl, rfl | rfl⟩ := hq
  · exact (h.across hl).1 ▸ (h.across hl).2.2.symm
  · exact (h.across hl).2.1 ▸ (h.across hl).2.2

theorem across_injective (h : IsOpen D) : Function.Injective (SKTG.across D) :=
  Function.Involutive.injective h.across_across

theorem isPlace_across (h : IsOpen D) (hq : IsPlace D q) : IsPlace D (SKTG.across D q) := by
  obtain ⟨l, hl, rfl | rfl⟩ := hq
  · exact ⟨l, hl, Or.inr (h.across hl).1⟩
  · exact ⟨l, hl, Or.inl (h.across hl).2.1⟩

theorem leaves_link (h : IsOpen D) {l : Port × Port} (hl : l ∈ links D) :
    leaves D l.1 = true ∧ leaves D l.2 = false := by
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 hl
    refine mem_wordLinks_leaves hl ?_ ?_
    · exact List.find?_isSome.2 ⟨t, ht, by simp⟩
    · refine Bool.eq_false_iff.2 fun hs => ?_
      obtain ⟨t', ht', e⟩ := List.find?_isSome.1 hs
      have e : t'.1 = t.2.2 := by simpa using e
      obtain ⟨h1, h2⟩ := List.nodup_flatMap.1 h.ends
      by_cases htt : t' = t
      · subst htt
        exact absurd e (by simpa using h1 t' ht')
      · have : Std.Symm (Function.onFun (List.Disjoint (α := End))
          fun t : Strand => [t.1, t.2.2]) := ⟨fun _ _ h => List.Disjoint.symm h⟩
        have h3 : List.Disjoint [t'.1, t'.2.2] [t.1, t.2.2] := h2.forall ht' ht htt
        exact h3 (a := t'.1) (by simp) (by simp [e])
  · obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 hl
    rcases t with - | ⟨x, t⟩
    · simp at hl
    · exact mem_wordLinks_leaves hl rfl rfl

theorem leaves_across (h : IsOpen D) (hq : IsPlace D q) :
    leaves D (SKTG.across D q) = !leaves D q := by
  obtain ⟨l, hl, rfl | rfl⟩ := hq
  · rw [(h.across hl).1, (h.leaves_link hl).1, (h.leaves_link hl).2]
    rfl
  · rw [(h.across hl).2.1, (h.leaves_link hl).1, (h.leaves_link hl).2]
    rfl

end IsOpen

/-- The marks on the piece at the place `q`, all put next to `q`. -/
def gather (D : Diagram Bool) (q : Port) (I : Port → List Mark) (r : Port) : List Mark :=
  if r = q then I q ++ (I (across D q)).reverse else if r = across D q then [] else I r

theorem relisted_gather (h : IsOpen D) (q : Port) :
    Relisted (weave κ I w D) (weave κ (gather D q I) w D) := by
  refine relisted_weave fun l hl => ?_
  obtain ⟨h1, h2, h3⟩ := h.across hl
  by_cases e1 : l.1 = q
  · subst e1
    simp [gather, h1, h3.symm]
  by_cases e2 : l.2 = q
  · subst e2
    simp [gather, h2, h3]
  have e3 : l.1 ≠ across D q := fun e => e2 (by rw [← h1, e, h.across_across])
  have e4 : l.2 ≠ across D q := fun e => e1 (by rw [← h2, e, h.across_across])
  simp [gather, e1, e2, e3, e4]

theorem leads_gather (h : IsOpen D) (q : Port) :
    Leads s (weave κ I w D) (weave κ (gather D q I) w D) ∧
      Leads s (weave κ (gather D q I) w D) (weave κ I w D) :=
  ⟨leads_of_relisted (relisted_gather h q),
    leads_of_relisted (ChordRel.relisted_symm (relisted_gather h q))⟩

/-! ### Changing the marks -/

theorem mem_weave (h : x ∈ (weave κ I w D).marks) :
    (x ∈ D.marks ∧ x ≠ Mark.wen ∧ x.chord ≠ some κ) ∨ x ∈ w ∨ ∃ q, x ∈ I q := by
  have h := (marks_dress_perm _ _ _ _).mem_iff.1 h
  simp only [List.mem_append, List.mem_flatMap, List.mem_reverse] at h
  rcases h with ⟨z, hz, (h | h) | h⟩ | ⟨ε, -, h⟩
  · exact Or.inr (Or.inr ⟨_, h⟩)
  · unfold core at h
    split_ifs at h with hw hκ
    · exact Or.inr (Or.inl h)
    · exact absurd h List.not_mem_nil
    · obtain rfl := List.mem_singleton.1 h
      exact Or.inl ⟨hz, hw, hκ⟩
  · exact Or.inr (Or.inr ⟨_, h⟩)
  · exact Or.inr (Or.inr ⟨_, h⟩)

theorem reverse_flatMap_of_length_le {φ : Mark → List Mark} {l : List Mark}
    (h : ∀ z ∈ l, (φ z).length ≤ 1) : l.reverse.flatMap φ = (l.flatMap φ).reverse := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : (φ a).reverse = φ a := by
      have h1 := h a List.mem_cons_self
      match hha : φ a with
      | [] => rfl
      | [_] => rfl
      | _ :: _ :: _ => rw [hha] at h1; simp at h1
    rw [List.reverse_cons, List.flatMap_append, ih fun z hz => h z (List.mem_cons_of_mem _ hz),
      List.flatMap_singleton, List.flatMap_cons, List.reverse_append, ha]

theorem bindMarks_weave {φ : Mark → List Mark} (hI : ∀ q, ∀ z ∈ I q, (φ z).length ≤ 1)
    (hD : ∀ z ∈ D.marks, z ≠ Mark.wen → z.chord ≠ some κ → φ z = [z]) :
    (weave κ I w D).bindMarks φ = weave κ (fun q => (I q).flatMap φ) (w.flatMap φ) D := by
  unfold weave
  rw [bindMarks_dress _ fun ε => hI _]
  refine dress_congr _ (fun z hz => ?_) fun ε => rfl
  rw [List.flatMap_append, List.flatMap_append, reverse_flatMap_of_length_le (hI _)]
  unfold core
  split_ifs with hw hκ
  · rfl
  · rfl
  · rw [List.flatMap_singleton, hD z hz hw hκ]

theorem insertAt_weave (h : IsOpen D) (ε : End) : (weave κ I w D).insertAt ε x =
    weave κ (fun q => if q = Sum.inr ε then x :: I q else I q) w D := by
  unfold weave
  rw [insertAt_dress _ _ _ fun t ht => by simpa using (List.nodup_flatMap.1 h.ends).1 t ht]
  refine dress_congr _ (fun z hz => by simp) fun e => by simp

/-! ### Consecutive marks -/

theorem before_weave_word (hw : Mark.wen ∈ D.marks) {u t : List Mark} (h : w = u ++ x :: y :: t) :
    Before x y (weave κ I w D) := by
  refine before_dress_mark _ _ hw (u := (I (Sum.inl (Mark.wen, false))).reverse ++ u)
    (v := t ++ I (Sum.inl (Mark.wen, true))) ?_
  simp [core, h]

/-- The mark next to a place at a crossing of `D`. -/
theorem joins_weave_mark {z : Mark} (hz : z ∈ D.marks) (hzw : z ≠ Mark.wen)
    (hzκ : z.chord ≠ some κ) {i : Bool} {t : List Mark} (h : I (Sum.inl (z, i)) = x :: t) :
    Joins i z x (weave κ I w D) := by
  cases i
  · refine Or.inl (before_dress_mark _ _ hz (u := t.reverse) (v := I (Sum.inl (z, true))) ?_)
    simp [h, core_of_ne hzw hzκ]
  · refine Or.inl (before_dress_mark _ _ hz (u := (I (Sum.inl (z, false))).reverse) (v := t) ?_)
    simp [h, core_of_ne hzw hzκ]

/-- Two consecutive marks next to a place. -/
theorem joins_weave_place {q : Port} (hq : IsPlace D q) {t : List Mark}
    (h : I q = x :: y :: t) : ∃ i, Joins i x y (weave κ I w D) := by
  rcases isPlace_iff.1 hq with ⟨ε, hε, rfl⟩ | ⟨z, hz, i, rfl⟩
  · exact (adjacent_dress_end (t := t) _ _ hε h).elim (fun h => ⟨true, Or.inl h⟩)
      fun h => ⟨false, Or.inl h⟩
  · refine ⟨i, ?_⟩
    cases i
    · refine Or.inl (before_dress_mark _ _ hz (u := t.reverse) (v := core κ w z ++
        I (Sum.inl (z, true))) ?_)
      simp [h]
    · refine Or.inl (before_dress_mark _ _ hz (u := (I (Sum.inl (z, false))).reverse ++
        core κ w z) (v := t) ?_)
      simp [h]

end WFoamB.SKTG
