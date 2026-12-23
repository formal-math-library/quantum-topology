import Canon.Lemmas.WFoam.Symbol.Kept
import Canon.Lemmas.WFoam.WenCancel

/-!
# Cancelling all pairs of neighbouring wens

`WFoamB.cancelWens` removes pairs of neighbouring wens from a word until none is left; the
result does not depend on the order of the removals. By the relation W² a valid foam diagram is
congruent to the diagram with all pairs cancelled, so two diagrams whose words agree after the
cancellation are congruent (`WFoamB.cong_of_cancelWens_eq`). This is what makes the relation W²
compatible with keeping some of the crossings (`WFoamB.cancelWens_keep_dropWens`).
-/

namespace WFoamB

open Diagram

/-- Put a mark before a word in which no two wens are neighbours, cancelling a new pair. -/
def consCancel (a : Mark) (l : List Mark) : List Mark :=
  if a = Mark.wen ∧ l.head? = some Mark.wen then l.tail else a :: l

/-- Remove pairs of neighbouring wens until none is left. -/
def cancelWens (w : List Mark) : List Mark :=
  w.foldr consCancel []

/-- No two wens are neighbours after the cancellation. -/
theorem not_infix_cancelWens : ∀ w : List Mark, ¬ [Mark.wen, Mark.wen] <:+: cancelWens w
  | [] => by simp [cancelWens]
  | a :: t => by
    have ih := not_infix_cancelWens t
    change ¬ [Mark.wen, Mark.wen] <:+: consCancel a (cancelWens t)
    unfold consCancel
    split_ifs with h
    · exact fun h' => ih (h'.trans (List.tail_suffix _).isInfix)
    · intro h'
      rcases List.infix_cons_iff.1 h' with h2 | h2
      · obtain ⟨r, hr⟩ := h2
        rw [List.cons_append, List.cons.injEq] at hr
        exact h ⟨hr.1.symm, by rw [← hr.2]; rfl⟩
      · exact ih h2

/-- A pair of wens at the head is cancelled. -/
theorem cancelWens_pair (t : List Mark) :
    cancelWens (Mark.wen :: Mark.wen :: t) = cancelWens t := by
  change consCancel Mark.wen (consCancel Mark.wen (cancelWens t)) = cancelWens t
  have hno := not_infix_cancelWens t
  generalize cancelWens t = A at hno ⊢
  rcases A with _ | ⟨a, A⟩
  · rfl
  by_cases ha : a = Mark.wen
  · subst ha
    have h1 : consCancel Mark.wen (Mark.wen :: A) = A := if_pos ⟨rfl, rfl⟩
    rw [h1]
    refine if_neg fun h => hno ?_
    rcases A with _ | ⟨b, A⟩
    · cases h.2
    · rw [show b = Mark.wen from Option.some.inj h.2]
      exact ⟨[], A, rfl⟩
  · have h1 : consCancel Mark.wen (a :: A) = Mark.wen :: a :: A :=
      if_neg fun h => ha (Option.some.inj h.2)
    rw [h1]
    exact if_pos ⟨rfl, rfl⟩

/-- Removing the first pair does not change the cancelled word, also after some chords are
dropped. -/
theorem cancelWens_keep_dropWens (S : Finset ℕ) : ∀ w : List Mark,
    cancelWens (Mark.keep S (dropWens w)) = cancelWens (Mark.keep S w)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    unfold dropWens
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [Mark.keep_cons_of_within (Mark.within_wen S),
        Mark.keep_cons_of_within (Mark.within_wen S)]
      exact (cancelWens_pair _).symm
    · have ih := cancelWens_keep_dropWens S (b :: t)
      by_cases ha : Mark.within S a = true
      · rw [Mark.keep_cons_of_within ha, Mark.keep_cons_of_within ha]
        exact congrArg (consCancel _) ih
      · rw [Mark.keep_cons_of_not_within (Bool.eq_false_iff.2 ha),
          Mark.keep_cons_of_not_within (Bool.eq_false_iff.2 ha)]
        exact ih

/-- A word without two neighbouring wens stays as it is. -/
theorem cancelWens_of_not_infix :
    ∀ w : List Mark, ¬ [Mark.wen, Mark.wen] <:+: w → cancelWens w = w
  | [], _ => rfl
  | a :: t, h => by
    have ih := cancelWens_of_not_infix t fun h' => h (List.infix_cons_iff.2 (Or.inr h'))
    change consCancel a (cancelWens t) = a :: t
    rw [ih]
    refine if_neg fun h' => h ?_
    obtain ⟨rfl, h2⟩ := h'
    rcases t with _ | ⟨b, t⟩
    · cases h2
    · rw [show b = Mark.wen from Option.some.inj h2]
      exact ⟨[], t, rfl⟩

/-- Removing the first pair does not change the cancelled word. -/
theorem cancelWens_dropWens : ∀ w : List Mark, cancelWens (dropWens w) = cancelWens w
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    unfold dropWens
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact (cancelWens_pair t).symm
    · exact congrArg (consCancel a) (cancelWens_dropWens (b :: t))

/-- Words of wens alone are cancelled down to their parity. -/
theorem cancelWens_replicate : ∀ k : ℕ,
    cancelWens (List.replicate k Mark.wen) = List.replicate (k % 2) Mark.wen
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    rw [List.replicate_succ, List.replicate_succ, cancelWens_pair, cancelWens_replicate k,
      Nat.add_mod_right]

/-- Cancelling keeps the passages of a word. -/
theorem filter_cancelWens : ∀ w : List Mark,
    (cancelWens w).filter (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen
  | [] => rfl
  | a :: t => by
    have ih := filter_cancelWens t
    change (consCancel a (cancelWens t)).filter _ = _
    unfold consCancel
    split_ifs with h
    · obtain ⟨rfl, h2⟩ := h
      obtain ⟨b, A, hA⟩ : ∃ b A, cancelWens t = b :: A :=
        List.exists_cons_of_ne_nil fun h3 => by rw [h3] at h2; cases h2
      rw [hA] at h2 ih ⊢
      obtain rfl : b = Mark.wen := Option.some.inj h2
      simpa using ih
    · rw [List.filter_cons, List.filter_cons, ih]

/-- The relation W² takes a valid foam diagram to the diagram with all pairs of neighbouring
wens cancelled. -/
theorem Diagram.reflTransGen_mapWords_cancelWens {d : Diagram Bool} (hd : d.Valid) :
    Relation.ReflTransGen WenRel d (d.mapWords cancelWens) := by
  induction hn : d.wenWeight using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    have hv : (d.mapWords dropWens).Valid := hd.mapWords fun w => .of_eq (filter_dropWens w)
    have hstep : WenRel d (d.mapWords dropWens) := ⟨hd, hv, Or.inr (Or.inl rfl)⟩
    by_cases h : ∃ w ∈ d.words, [Mark.wen, Mark.wen] <:+: w
    · have hlt : (d.mapWords dropWens).wenWeight < n := by
        subst hn
        unfold Diagram.wenWeight
        rw [words_mapWords, List.map_map]
        obtain ⟨w, hw, hinf⟩ := h
        exact List.sum_lt_sum _ _ (fun x _ => wenWeight_dropWens_le x)
          ⟨w, hw, wenWeight_dropWens_lt w hinf⟩
      refine Relation.ReflTransGen.head hstep ?_
      have h1 := ih _ hlt hv rfl
      have h2 : (d.mapWords dropWens).mapWords cancelWens = d.mapWords cancelWens := by
        simp [mapWords, setStrands, setLoops, cancelWens_dropWens, Function.comp_def]
      rwa [h2] at h1
    · have h2 : d.mapWords cancelWens = d := by
        obtain ⟨n', V, C, L, Lp, X⟩ := d
        unfold mapWords setStrands setLoops
        simp only [ends_mk, vertices_mk, caps_mk, strands_mk, chords_mk]
        change Diagram.mk n' V C (L.map fun s => (s.1, cancelWens s.2.1, s.2.2))
          (Lp.map cancelWens) X = Diagram.mk n' V C L Lp X
        congr 1
        · conv_rhs => rw [← List.map_id L]
          refine List.map_congr_left fun s hs => ?_
          rw [cancelWens_of_not_infix _ fun h' => h ⟨s.2.1,
            List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩), h'⟩]
          rfl
        · conv_rhs => rw [← List.map_id Lp]
          exact List.map_congr_left fun w hw =>
            cancelWens_of_not_infix _ fun h' => h ⟨w, List.mem_append_right _ hw, h'⟩
      rw [h2]

/-- A valid foam diagram is joined by relations W² to the diagram with all pairs of neighbouring
wens cancelled. -/
theorem Diagram.eqvGen_mapWords_cancelWens {d : Diagram Bool} (hd : d.Valid) :
    Relation.EqvGen WenRel d (d.mapWords cancelWens) :=
  Relation.EqvGen.reflTransGen_le_eqvGen WenRel _ _
    (reflTransGen_mapWords_cancelWens hd)

/-- Valid foam diagrams that agree after the cancellation of all pairs of neighbouring wens are
joined by relations W². -/
theorem Diagram.eqvGen_of_cancelWens_eq {d d' : Diagram Bool} (hd : d.Valid) (hd' : d'.Valid)
    (h : d.mapWords cancelWens = d'.mapWords cancelWens) : Relation.EqvGen WenRel d d' :=
  .trans _ _ _ (eqvGen_mapWords_cancelWens hd)
    (h ▸ .symm _ _ (eqvGen_mapWords_cancelWens hd'))

/-- A valid foam diagram is congruent to the diagram with all pairs of neighbouring wens
cancelled. -/
theorem cong_mapWords_cancelWens {κ : Type} {u : κ → Diagram Bool → Diagram Bool}
    {d : Diagram Bool} (hd : d.Valid) : Cong WRel u d (d.mapWords cancelWens) :=
  Cong.of_eqvGen <| Relation.EqvGen.mono (fun _ _ h => WenRel.wRel h) _ _
    (eqvGen_mapWords_cancelWens hd)

/-- Valid foam diagrams that agree after the cancellation of all pairs of neighbouring wens
are congruent. -/
theorem cong_of_cancelWens_eq {κ : Type} {u : κ → Diagram Bool → Diagram Bool}
    {d d' : Diagram Bool} (hd : d.Valid) (hd' : d'.Valid)
    (h : d.mapWords cancelWens = d'.mapWords cancelWens) : Cong WRel u d d' :=
  Cong.trans _ _ (cong_mapWords_cancelWens hd)
    (h.symm ▸ Cong.symm _ _ (cong_mapWords_cancelWens hd'))

/-- The relation W² is compatible with keeping some of the crossings. -/
theorem cong_kept_mapWords_dropWens {κ : Type} {u : κ → Diagram Bool → Diagram Bool}
    {d : Diagram Bool} (hd : d.Valid) (S : Finset ℕ) :
    Cong WRel u (d.kept S) ((d.mapWords dropWens).kept S) := by
  refine cong_of_cancelWens_eq (hd.kept S)
    ((hd.mapWords fun w => .of_eq (filter_dropWens w)).kept S) ?_
  unfold Diagram.kept reword mapWords setStrands setLoops
  simp [cancelWens_keep_dropWens, Function.comp_def]

end WFoamB
