/-
Values on the strands of a sliced picture.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ReadValid
import Canon.Lemmas.WFoam.SKTG.Plane.Values

/-!
# Values on the strands of a sliced picture

Values that follow the Gauss diagram of a picture are values on the strands that meet the horizontal
lines between its simple tangles: a vertical strand keeps its value, and at the crossings and the
vertices the values are those at the marks and the legs.  So values are carried over a picture from
one line to the next.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.Fits`, `FitsLayer`, `FitsRows`: values on the rows of a word fit.

## Main results

* `RefinedNotions.TrivalentIsotopy.Reads.exists_fitsRows`, `FitsRows.exists_reads`: values follow what
  is read off a word exactly when they fit the word.
* `RefinedNotions.TrivalentIsotopy.IsNumbered.follows_gauss_iff`: the same for Gauss diagrams.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered Function

variable {α : Type*} {ι : α → α} {F : Mark → Bool → α} {E E₀ E₁ : End → α} {D : Diagram Bool}
  {t : List (TangleEnd Label)} {V : List Vertex} {x y : List α} {p : ℕ}

/-! ### The ends of a row -/

theorem HasSides.nodup_sides (h : HasSides D t V) (hV : (V.map Vertex.number).Nodup) (b : Bool) :
    (sides b D).Nodup := by
  have h1 : D.strandEnds.Nodup := by
    refine h.strandEnds_perm.nodup_iff.2 (List.nodup_append.2 ⟨?_, ?_, ?_⟩)
    · exact List.nodup_range.map fun i j h => Sum.inl.inj h
    · refine List.nodup_flatMap.2 ⟨fun n _ => ?_, hV.imp fun {m n} hmn => ?_⟩
      · exact (show ([0, 1, 2] : List Leg).Nodup by decide).map fun l l' h =>
          (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
      simp only [Function.onFun, List.disjoint_left]
      intro e h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      refine hmn ?_
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h2 | h2 | h2 <;>
        exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h2))).1
    · intro e h1 e' h2
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
      obtain ⟨n, -, hn⟩ := List.mem_flatMap.1 h2
      rintro rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with hn | hn | hn <;> cases hn
  rw [List.nodup_iff_count_le_one] at h1 ⊢
  intro e
  have := h1 e
  rw [count_strandEnds] at this
  cases b
  · exact (Nat.le_add_right _ _).trans this
  · exact (Nat.le_add_left _ _).trans this

/-! ### Values at the ends of a row -/

/-- The values at the ends of a diagram, when its tangle ends have the values `u`. -/
def values (E : End → α) (u : List α) : End → α
  | End.tangle i => u.getD i (E (End.cap 0))
  | End.leg n l => E (End.leg n l)
  | End.cap c => E (End.cap c)

theorem values_append (E : End → α) (x y : List α) (i : ℕ) :
    values E (x ++ y) (End.tangle i) = if i < x.length then values E x (End.tangle i) else
      values E y (End.tangle (i - x.length)) := by
  change (x ++ y).getD i _ = if _ then x.getD i _ else y.getD (i - x.length) _
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · exact List.getD_append_right _ _ _ _ (not_lt.1 h)

theorem values_self (E : End → α) (x y : List α) (a : α) :
    values E (x ++ a :: y) (End.tangle x.length) = a := by
  rw [values_append, if_neg (lt_irrefl _), Nat.sub_self]
  rfl

theorem values_succ (E : End → α) (x y : List α) (a b : α) :
    values E (x ++ a :: b :: y) (End.tangle (x.length + 1)) = b := by
  rw [values_append, if_neg (by omega), Nat.add_sub_cancel_left]
  rfl

theorem values_swap (E : End → α) (x y : List α) (a b : α) (ε : End) :
    values E (x ++ a :: b :: y) (ε.map (Equiv.swap x.length (x.length + 1)) id id) =
      values E (x ++ b :: a :: y) ε := by
  rcases ε with i | ⟨v, l⟩ | c
  · change values E _ (End.tangle (Equiv.swap _ _ i)) = values E _ (End.tangle i)
    rcases Nat.lt_trichotomy i x.length with h | rfl | h
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), values_append, values_append,
        if_pos h, if_pos h]
    · rw [Equiv.swap_apply_left, values_succ, values_self]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
      rcases j with - | j
      · rw [Nat.add_zero, Equiv.swap_apply_right, values_succ, values_self]
      · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), values_append, values_append,
          if_neg (by omega), if_neg (by omega),
          show x.length + (j + 1) + 1 - x.length = j + 2 by omega]
        rfl
  · rfl
  · rfl

theorem values_insert (E : End → α) (x y z : List α) (ε : End) :
    values E (x ++ z ++ y) (ε.map (fun i => if i < x.length then i else i + z.length) id id) =
      values E (x ++ y) ε := by
  rcases ε with i | ⟨v, l⟩ | c
  · change values E _ (End.tangle (if _ then _ else _)) = values E _ (End.tangle i)
    rw [List.append_assoc, values_append, values_append E x y]
    by_cases h : i < x.length
    · rw [if_pos h, if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, if_neg (by omega), values_append, if_neg (by omega)]
      congr 2
      omega
  · rfl
  · rfl

theorem update_values (E : End → α) (x y : List α) (a b : α) :
    update (values E (x ++ a :: y)) (End.tangle x.length) b = values E (x ++ b :: y) := by
  funext ε
  by_cases h : ε = End.tangle x.length
  · rw [h, update_self, values_self]
  rw [update_of_ne h]
  rcases ε with i | ⟨v, l⟩ | c
  · have h : i ≠ x.length := fun e => h (congrArg End.tangle e)
    change values E _ (End.tangle i) = values E _ (End.tangle i)
    rw [values_append, values_append]
    split_ifs with h'
    · rfl
    · obtain ⟨j, hj⟩ : ∃ j, i - x.length = j + 1 := ⟨i - x.length - 1, by omega⟩
      rw [hj]
      rfl
  · rfl
  · rfl

/-- Whether values follow a reading is seen at its tangle ends and at the legs. -/
theorem HasSides.follows_iff (h : HasSides D t V)
    (h₀ : ∀ i < t.length, E₀ (End.tangle i) = E₁ (End.tangle i))
    (h₁ : ∀ n l, E₀ (End.leg n l) = E₁ (End.leg n l)) :
    Follows ι F E₀ E₀ D ↔ Follows ι F E₁ E₁ D := by
  have key : ∀ b, ∀ ε ∈ sides b D, E₀ ε = E₁ ε := fun b ε hε => by
    rcases List.mem_append.1 ((h.perm b).mem_iff.1 hε) with h' | h'
    · obtain ⟨⟨a, i⟩, ha, h'⟩ := List.mem_filterMap.1 h'
      split_ifs at h'
      rw [← Option.some.inj h']
      exact h₀ i (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 ha)).1
    · obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 h'
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hv
      exact h₁ _ _
  exact follows_congr (fun _ _ => rfl) (key false) (key true)

/-! ### Values on one simple tangle -/

theorem follows_mapEnds {f : End → End} : Follows ι F E₀ E₁ (D.mapEnds f) ↔
    Follows ι F (fun e => E₀ (f e)) (fun e => E₁ (f e)) D :=
  and_congr (List.forall_mem_map (l := D.strands)) Iff.rfl

theorem runs_concat (hι : Involutive ι) {w : List Mark} {m : Mark} {u v : α} :
    Runs ι F u (w ++ [m]) v ↔ v = ι (F m true) ∧ Runs ι F u w (F m false) := by
  rw [runs_append hι]
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    rw [hι] at h2
    exact ⟨h3, h2 ▸ h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, (hι _).symm, h1⟩

/-- Values follow a diagram with a further mark next to the end `ε`, at which an edge stops when
`up` holds and starts otherwise. -/
theorem follows_insertAt (hι : Involutive ι) {ε : End} {m : Mark} {up : Bool}
    (h : ∀ b, ε ∈ sides b D ↔ up = b) :
    Follows ι F E E (insertAt ε m D) ↔ E ε = ι (F m up) ∧
      Follows ι F (update E ε (F m !up)) (update E ε (F m !up)) D := by
  have key : ∀ s ∈ D.strands, Runs ι F
      (E (if s.1 = ε then (s.1, m :: s.2.1, s.2.2)
        else if s.2.2 = ε then (s.1, s.2.1 ++ [m], s.2.2) else s).1)
      (if s.1 = ε then (s.1, m :: s.2.1, s.2.2)
        else if s.2.2 = ε then (s.1, s.2.1 ++ [m], s.2.2) else s).2.1
      (E (if s.1 = ε then (s.1, m :: s.2.1, s.2.2)
        else if s.2.2 = ε then (s.1, s.2.1 ++ [m], s.2.2) else s).2.2) ↔
      (s.1 = ε ∨ s.2.2 = ε → E ε = ι (F m up)) ∧
        Runs ι F (update E ε (F m !up) s.1) s.2.1 (update E ε (F m !up) s.2.2) := by
    intro s hs
    have i₀ : s.1 ∈ sides false D := List.mem_map_of_mem (f := fun s : Strand => s.1) hs
    have i₁ : s.2.2 ∈ sides true D := List.mem_map_of_mem (f := fun s : Strand => s.2.2) hs
    by_cases e₀ : s.1 = ε
    · obtain rfl := (h false).1 (e₀ ▸ i₀)
      have e₁ : s.2.2 ≠ ε := fun e => Bool.false_ne_true ((h true).1 (e ▸ i₁))
      rw [if_pos e₀, update_of_ne e₁]
      simp only [e₀, update_self, true_or, true_implies, Runs, Bool.not_false]
      exact and_congr_left' ⟨fun h => ((congrArg ι h).trans (hι _)).symm, fun h => by rw [h, hι]⟩
    · rw [if_neg e₀, update_of_ne e₀]
      by_cases e₁ : s.2.2 = ε
      · obtain rfl := (h true).1 (e₁ ▸ i₁)
        rw [if_pos e₁]
        simp only [e₁, update_self, or_true, true_implies, Bool.not_true]
        exact runs_concat hι
      · rw [if_neg e₁, update_of_ne e₁]
        simp [e₀, e₁]
  unfold Follows
  rw [insertAt, setStrands, strands_mk, List.forall_mem_map, forall₂_congr key, forall₂_and,
    and_assoc]
  refine and_congr_left' ⟨fun h' => ?_, fun h _ _ _ => h⟩
  cases up
  · obtain ⟨s, hs, e⟩ := List.mem_map.1 ((h false).2 rfl)
    exact h' s hs (Or.inl e)
  · obtain ⟨s, hs, e⟩ := List.mem_map.1 ((h true).2 rfl)
    exact h' s hs (Or.inr e)

theorem runs_edge (hι : Involutive ι) {ε : End} {i : ℕ} {up : Bool} :
    Runs ι F (E (edge ε i up).1) (edge ε i up).2.1 (E (edge ε i up).2.2) ↔
      E (End.tangle i) = ι (E ε) := by
  unfold edge
  split_ifs
  · rfl
  · exact ⟨fun h => ((congrArg ι h).trans (hι _)).symm, fun h => ((congrArg ι h).trans (hι _)).symm⟩

/-- Values follow a diagram with a further edge when they follow the others and fit at its ends. -/
theorem follows_cons_edge (hι : Involutive ι) {ε : End} {i n : ℕ} {up : Bool} {L : List Strand} :
    Follows ι F E E ((D.setStrands (edge ε i up :: L)).setEnds n) ↔
      E (End.tangle i) = ι (E ε) ∧ Follows ι F E E (D.setStrands L) := by
  unfold Follows
  simp only [setEnds, setStrands, strands_mk, loops_mk, List.forall_mem_cons, runs_edge hι,
    and_assoc]

variable {A B : List (TangleEnd Label)}

/-- Values at a crossing. -/
theorem follows_cross (hι : Involutive ι) {a b : TangleEnd Label} {o : Bool} {c : ℕ}
    (h : HasSides D (A ++ a :: b :: B) V) (hx : x.length = A.length) (v₀ v₁ : α) :
    Follows ι F (values E (x ++ v₀ :: v₁ :: y)) (values E (x ++ v₀ :: v₁ :: y))
        (cross A.length o c D) ↔
      v₀ = ι (F (legMark o c) b.2) ∧ v₁ = ι (F (pieceMark o c) a.2) ∧ Follows ι F
        (values E (x ++ F (pieceMark o c) (!a.2) :: F (legMark o c) (!b.2) :: y))
        (values E (x ++ F (pieceMark o c) (!a.2) :: F (legMark o c) (!b.2) :: y)) D := by
  have b₀ := h.tangle_mem (i := A.length) (a := a) (by simp)
  have b₁ := h.tangle_mem (i := A.length + 1) (a := b) (by simp)
  have e : A.length + 1 = (x ++ [F (pieceMark o c) (!a.2)]).length := by simp [hx]
  have e' : ∀ v z, x ++ F (pieceMark o c) (!a.2) :: v :: z =
      (x ++ [F (pieceMark o c) (!a.2)]) ++ v :: z := by simp
  rw [cross, follows_mapEnds]
  simp only [← hx, values_swap]
  rw [hx, follows_insertAt hι (up := a.2) (by simpa only [sides_insertAt] using b₀), ← hx,
    update_values, values_self, hx, follows_insertAt hι b₁, e, e', update_values, values_self, e']
  tauto

/-- Values at a minimum. -/
theorem follows_cup (hι : Involutive ι) {up : Bool} (v₀ v₁ : α) :
    Follows ι F (values E (x ++ v₀ :: v₁ :: y)) (values E (x ++ v₀ :: v₁ :: y))
        (cup x.length up D) ↔
      v₁ = ι v₀ ∧ Follows ι F (values E (x ++ y)) (values E (x ++ y)) D := by
  refine (follows_cons_edge hι).trans (and_congr ?_ (follows_mapEnds.trans ?_))
  · rw [values_self, values_succ]
    exact ⟨fun h => ((congrArg ι h).trans (hι _)).symm, fun h => by rw [h, hι]⟩
  · have := values_insert E x y [v₀, v₁]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil] at this
    simp only [Nat.zero_add, Nat.reduceAdd] at this
    simp only [this]

/-- Values at a vertex. -/
theorem follows_vertex (hι : Involutive ι) {v : Vertex} (v₀ v₁ : α) :
    Follows ι F (values E (x ++ v₀ :: v₁ :: y)) (values E (x ++ v₀ :: v₁ :: y))
        (vertex x.length v D) ↔
      v₀ = ι (E (End.leg v.number 2)) ∧ v₁ = ι (E (End.leg v.number 1)) ∧
        Follows ι F (values E (x ++ E (End.leg v.number 0) :: y))
          (values E (x ++ E (End.leg v.number 0) :: y)) D := by
  refine (follows_cons_edge hι).trans (and_congr ?_ ((follows_cons_edge (n := D.ends) hι).trans
    (and_congr ?_ ?_)))
  · rw [values_self]
    rfl
  · rw [values_succ]
    rfl
  · change Follows ι F _ _ (D.mapEnds fun ε => if ε = End.tangle x.length then
      End.leg v.number 0 else ε.map (fun i => if i < x.length then i else i + 1) id id) ↔ _
    refine follows_mapEnds.trans (Iff.of_eq ?_)
    congr 1 <;>
    · funext ε
      split_ifs with h
      · rw [h, values_self]
        rfl
      · rcases ε with i | ⟨v, l⟩ | c
        · have h : i ≠ x.length := fun e => h (congrArg End.tangle e)
          change values E _ (End.tangle (if _ then _ else _)) = values E _ (End.tangle i)
          rw [values_append, values_append]
          by_cases h' : i < x.length
          · rw [if_pos h', if_pos h', if_pos h']
          · obtain ⟨j, hj⟩ : ∃ j, i - x.length = j + 1 := ⟨i - x.length - 1, by omega⟩
            rw [if_neg h', if_neg h', if_neg (by omega), show i + 1 - x.length = j + 2 by omega, hj]
            rfl
        · rfl
        · rfl

/-! ### Values at a maximum -/

/-- The values at the ends other than two neighbours. -/
theorem values_of_ne (E : End → α) (x y : List α) (u v : α) {e : End} (h₀ : e ≠ End.tangle x.length)
    (h₁ : e ≠ End.tangle (x.length + 1)) : values E (x ++ u :: v :: y) e =
      values E (x ++ y) (e.map (shiftDown [x.length, x.length + 1]) id id) := by
  rcases e with i | ⟨v, l⟩ | c
  · have h₀ : i ≠ x.length := fun e => h₀ (congrArg End.tangle e)
    have h₁ : i ≠ x.length + 1 := fun e => h₁ (congrArg End.tangle e)
    have e : shiftDown [x.length, x.length + 1] i = if i < x.length then i else i - 2 := by
      rw [shiftDown_pair]
      split_ifs <;> omega
    change values E _ (End.tangle i) = values E _ (End.tangle (shiftDown _ i))
    rw [e, values_append, values_append]
    by_cases h : i < x.length
    · rw [if_pos h, if_pos h, if_pos h]
    · obtain ⟨j, rfl⟩ : ∃ j, i = x.length + (j + 2) := ⟨i - x.length - 2, by omega⟩
      rw [if_neg h, if_neg h, if_neg (by omega), Nat.add_sub_cancel_left,
        show x.length + (j + 2) - 2 - x.length = j by omega]
      rfl
  · rfl
  · rfl

section Maximum

variable {A B : List (TangleEnd Label)} {a : TangleEnd Label}

theorem HasSides.nodup_merge (h : HasSides D (A ++ a.flip :: a :: B) V)
    (hV : (V.map Vertex.number).Nodup) (b : Bool) :
    (sides b (D.mapEnds (merge A.length))).Nodup := by
  have h₀ := h.tangle_mem (i := A.length) (a := a.flip) (by simp) b
  have h₁ := h.tangle_mem (i := A.length + 1) (a := a) (by simp) b
  have hn : ¬ (End.tangle A.length ∈ sides b D ∧ End.tangle (A.length + 1) ∈ sides b D) := by
    rw [h₀, h₁]
    obtain ⟨c, _ | _⟩ := a <;> cases b <;> simp [TangleEnd.flip]
  rw [sides_mapEnds]
  refine (List.nodup_map_iff_inj_on (h.nodup_sides hV b)).2 fun x hx y hy hxy => ?_
  by_cases e : x = End.tangle (A.length + 1)
  · exact (merge_eq.1 (hxy ▸ merge_eq.2 (Or.inr e))).elim
      (fun h => absurd ⟨h ▸ hy, e ▸ hx⟩ hn) fun h => e.trans h.symm
  · by_cases e' : y = End.tangle (A.length + 1)
    · exact (merge_eq.1 (hxy ▸ merge_eq.2 (Or.inr e'))).elim
        (fun h => absurd ⟨h ▸ hx, e' ▸ hy⟩ hn) fun h => h.trans e'.symm
    · rwa [merge_of_ne e, merge_of_ne e'] at hxy

/-- Values at a maximum. -/
theorem follows_cap (hι : Involutive ι) (h : HasSides D (A ++ a.flip :: a :: B) V)
    (hV : (V.map Vertex.number).Nodup) (hx : x.length = A.length) :
    Follows ι F (values E (x ++ y)) (values E (x ++ y)) (contract A.length (A.length + 1) D) ↔
      ∃ v, Follows ι F (values E (x ++ v :: ι v :: y)) (values E (x ++ v :: ι v :: y)) D := by
  have hm : ∀ b, End.tangle A.length ∈ sides b (D.mapEnds (merge A.length)) := fun b =>
    (h.perm_joined b).mem_iff.2 List.mem_cons_self
  have h₀ := h.tangle_mem (i := A.length) (a := a.flip) (by simp)
  have h₁ := h.tangle_mem (i := A.length + 1) (a := a) (by simp)
  rw [h.contract_eq]
  change Follows ι F _ _ ((fuse _ _).mapEnds _) ↔ _
  rw [follows_mapEnds, follows_fuse hι (h.nodup_merge hV false) (h.nodup_merge hV true) (hm false)
    (hm true)]
  simp only [follows_mapEnds]
  set E' := values E (x ++ y)
  have key : ∀ v, Follows ι F
      (fun e => update (fun e => E' (e.map (shiftDown [A.length, A.length + 1]) id id))
        (End.tangle A.length) v (merge A.length e))
      (fun e => update (fun e => E' (e.map (shiftDown [A.length, A.length + 1]) id id))
        (End.tangle A.length) (ι v) (merge A.length e)) D ↔
      Follows ι F (values E (x ++ (if a.2 then v else ι v) :: ι (if a.2 then v else ι v) :: y))
        (values E (x ++ (if a.2 then v else ι v) :: ι (if a.2 then v else ι v) :: y)) D := by
    intro v
    have aux : ∀ b, ∀ e ∈ sides b D, update
        (fun e => E' (e.map (shiftDown [A.length, A.length + 1]) id id)) (End.tangle A.length)
          (if b then ι v else v) (merge A.length e) =
        values E (x ++ (if a.2 then v else ι v) :: ι (if a.2 then v else ι v) :: y) e := by
      intro b e he
      by_cases e₀ : e = End.tangle A.length
      · rw [merge_eq.2 (Or.inl e₀), update_self, e₀, ← hx, values_self,
          ← (h₀ b).1 (e₀ ▸ he)]
        obtain ⟨c, _ | _⟩ := a <;> rfl
      by_cases e₁ : e = End.tangle (A.length + 1)
      · rw [merge_eq.2 (Or.inr e₁), update_self, e₁, ← hx, values_succ, ← (h₁ b).1 (e₁ ▸ he)]
        split_ifs
        exacts [rfl, (hι v).symm]
      · rw [merge_of_ne e₁, update_of_ne e₀, ← hx, values_of_ne E x y _ _ (hx ▸ e₀) (hx ▸ e₁)]
    exact follows_congr (fun _ _ => rfl) (aux false) (aux true)
  refine (exists_congr key).trans ⟨fun ⟨b, h⟩ => ⟨_, h⟩, fun ⟨v, hv⟩ => ?_⟩
  obtain ⟨c, _ | _⟩ := a
  · exact ⟨ι v, by simpa [hι v] using hv⟩
  · exact ⟨v, hv⟩

/-- A maximum closes no component, or it closes the edge between its ends. -/
theorem HasSides.loops_contract (h : HasSides D (A ++ a.flip :: a :: B) V) :
    (contract A.length (A.length + 1) D).loops = [] ∨ ∃ s ∈ D.strands,
      (s.1 = End.tangle A.length ∧ s.2.2 = End.tangle (A.length + 1) ∨
        s.1 = End.tangle (A.length + 1) ∧ s.2.2 = End.tangle A.length) ∧
          (contract A.length (A.length + 1) D).loops = [s.2.1] := by
  have hm : ∀ b, End.tangle A.length ∈ sides b (D.mapEnds (merge A.length)) := fun b =>
    (h.perm_joined b).mem_iff.2 List.mem_cons_self
  have h₀ := h.tangle_mem (i := A.length) (a := a.flip) (by simp)
  have h₁ := h.tangle_mem (i := A.length + 1) (a := a) (by simp)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (strandInto_isSome_iff.2 (hm true))
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (strandFrom_isSome_iff.2 (hm false))
  rw [h.contract_eq]
  change (fuse (End.tangle A.length) (D.mapEnds (merge A.length))).loops = _ ∨ ∃ s ∈ D.strands, _ ∧
    (fuse (End.tangle A.length) (D.mapEnds (merge A.length))).loops = _
  by_cases huv : u = v
  · subst huv
    rw [fuse_of_eq hu hv]
    have e₁ : u.2.2 = End.tangle A.length := by simpa using List.find?_some hu
    have e₀ : u.1 = End.tangle A.length := by simpa using List.find?_some hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hu)
    refine Or.inr ⟨s, hs, ?_, congrArg (_ :: ·) h.loops⟩
    have i₀ : s.1 ∈ sides false D := List.mem_map_of_mem (f := fun s : Strand => s.1) hs
    have i₁ : s.2.2 ∈ sides true D := List.mem_map_of_mem (f := fun s : Strand => s.2.2) hs
    rcases merge_eq.1 e₀ with e | e <;> rcases merge_eq.1 e₁ with e' | e'
    · exact absurd (((h₀ _).1 (e ▸ i₀)).symm.trans ((h₀ _).1 (e' ▸ i₁))) (by simp)
    · exact Or.inl ⟨e, e'⟩
    · exact Or.inr ⟨e, e'⟩
    · exact absurd (((h₁ _).1 (e ▸ i₀)).symm.trans ((h₁ _).1 (e' ▸ i₁))) (by simp)
  · rw [fuse_of_ne hu hv huv]
    exact Or.inl h.loops

/-- Values at a maximum, with the values `K` at the component that it closes. -/
theorem HasSides.exists_follows (h : HasSides D (A ++ a.flip :: a :: B) V)
    (hV : (V.map Vertex.number).Nodup) (hι : Involutive ι) (hx : x.length = A.length) {K : List α}
    (hF : ∀ s ∈ (contract A.length (A.length + 1) D).strands,
      Runs ι F (values E (x ++ y) s.1) s.2.1 (values E (x ++ y) s.2.2))
    (hK : List.Forall₂ (fun w c => Runs ι F c w (ι c))
      (contract A.length (A.length + 1) D).loops K) :
    ∃ v, Follows ι F (values E (x ++ v :: ι v :: y)) (values E (x ++ v :: ι v :: y)) D ∧
      ∀ c ∈ K, c = v ∨ c = ι v := by
  obtain ⟨v, hv⟩ := (follows_cap hι h hV hx).1 ⟨hF, fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
    exact ⟨_, hK.get hi (hK.length_eq ▸ hi)⟩⟩
  rcases h.loops_contract with e | ⟨s, hs, hse, e⟩
  · rw [e, List.forall₂_nil_left_iff] at hK
    exact ⟨v, hv, by simp [hK]⟩
  rw [e] at hK
  obtain ⟨c, L, hc, hL, rfl⟩ := List.forall₂_cons_left_iff.1 hK
  obtain rfl := List.forall₂_nil_left_iff.1 hL
  have key : ∀ u, Runs ι F (values E (x ++ u :: ι u :: y) s.1) s.2.1
      (values E (x ++ u :: ι u :: y) s.2.2) →
        Follows ι F (values E (x ++ u :: ι u :: y)) (values E (x ++ u :: ι u :: y)) D := by
    refine fun u hu => ⟨fun t ht => ?_, hv.2⟩
    by_cases hts : t = s
    · rwa [hts]
    have m₀ : ∀ {t}, t ∈ D.strands → t.1 ∈ sides false D := fun ht =>
      List.mem_map_of_mem (f := fun s : Strand => s.1) ht
    have m₁ : ∀ {t}, t ∈ D.strands → t.2.2 ∈ sides true D := fun ht =>
      List.mem_map_of_mem (f := fun s : Strand => s.2.2) ht
    have n₀ : t.1 ≠ s.1 := fun e => hts (List.inj_on_of_nodup_map (h.nodup_sides hV false) ht hs e)
    have n₁ : t.2.2 ≠ s.2.2 := fun e =>
      hts (List.inj_on_of_nodup_map (h.nodup_sides hV true) ht hs e)
    have hd : ∀ i b, (A ++ a.flip :: a :: B)[i]? = some b → End.tangle i ∈ sides false D →
        End.tangle i ∉ sides true D := fun i b hi e e' => Bool.false_ne_true
      (((h.tangle_mem hi _).1 e).symm.trans ((h.tangle_mem hi _).1 e'))
    have h₀ := hd A.length a.flip (by simp)
    have h₁ := hd (A.length + 1) a (by simp)
    obtain ⟨h1, h2, h3, h4⟩ : t.1 ≠ End.tangle A.length ∧ t.1 ≠ End.tangle (A.length + 1) ∧
        t.2.2 ≠ End.tangle A.length ∧ t.2.2 ≠ End.tangle (A.length + 1) := by
      rcases hse with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
      · exact ⟨e₀ ▸ n₀, fun e => h₁ (e ▸ m₀ ht) (e₁ ▸ m₁ hs),
          fun e => h₀ (e₀ ▸ m₀ hs) (e ▸ m₁ ht), e₁ ▸ n₁⟩
      · exact ⟨fun e => h₀ (e ▸ m₀ ht) (e₁ ▸ m₁ hs), e₀ ▸ n₀, e₁ ▸ n₁,
          fun e => h₁ (e₀ ▸ m₀ hs) (e ▸ m₁ ht)⟩
    rw [← hx] at h1 h2 h3 h4
    have := hv.1 t ht
    rwa [values_of_ne E x y _ _ h1 h2, values_of_ne E x y _ _ h3 h4] at this ⊢
  rcases hse with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
  · exact ⟨c, key c (by rwa [e₀, e₁, ← hx, values_self, values_succ]), by simp⟩
  · exact ⟨ι c, key _ (by rwa [e₀, e₁, ← hx, values_self, values_succ, hι]), by simp [hι c]⟩

end Maximum

/-! ### Values that fit a simple tangle -/

/-- The values `u` on the strands below an elementary tangle and `v` on those above it **fit**.  The
value of a strand at a horizontal line is that of the end below the line; `ι` exchanges the values
at the two ends of every piece, `F` are the values at the two sides of the marks, `E` those at the
legs of the vertices, and `c` is the number of the crossing. -/
def Fits (ι : α → α) (F : Mark → Bool → α) (E : End → α) (c : ℕ) :
    ElementaryTangle Label Vertex → List α → List α → Prop
  | .inl k, u, v => u = [E (End.leg k.number 0)] ∧
      v = [ι (E (End.leg k.number 2)), ι (E (End.leg k.number 1))]
  | .inr (.inl _), u, v => ∃ a, u = [a, ι a] ∧ v = []
  | .inr (.inr (.inl _)), u, v => ∃ a, u = [] ∧ v = [a, ι a]
  | .inr (.inr (.inr (a, b, o))), u, v =>
      u = [F (pieceMark o c) (!a.2), F (legMark o c) (!b.2)] ∧
        v = [ι (F (legMark o c) b.2), ι (F (pieceMark o c) a.2)]

/-- The values on the rows below and above a simple tangle fit: the vertical strands keep their
values. -/
def FitsLayer (ι : α → α) (F : Mark → Bool → α) (E : End → α) (c : ℕ)
    (l : SimpleTangle Label Vertex) (u v : List α) : Prop :=
  ∃ x y a b, x.length = l.1.length ∧ y.length = l.2.2.length ∧ Fits ι F E c l.2.1 a b ∧
    u = x ++ a ++ y ∧ v = x ++ b ++ y

/-- The simple tangle `l` closes a component of the colour `k`, and the value there is `c`. -/
def Closes (l : SimpleTangle Label Vertex) (u : List α) (k : Label) (c : α) : Prop :=
  ∃ p a q, l = (p, .inr (.inl a), q) ∧ a.1 = k ∧ (u[p.length]? = some c ∨ u[p.length + 1]? = some c)

/-- The values `F`, `E` follow a reading, and the values `C` belong to its closed components. -/
def Reads (ι : α → α) (F : Mark → Bool → α) (E : End → α) (C : List α) (R : Reading) : Prop :=
  Follows ι F E E R.1 ∧ List.Forall₂ (fun a c => Runs ι F c a.2 (ι c)) R.2 C

theorem length_chords_readLayer (R : Reading) (l : SimpleTangle Label Vertex) :
    (readLayer 0 R l).1.chords.length = R.1.chords.length + (crossed [l]).length := by
  obtain ⟨p, v | a | a | ⟨a, b, o⟩, q⟩ := l
  · rfl
  · exact congrArg List.length (chords_contract _ _ _)
  · rfl
  · exact List.length_append

theorem exists_split {v : List α} {i j k : ℕ} (h : v.length = i + k + j) :
    ∃ x b y, x.length = i ∧ b.length = k ∧ y.length = j ∧ v = x ++ b ++ y := by
  refine ⟨v.take i, (v.drop i).take k, (v.drop i).drop k, ?_, ?_, ?_, ?_⟩
  · rw [List.length_take]; omega
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.length_drop, List.length_drop]; omega
  · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem exists_of_forall₂_append {β γ : Type*} {P : β → γ → Prop} {L M : List β} {C : List γ}
    (h : List.Forall₂ P (L ++ M) C) :
    ∃ K C₀, List.Forall₂ P L K ∧ List.Forall₂ P M C₀ ∧ C = K ++ C₀ :=
  ⟨_, _, (List.forall₂_take_append C L M h.flip).flip, (List.forall₂_drop_append C L M h.flip).flip,
    (List.take_append_drop _ _).symm⟩

/-- Values that follow a reading are carried over a simple tangle, from the row above it to the row
below it. -/
theorem exists_fitsLayer {R : Reading} {l : SimpleTangle Label Vertex}
    (h : HasSides R.1 (l.bottom Vertex.bot) V) (hV : (V.map Vertex.number).Nodup)
    (hι : Involutive ι) {v : List α} (hv : v.length = (l.top Vertex.top).length) {C : List α}
    (hr : Reads ι F (values E v) C (readLayer 0 R l)) :
    ∃ u C₀ K L, u.length = (l.bottom Vertex.bot).length ∧
      FitsLayer ι F E R.1.chords.length l u v ∧ Reads ι F (values E u) C₀ R ∧
        C = K ++ C₀ ∧ (readLayer 0 R l).2 = L ++ R.2 ∧
          List.Forall₂ (fun a c => Closes l u a.1 c) L K := by
  obtain ⟨A, k | a | a | ⟨a, b, o⟩, B⟩ := l <;> obtain ⟨h1, h2⟩ := hr <;>
    simp only [SimpleTangle.top, ElementaryTangle.top, Piece.cod, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Vertex.top] at hv
  · obtain ⟨x, b, y, hx, hb, hy, rfl⟩ := exists_split hv
    obtain ⟨v₀, v₁, rfl⟩ := List.length_eq_two.1 hb
    simp only [readLayer, Nat.zero_add, ← hx, List.append_assoc, List.cons_append,
      List.nil_append] at h1
    obtain ⟨e₀, e₁, h1⟩ := (follows_vertex hι _ _).1 h1
    exact ⟨x ++ [E (End.leg k.number 0)] ++ y, C, [], [],
      by simp [hx, hy, SimpleTangle.bottom, ElementaryTangle.bottom, Piece.dom, Vertex.bot],
      ⟨x, y, _, _, hx, hy, ⟨rfl, rfl⟩, rfl, by rw [e₀, e₁]⟩, ⟨by simpa using h1, h2⟩, rfl, rfl,
      .nil⟩
  · obtain ⟨x, b, y, hx, hb, hy, rfl⟩ := exists_split hv
    obtain rfl := List.length_eq_zero_iff.1 hb
    simp only [SimpleTangle.bottom, ElementaryTangle.bottom, Piece.dom, List.append_assoc,
      List.cons_append, List.nil_append] at h
    simp only [readLayer, Nat.zero_add, List.append_nil] at h1 h2
    obtain ⟨K, C₀, h3, h4, rfl⟩ := exists_of_forall₂_append h2
    rw [List.forall₂_map_left_iff] at h3
    obtain ⟨z, h5, h6⟩ := h.exists_follows hV hι hx h1.1 h3
    refine ⟨x ++ [z, ι z] ++ y, C₀, K,
      (contract A.length (A.length + 1) R.1).loops.map (a.1, ·),
      by simp [hx, hy, SimpleTangle.bottom, ElementaryTangle.bottom, Piece.dom],
      ⟨x, y, _, _, hx, hy, ⟨_, rfl, rfl⟩, rfl, by simp⟩, ⟨by simpa using h5, h4⟩, rfl,
      by simp only [readLayer, Nat.zero_add], ?_⟩
    rw [List.forall₂_map_left_iff, List.forall₂_iff_get]
    refine ⟨h3.length_eq, fun i _ hi => ⟨A, a, B, rfl, rfl, ?_⟩⟩
    refine (h6 _ (List.get_mem K ⟨i, hi⟩)).imp (fun h => ?_) fun h => ?_
    · rw [h, ← hx]
      simp
    · rw [h, ← hx]
      simp
  · obtain ⟨x, b, y, hx, hb, hy, rfl⟩ := exists_split hv
    obtain ⟨v₀, v₁, rfl⟩ := List.length_eq_two.1 hb
    simp only [readLayer, Nat.zero_add, ← hx, List.append_assoc, List.cons_append,
      List.nil_append] at h1
    obtain ⟨rfl, h3⟩ := (follows_cup hι _ _).1 h1
    exact ⟨x ++ [] ++ y, C, [], [],
      by simp [hx, hy, SimpleTangle.bottom, ElementaryTangle.bottom, Piece.dom],
      ⟨x, y, _, _, hx, hy, ⟨_, rfl, rfl⟩, rfl, rfl⟩, ⟨by simpa using h3, h2⟩, rfl, rfl, .nil⟩
  · obtain ⟨x, b', y, hx, hb, hy, rfl⟩ := exists_split hv
    obtain ⟨v₀, v₁, rfl⟩ := List.length_eq_two.1 hb
    simp only [SimpleTangle.bottom, ElementaryTangle.bottom, Piece.dom, List.append_assoc,
      List.cons_append, List.nil_append] at h
    simp only [readLayer, Nat.zero_add, List.append_assoc, List.cons_append, List.nil_append] at h1
    change Follows ι F _ _ (cross A.length o R.1.chords.length R.1) at h1
    obtain ⟨rfl, rfl, h3⟩ := (follows_cross hι h hx v₀ v₁).1 h1
    exact ⟨x ++ [_, _] ++ y, C, [], [],
      by simp [hx, hy, SimpleTangle.bottom, ElementaryTangle.bottom, Piece.dom],
      ⟨x, y, _, _, hx, hy, ⟨rfl, rfl⟩, rfl, rfl⟩, ⟨by simpa using h3, h2⟩, rfl, rfl, .nil⟩

/-- Values that follow a reading are carried over a simple tangle, from the row below it to the row
above it. -/
theorem FitsLayer.exists_reads {R : Reading} {l : SimpleTangle Label Vertex} {u v : List α}
    (hf : FitsLayer ι F E R.1.chords.length l u v) (h : HasSides R.1 (l.bottom Vertex.bot) V)
    (hV : (V.map Vertex.number).Nodup) (hι : Involutive ι) {C₀ : List α}
    (hr : Reads ι F (values E u) C₀ R) :
    ∃ K L, Reads ι F (values E v) (K ++ C₀) (readLayer 0 R l) ∧ (readLayer 0 R l).2 = L ++ R.2 ∧
      List.Forall₂ (fun a c => Closes l u a.1 c) L K := by
  obtain ⟨A, k | a | a | ⟨a, b, o⟩, B⟩ := l <;>
    obtain ⟨x, y, b₀, b₁, hx, hy, hf, rfl, rfl⟩ := hf <;> obtain ⟨h1, h2⟩ := hr
  · obtain ⟨rfl, rfl⟩ := hf
    refine ⟨[], [], ⟨?_, h2⟩, rfl, .nil⟩
    simp only [readLayer, Nat.zero_add, ← (show x.length = A.length from hx), List.append_assoc,
      List.cons_append, List.nil_append] at h1 ⊢
    exact (follows_vertex hι _ _).2 ⟨rfl, rfl, h1⟩
  · obtain ⟨z, rfl, rfl⟩ := hf
    simp only [SimpleTangle.bottom, ElementaryTangle.bottom, Piece.dom, List.append_assoc,
      List.cons_append, List.nil_append] at h
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1
    have h3 := (follows_cap hι h hV hx).2 ⟨z, h1⟩
    have hx : x.length = A.length := hx
    obtain ⟨K, hK⟩ : ∃ K, List.Forall₂ (fun w c => Runs ι F c w (ι c) ∧ (c = z ∨ c = ι z))
        (contract A.length (A.length + 1) R.1).loops K := by
      rcases h.loops_contract with e | ⟨s, hs, ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩, e⟩ <;> rw [e]
      · exact ⟨[], .nil⟩
      · have := h1.1 s hs
        rw [e₀, e₁, ← hx, values_self, values_succ] at this
        exact ⟨[z], .cons ⟨this, Or.inl rfl⟩ .nil⟩
      · have := h1.1 s hs
        rw [e₀, e₁, ← hx, values_self, values_succ] at this
        exact ⟨[ι z], .cons ⟨by rwa [hι], Or.inr rfl⟩ .nil⟩
    simp only [readLayer, Nat.zero_add, List.append_nil]
    refine ⟨K, _, ⟨⟨h3.1, fun w hw => absurd hw List.not_mem_nil⟩,
      List.rel_append (List.forall₂_map_left_iff.2 (hK.imp fun _ _ h => h.1)) h2⟩, rfl,
      List.forall₂_map_left_iff.2 (hK.imp fun _ c h => ⟨A, a, B, rfl, rfl, h.2.imp ?_ ?_⟩)⟩
    · rintro rfl
      rw [← hx]
      simp
    · rintro rfl
      rw [← hx]
      simp
  · obtain ⟨z, rfl, rfl⟩ := hf
    refine ⟨[], [], ⟨?_, h2⟩, rfl, .nil⟩
    simp only [readLayer, Nat.zero_add, ← (show x.length = A.length from hx), List.append_assoc,
      List.cons_append, List.nil_append] at h1 ⊢
    exact (follows_cup hι _ _).2 ⟨rfl, h1⟩
  · obtain ⟨rfl, rfl⟩ := hf
    refine ⟨[], [], ⟨?_, h2⟩, rfl, .nil⟩
    simp only [SimpleTangle.bottom, ElementaryTangle.bottom, Piece.dom, List.append_assoc,
      List.cons_append, List.nil_append] at h
    simp only [readLayer, Nat.zero_add, List.append_assoc, List.cons_append,
      List.nil_append] at h1 ⊢
    change Follows ι F _ _ (cross A.length o R.1.chords.length R.1)
    exact (follows_cross hι h hx _ _).2 ⟨rfl, rfl, h1⟩

/-! ### Values that fit a word -/

/-- Values on the rows of a word **fit**: `u` are the values on the row below the word and `rs`
those on the rows above its simple tangles, one after the other. -/
def FitsRows (ι : α → α) (F : Mark → Bool → α) (E : End → α) :
    ℕ → List (SimpleTangle Label Vertex) → List α → List (List α) → Prop
  | _, [], _, rs => rs = []
  | c, l :: w, u, rs => ∃ v rs', rs = v :: rs' ∧ FitsLayer ι F E c l u v ∧
      FitsRows ι F E (c + (crossed [l]).length) w v rs'

section

variable {F' : Mark → Bool → α} {E' : End → α} {c c' : ℕ} {u v : List α}

/-- The values that fit an elementary tangle are those at its crossing, which may get another
number, and at its vertex. -/
theorem fits_congr {g : ElementaryTangle Label Vertex}
    (hF : (crossed [([], g, [])]).length = 1 → ∀ o, F' (pieceMark o c') = F (pieceMark o c))
    (hE : ∀ k ∈ couponsOf [([], g, [])], ∀ i, E' (End.leg k.number i) = E (End.leg k.number i)) :
    Fits ι F' E' c' g u v ↔ Fits ι F E c g u v := by
  obtain k | a | a | ⟨a, b, o⟩ := g
  · simp [Fits, hE k (.head _)]
  · rfl
  · rfl
  · simp [Fits, legMark_eq, hF rfl]

theorem fitsLayer_congr {l : SimpleTangle Label Vertex}
    (hF : (crossed [l]).length = 1 → ∀ o, F' (pieceMark o c') = F (pieceMark o c))
    (hE : ∀ k ∈ couponsOf [l], ∀ i, E' (End.leg k.number i) = E (End.leg k.number i)) :
    FitsLayer ι F' E' c' l u v ↔ FitsLayer ι F E c l u v := by
  simp only [FitsLayer, fits_congr hF hE]

/-- The values that fit a word are those at its crossings, which may get other numbers, and at its
vertices. -/
theorem fitsRows_congr {w : List (SimpleTangle Label Vertex)} {rs : List (List α)}
    (hF : ∀ i < (crossed w).length, ∀ o, F' (pieceMark o (c' + i)) = F (pieceMark o (c + i)))
    (hE : ∀ k ∈ couponsOf w, ∀ i, E' (End.leg k.number i) = E (End.leg k.number i)) :
    FitsRows ι F' E' c' w u rs ↔ FitsRows ι F E c w u rs := by
  induction w generalizing c c' u rs with
  | nil => rfl
  | cons l w ih =>
    rw [crossed_cons, List.length_append] at hF
    rw [couponsOf_cons] at hE
    refine exists_congr fun v => exists_congr fun rs' => and_congr_right' (and_congr
      (fitsLayer_congr (fun h => hF 0 (by omega)) fun k hk => hE k (List.mem_append_left _ hk))
      (ih (fun i hi o => ?_) fun k hk => hE k (List.mem_append_right _ hk)))
    rw [add_assoc, add_assoc]
    exact hF _ (Nat.add_lt_add_left hi _) o

end

/-- The closed component of the colour `k` that a word closes has the value `c` there. -/
def ClosesIn (w : List (SimpleTangle Label Vertex)) (rs : List (List α)) (k : Label) (c : α) :
    Prop :=
  ∃ (i : ℕ) (l : SimpleTangle Label Vertex) (r : List α), w[i]? = some l ∧ rs[i]? = some r ∧
    Closes l r k c

theorem ClosesIn.cons {w : List (SimpleTangle Label Vertex)} {rs : List (List α)} {k : Label}
    {c : α} (h : ClosesIn w rs k c) (l : SimpleTangle Label Vertex) (r : List α) :
    ClosesIn (l :: w) (r :: rs) k c := by
  obtain ⟨i, l', r', h1, h2, h3⟩ := h
  exact ⟨i + 1, l', r', h1, h2, h3⟩

theorem exists_fitsRows_foldl (hι : Involutive ι) {w : List (SimpleTangle Label Vertex)} :
    ∀ {s : List (TangleEnd Label)} {V : List Vertex} {R : Reading},
      IsPath TangleEnd.flip Vertex.bot Vertex.top s w t → HasSides R.1 s V →
      ((V ++ couponsOf w).map Vertex.number).Nodup →
      ∀ {v : List α} {C : List α}, v.length = t.length →
      Reads ι F (values E v) C (w.foldl (readLayer 0) R) →
      ∃ u rs C₀ K L, u.length = s.length ∧ FitsRows ι F E R.1.chords.length w u rs ∧
        rs.getLastD u = v ∧ Reads ι F (values E u) C₀ R ∧ C = K ++ C₀ ∧
        (w.foldl (readLayer 0) R).2 = L ++ R.2 ∧
          List.Forall₂ (fun a c => ClosesIn w (u :: rs) a.1 c) L K := by
  induction w with
  | nil =>
    rintro s V R rfl - - v C hv hr
    exact ⟨v, [], C, [], [], hv, rfl, rfl, hr, rfl, rfl, .nil⟩
  | cons l w ih =>
    rintro s V R ⟨rfl, hw⟩ hR hn v C hv hr
    rw [couponsOf_cons, ← List.append_assoc] at hn
    obtain ⟨u, rs, C₁, K, L, h1, h2, h3, h4, rfl, h6, h7⟩ := ih hw (HasSides.readLayer hR) hn hv hr
    obtain ⟨u', C₀, K', L', k1, k2, k3, rfl, k5, k6⟩ := exists_fitsLayer hR
      (by rw [List.append_assoc, List.map_append] at hn; exact hn.of_append_left) hι h1 h4
    refine ⟨u', u :: rs, C₀, K ++ K', L ++ L', k1, ⟨u, rs, rfl, k2, ?_⟩, ?_, k3,
      (List.append_assoc _ _ _).symm, ?_, ?_⟩
    · rwa [← length_chords_readLayer R l]
    · rw [← h3]
      cases rs <;> rfl
    · rw [List.foldl_cons, h6, k5, List.append_assoc]
    · exact List.rel_append (h7.imp fun a c h => h.cons l u')
        (k6.imp fun a c h => ⟨0, l, u', rfl, rfl, h⟩)

theorem FitsRows.exists_reads_foldl (hι : Involutive ι) {w : List (SimpleTangle Label Vertex)} :
    ∀ {s : List (TangleEnd Label)} {V : List Vertex} {R : Reading},
      IsPath TangleEnd.flip Vertex.bot Vertex.top s w t → HasSides R.1 s V →
      ((V ++ couponsOf w).map Vertex.number).Nodup →
      ∀ {u : List α} {rs : List (List α)} {C₀ : List α},
      FitsRows ι F E R.1.chords.length w u rs → Reads ι F (values E u) C₀ R →
      ∃ K L, Reads ι F (values E (rs.getLastD u)) (K ++ C₀) (w.foldl (readLayer 0) R) ∧
        (w.foldl (readLayer 0) R).2 = L ++ R.2 ∧
          List.Forall₂ (fun a c => ClosesIn w (u :: rs) a.1 c) L K := by
  induction w with
  | nil =>
    rintro s V R rfl - - u _ C₀ rfl hr
    exact ⟨[], [], hr, rfl, .nil⟩
  | cons l w ih =>
    rintro s V R ⟨rfl, hw⟩ hR hn u _ C₀ ⟨v, rs, rfl, hl, hrs⟩ hr
    rw [couponsOf_cons, ← List.append_assoc] at hn
    obtain ⟨K, L, h1, h2, h3⟩ := hl.exists_reads hR
      (by rw [List.append_assoc, List.map_append] at hn; exact hn.of_append_left) hι hr
    rw [← length_chords_readLayer R l] at hrs
    obtain ⟨K', L', h4, h5, h6⟩ := ih hw (HasSides.readLayer hR) hn hrs h1
    refine ⟨K' ++ K, L' ++ L, ?_, ?_, ?_⟩
    · rw [List.append_assoc]
      cases rs <;> exact h4
    · rw [List.foldl_cons, h5, h2, List.append_assoc]
    · exact List.rel_append (h6.imp fun a c h => h.cons l u)
        (h3.imp fun a c h => ⟨0, l, u, rfl, rfl, h⟩)

variable {w : List (SimpleTangle Label Vertex)}

/-- The values on the highest row of a picture with `n` ends. -/
def topRow (E : End → α) (n : ℕ) : List α :=
  (List.range n).map fun i => E (End.tangle i)

theorem reads_values (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w t) {C : List α} :
    Reads ι F (values E (topRow E t.length)) C (read [] w) ↔ Reads ι F E C (read [] w) :=
  and_congr_left' ((hasSides_read hw).follows_iff
    (fun i hi => (List.getD_eq_getElem _ _ (by simpa [topRow] using hi)).trans (by simp [topRow]))
    fun _ _ => rfl)

/-- **Values that follow what is read off a word fit the word**, and at the closed components. -/
theorem Reads.exists_fitsRows (hι : Involutive ι)
    (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w t)
    (hn : ((couponsOf w).map Vertex.number).Nodup) {C : List α} (h : Reads ι F E C (read [] w)) :
    ∃ rs, FitsRows ι F E 0 w [] rs ∧ rs.getLastD [] = topRow E t.length ∧
      List.Forall₂ (fun a c => ClosesIn w ([] :: rs) a.1 c) (read [] w).2 C := by
  obtain ⟨u, rs, C₀, K, L, h1, h2, h3, h4, rfl, h5, h6⟩ := exists_fitsRows_foldl (F := F) (E := E)
    hι hw hasSides_readRow hn (by simp [topRow]) ((reads_values hw).2 h)
  obtain rfl := List.length_eq_zero_iff.1 h1
  obtain rfl : C₀ = [] := List.forall₂_nil_left_iff.1 h4.2
  obtain rfl : (read [] w).2 = L := h5.trans (List.append_nil _)
  exact ⟨rs, h2, h3, (List.append_nil K).symm ▸ h6⟩

/-- **Values that fit a word follow what is read off it**, and at the closed components. -/
theorem FitsRows.exists_reads (hι : Involutive ι)
    (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w t)
    (hn : ((couponsOf w).map Vertex.number).Nodup) {rs : List (List α)}
    (h : FitsRows ι F E 0 w [] rs) (ht : rs.getLastD [] = topRow E t.length) :
    ∃ C, Reads ι F E C (read [] w) ∧
      List.Forall₂ (fun a c => ClosesIn w ([] :: rs) a.1 c) (read [] w).2 C := by
  obtain ⟨K, L, h1, h2, h3⟩ := FitsRows.exists_reads_foldl hι hw hasSides_readRow hn h
    (C₀ := []) ⟨⟨fun s hs => absurd hs List.not_mem_nil, fun s hs => absurd hs List.not_mem_nil⟩,
      .nil⟩
  obtain rfl : (read [] w).2 = L := h2.trans (List.append_nil _)
  rw [ht, List.append_nil] at h1
  exact ⟨K, (reads_values hw).1 h1, h3⟩

/-! ### The Gauss diagram -/

/-- **Values follow the Gauss diagram of a picture exactly when they fit the picture.** -/
theorem IsNumbered.follows_gauss_iff {w : Picture [] t} (hw : IsNumbered w) (hι : Involutive ι) :
    Follows ι F E E (gauss w) ↔
      ∃ rs, FitsRows ι F E 0 w.1 [] rs ∧ rs.getLastD [] = topRow E t.length := by
  have hn : ((couponsOf w.1).map Vertex.number).Nodup :=
    hw.vertices.nodup_iff.2 List.nodup_range
  have hl : ∀ {P : List Mark → Prop}, (∀ u ∈ (gauss w).loops, P u) ↔ ∀ a ∈ (read [] w.1).2, P a.2 :=
    fun {P} => by
      rw [← List.forall_mem_map (f := Prod.snd) (P := P)]
      exact forall_congr' fun u => imp_congr_left hw.loops_perm.mem_iff
  constructor
  · intro h
    have : Nonempty α := ⟨E (End.cap 0)⟩
    choose! f hf using hl.1 h.2
    obtain ⟨rs, h1, h2, -⟩ := Reads.exists_fitsRows (C := (read [] w.1).2.map f) hι w.2 hn
      ⟨⟨h.1, by simp [(hasSides_read w.2).loops]⟩, by
        rw [List.forall₂_map_right_iff]
        exact List.forall₂_same.2 hf⟩
    exact ⟨rs, h1, h2⟩
  · rintro ⟨rs, h1, h2⟩
    obtain ⟨C, h3, -⟩ := h1.exists_reads hι w.2 hn h2
    refine ⟨h3.1.1, hl.2 fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    exact ⟨_, h3.2.get hi (h3.2.length_eq ▸ hi)⟩

end RefinedNotions.TrivalentIsotopy
