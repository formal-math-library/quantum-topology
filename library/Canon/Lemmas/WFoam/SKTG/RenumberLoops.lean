import Canon.Lemmas.WFoam.SKTG.Plane.Moves

/-!
# Renumbering the closed components of a knotted graph

The closed components of a diagram are numbered only so that they can be named. An exchange of the
numbers of two consecutive closed components sends plane diagrams to plane diagrams and isotopic
diagrams to isotopic diagrams, and it commutes with the operations: the operation on the renumbered
diagram, at the renamed closed component, gives the result of the operation with its closed
components renumbered.

## Main definitions

* `WFoamB.SKTG.exchange`: a list with two consecutive entries exchanged.
* `WFoamB.SKTG.exchangeLoops`: a diagram with two consecutive closed components exchanged.

## Main results

* `WFoamB.SKTG.IsDiagram.exchangeLoops`, `WFoamB.SKTG.Isotopic.exchangeLoops`.
* `WFoamB.SKTG.exists_gaussUnary_exchangeLoops`: the orientation switches and the unzips.
* `WFoamB.SKTG.exists_glue_exchangeLoops_left`, `WFoamB.SKTG.exists_glue_exchangeLoops_right`: the
  operations with two inputs.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

/-! ### Exchanging two entries of a list -/

section List

variable {α β : Type*}

/-- The list with its entries number `i` and `i + 1` exchanged. A list without an entry number
`i + 1` is returned unchanged. -/
def exchange : ℕ → List α → List α
  | 0, a :: b :: t => b :: a :: t
  | i + 1, a :: t => a :: exchange i t
  | _, l => l

@[simp] theorem exchange_nil (i : ℕ) : exchange i ([] : List α) = [] := by
  cases i <;> rfl

@[simp] theorem exchange_succ_cons (i : ℕ) (a : α) (t : List α) :
    exchange (i + 1) (a :: t) = a :: exchange i t := rfl

/-- Exchanging two entries twice changes nothing. -/
@[simp] theorem exchange_exchange (i : ℕ) (l : List α) : exchange i (exchange i l) = l := by
  induction i generalizing l with
  | zero => rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons a t => exact congrArg (a :: ·) (ih t)

theorem exchange_perm (i : ℕ) (l : List α) : (exchange i l).Perm l := by
  induction i generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    exacts [.refl _, .refl _, .swap a b t]
  | succ i ih =>
    cases l with
    | nil => exact .refl _
    | cons a t => exact (ih t).cons a

@[simp] theorem length_exchange (i : ℕ) (l : List α) : (exchange i l).length = l.length :=
  (exchange_perm i l).length_eq

theorem map_exchange (f : α → β) (i : ℕ) (l : List α) :
    (exchange i l).map f = exchange i (l.map f) := by
  induction i generalizing l with
  | zero => rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons a t => exact congrArg (f a :: ·) (ih t)

theorem exchange_of_length_le {i : ℕ} {l : List α} (h : l.length ≤ i + 1) : exchange i l = l := by
  induction i generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    exacts [rfl, rfl, absurd h (by simp)]
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons a t => exact congrArg (a :: ·) (ih (Nat.le_of_succ_le_succ h))

theorem exchange_append_of_lt {i : ℕ} {l : List α} (h : i + 1 < l.length) (m : List α) :
    exchange i (l ++ m) = exchange i l ++ m := by
  induction i generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    exacts [absurd h (by simp), absurd h (by simp), rfl]
  | succ i ih =>
    cases l with
    | nil => exact absurd h (by simp)
    | cons a t => exact congrArg (a :: ·) (ih (Nat.lt_of_succ_lt_succ h))

theorem exchange_add_append (l : List α) (i : ℕ) (m : List α) :
    exchange (i + l.length) (l ++ m) = l ++ exchange i m := by
  induction l with
  | nil => rfl
  | cons a t ih => exact congrArg (a :: ·) ih

/-- The number of an entry after the entries number `i` and `i + 1` are exchanged. -/
def exchangeName (i k : ℕ) : ℕ :=
  if k = i then i + 1 else if k = i + 1 then i else k

theorem getElem?_exchange {i : ℕ} {l : List α} (h : i + 1 < l.length) (k : ℕ) :
    (exchange i l)[exchangeName i k]? = l[k]? := by
  induction i generalizing l k with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rcases k with _ | _ | k <;> rfl
  | succ i ih =>
    cases l with
    | nil => exact absurd h (by simp)
    | cons a t =>
      cases k with
      | zero => rfl
      | succ k =>
        have e : exchangeName (i + 1) (k + 1) = exchangeName i k + 1 := by
          unfold exchangeName
          simp only [Nat.add_right_cancel_iff]
          split_ifs <;> rfl
        rw [e, exchange_succ_cons, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact ih (Nat.lt_of_succ_lt_succ h) k

theorem set_exchange {i : ℕ} {l : List α} (h : i + 1 < l.length) (k : ℕ) (x : α) :
    (exchange i l).set (exchangeName i k) x = exchange i (l.set k x) := by
  induction i generalizing l k with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rcases k with _ | _ | k <;> rfl
  | succ i ih =>
    cases l with
    | nil => exact absurd h (by simp)
    | cons a t =>
      cases k with
      | zero => rfl
      | succ k =>
        have e : exchangeName (i + 1) (k + 1) = exchangeName i k + 1 := by
          unfold exchangeName
          simp only [Nat.add_right_cancel_iff]
          split_ifs <;> rfl
        rw [e, exchange_succ_cons, List.set_cons_succ, List.set_cons_succ, exchange_succ_cons]
        exact congrArg (a :: ·) (ih (Nat.lt_of_succ_lt_succ h) k)

/-- Removing an entry after two entries are exchanged, at its new number, gives the list without
that entry, with two entries exchanged or unchanged. -/
theorem exists_eraseIdx_exchange {i : ℕ} {l : List α} (h : i + 1 < l.length) (k : ℕ) :
    ∃ i', (exchange i l).eraseIdx (exchangeName i k) = exchange i' (l.eraseIdx k) := by
  induction i generalizing l k with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rcases k with _ | _ | k
      · exact ⟨(b :: t).length, (exchange_of_length_le (Nat.le_succ (b :: t).length)).symm⟩
      · exact ⟨(a :: t).length, (exchange_of_length_le (Nat.le_succ (a :: t).length)).symm⟩
      · exact ⟨0, rfl⟩
  | succ i ih =>
    cases l with
    | nil => exact absurd h (by simp)
    | cons a t =>
      cases k with
      | zero => exact ⟨i, rfl⟩
      | succ k =>
        have e : exchangeName (i + 1) (k + 1) = exchangeName i k + 1 := by
          unfold exchangeName
          simp only [Nat.add_right_cancel_iff]
          split_ifs <;> rfl
        obtain ⟨i', hi'⟩ := ih (Nat.lt_of_succ_lt_succ h) k
        refine ⟨i' + 1, ?_⟩
        rw [e, exchange_succ_cons, List.eraseIdx_cons_succ, List.eraseIdx_cons_succ,
          exchange_succ_cons, hi']

/-- Removing an entry that stands before the two exchanged ones. -/
theorem exists_eraseIdx_exchange_of_lt {i k : ℕ} (hk : k < i) (l : List α) :
    ∃ i', (exchange i l).eraseIdx k = exchange i' (l.eraseIdx k) := by
  by_cases h : i + 1 < l.length
  · have e : exchangeName i k = k := by
      unfold exchangeName
      rw [if_neg hk.ne, if_neg (by omega)]
    obtain ⟨i', hi'⟩ := exists_eraseIdx_exchange h k
    rw [e] at hi'
    exact ⟨i', hi'⟩
  · refine ⟨l.length, ?_⟩
    rw [exchange_of_length_le (Nat.le_of_not_lt h), exchange_of_length_le
      ((l.eraseIdx_sublist k).length_le.trans (Nat.le_succ _))]

end List

/-! ### Exchanging two closed components -/

section Diagram

variable {σ : Type}

/-- The diagram with its closed components number `i` and `i + 1` exchanged. A diagram without a
closed component number `i + 1` is returned unchanged. -/
def exchangeLoops (i : ℕ) (d : Diagram σ) : Diagram σ :=
  d.setLoops (exchange i d.loops)

@[simp] theorem loops_exchangeLoops (i : ℕ) (d : Diagram σ) :
    (exchangeLoops i d).loops = exchange i d.loops := rfl

@[simp] theorem strands_exchangeLoops (i : ℕ) (d : Diagram σ) :
    (exchangeLoops i d).strands = d.strands := rfl

@[simp] theorem chords_exchangeLoops (i : ℕ) (d : Diagram σ) :
    (exchangeLoops i d).chords = d.chords := rfl

@[simp] theorem ends_exchangeLoops (i : ℕ) (d : Diagram σ) : (exchangeLoops i d).ends = d.ends :=
  rfl

@[simp] theorem caps_exchangeLoops (i : ℕ) (d : Diagram σ) : (exchangeLoops i d).caps = d.caps :=
  rfl

@[simp] theorem isOut_exchangeLoops (i : ℕ) (d : Diagram σ) (ε : End) :
    (exchangeLoops i d).isOut ε = d.isOut ε := rfl

@[simp] theorem strandFrom_exchangeLoops (i : ℕ) (d : Diagram σ) (ε : End) :
    (exchangeLoops i d).strandFrom ε = d.strandFrom ε := rfl

@[simp] theorem strandInto_exchangeLoops (i : ℕ) (d : Diagram σ) (ε : End) :
    (exchangeLoops i d).strandInto ε = d.strandInto ε := rfl

@[simp] theorem strandAt_exchangeLoops (i : ℕ) (d : Diagram σ) (ε : End) :
    (exchangeLoops i d).strandAt ε = d.strandAt ε := rfl

theorem insertAt_exchangeLoops (ε : End) (x : Mark) (i : ℕ) (d : Diagram σ) :
    insertAt ε x (exchangeLoops i d) = exchangeLoops i (insertAt ε x d) := rfl

theorem setStrands_exchangeLoops (i : ℕ) (d : Diagram σ) (ss : List Strand) :
    (exchangeLoops i d).setStrands ss = exchangeLoops i (d.setStrands ss) := rfl

theorem setVertices_exchangeLoops (i : ℕ) (d : Diagram σ) (vs : List Bool) :
    (exchangeLoops i d).setVertices vs = exchangeLoops i (d.setVertices vs) := rfl

theorem mapEnds_exchangeLoops (f : End → End) (i : ℕ) (d : Diagram σ) :
    (exchangeLoops i d).mapEnds f = exchangeLoops i (d.mapEnds f) := rfl

@[simp] theorem vertices_exchangeLoops (i : ℕ) (d : Diagram σ) :
    (exchangeLoops i d).vertices = d.vertices := rfl

theorem setChords_exchangeLoops {τ : Type} (i : ℕ) (d : Diagram σ) (cs : List τ) :
    (exchangeLoops i d).setChords cs = exchangeLoops i (d.setChords cs) := rfl

/-- Exchanging two closed components twice changes nothing. -/
@[simp] theorem exchangeLoops_exchangeLoops (i : ℕ) (d : Diagram σ) :
    exchangeLoops i (exchangeLoops i d) = d := by
  rw [← mk_eta d]
  exact congrArg (fun L => Diagram.mk d.ends d.vertices d.caps d.strands L d.chords)
    (exchange_exchange i d.loops)

theorem exchangeLoops_of_length_le {i : ℕ} {d : Diagram σ} (h : d.loops.length ≤ i + 1) :
    exchangeLoops i d = d := by
  conv_rhs => rw [← mk_eta d]
  exact congrArg (fun L => Diagram.mk d.ends d.vertices d.caps d.strands L d.chords)
    (exchange_of_length_le h)

theorem same_exchangeLoops (i : ℕ) (d : Diagram σ) : Same d (exchangeLoops i d) := by
  refine ⟨rfl, rfl, rfl, rfl, .refl _, ?_⟩
  rw [cycles_eq, cycles_eq]
  exact (exchange_perm i d.loops).map _

theorem words_exchangeLoops (i : ℕ) (d : Diagram σ) :
    (exchangeLoops i d).words.Perm d.words :=
  (exchange_perm i d.loops).append_left _

theorem marks_exchangeLoops (i : ℕ) (d : Diagram σ) :
    (exchangeLoops i d).marks.Perm d.marks :=
  (words_exchangeLoops i d).flatten

theorem mapMarks_exchangeLoops (f : Mark → Mark) (i : ℕ) (d : Diagram σ) :
    (exchangeLoops i d).mapMarks f = exchangeLoops i (d.mapMarks f) :=
  congrArg (fun L => Diagram.mk d.ends d.vertices d.caps _ L d.chords) (map_exchange _ i d.loops)

theorem bindMarks_exchangeLoops (f : Mark → List Mark) (i : ℕ) (d : Diagram σ) :
    (exchangeLoops i d).bindMarks f = exchangeLoops i (d.bindMarks f) :=
  congrArg (fun L => Diagram.mk d.ends d.vertices d.caps _ L d.chords) (map_exchange _ i d.loops)

theorem compact_exchangeLoops (i : ℕ) (d : Diagram σ) :
    compact (exchangeLoops i d) = exchangeLoops i (compact d) := by
  have hm : ∀ x, x ∈ (exchangeLoops i d).marks ↔ x ∈ d.marks := fun x =>
    (marks_exchangeLoops i d).mem_iff
  unfold compact
  simp only [hm, chords_exchangeLoops, mapMarks_exchangeLoops]
  rfl

theorem removeChords_exchangeLoops (cs : List ℕ) (i : ℕ) (d : Diagram σ) :
    removeChords cs (exchangeLoops i d) = exchangeLoops i (removeChords cs d) := by
  unfold removeChords
  rw [← compact_exchangeLoops]
  exact congrArg (fun L => compact (Diagram.mk d.ends d.vertices d.caps _ L d.chords))
    (map_exchange _ i d.loops)

theorem before_exchangeLoops (x y : Mark) (i : ℕ) (d : Diagram σ) :
    Before x y (exchangeLoops i d) ↔ Before x y d :=
  exists_congr fun _ => and_congr_left' (words_exchangeLoops i d).mem_iff

theorem adjacent_exchangeLoops (x y : Mark) (i : ℕ) (d : Diagram σ) :
    Adjacent x y (exchangeLoops i d) ↔ Adjacent x y d :=
  or_congr (before_exchangeLoops x y i d) (before_exchangeLoops y x i d)

end Diagram

/-! ### Plane diagrams and isotopy -/

variable {d d' : Diagram Bool}

/-- Exchanging two closed components keeps the plane diagrams. -/
theorem IsDiagram.exchangeLoops (h : IsDiagram d) (i : ℕ) : IsDiagram (exchangeLoops i d) :=
  h.same (same_exchangeLoops i d)

theorem slide_exchangeLoops (up : Bool) (v : ℕ) (l : Leg) (c i : ℕ) (d : Diagram Bool) :
    slide up v l c (exchangeLoops i d) = exchangeLoops i (slide up v l c d) := by
  have hg : sgn (exchangeLoops i d) c = sgn d c := rfl
  unfold slide
  simp only [hg, chords_exchangeLoops, strandFrom_exchangeLoops, bindMarks_exchangeLoops,
    insertAt_exchangeLoops, setChords_exchangeLoops]

/-- A move between two diagrams is a move between the diagrams with two closed components
exchanged. -/
theorem Move.exchangeLoops (h : Move d d') (i : ℕ) :
    Move (exchangeLoops i d) (SKTG.exchangeLoops i d') := by
  refine ⟨h.1.exchangeLoops i, h.2.1.exchangeLoops i, ?_⟩
  obtain ⟨-, -, h | h | h | h | h | h⟩ := h
  · refine Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
    have h6 := h.2.2.2.2.2
    rw [cycles_eq, cycles_eq] at h6 ⊢
    rw [loops_exchangeLoops, loops_exchangeLoops, map_exchange, map_exchange, h6]
  · obtain ⟨a, ha, b, hb, rfl⟩ := h
    refine Or.inr (Or.inl ⟨a, ha, b, hb, ?_⟩)
    unfold swapChords
    rw [mapMarks_exchangeLoops]
    rfl
  · obtain ⟨c, hc, hadj, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨c, hc, (adjacent_exchangeLoops _ _ i d).2 hadj,
      (mapMarks_exchangeLoops _ i d).symm⟩))
  · obtain ⟨a, ha, b, hb, hs, h1, h2, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, hs, (adjacent_exchangeLoops _ _ i d).2 h1,
      (adjacent_exchangeLoops _ _ i d).2 h2, (removeChords_exchangeLoops _ i d).symm⟩)))
  · obtain ⟨a, ha, b, hb, c, hc, hac, h1, h2, h3, h4, h5, rfl⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, c, hc, hac,
      (adjacent_exchangeLoops _ _ i d).2 h1, (adjacent_exchangeLoops _ _ i d).2 h2,
      (adjacent_exchangeLoops _ _ i d).2 h3, ?_, ?_, ?_⟩))))
    · rw [before_exchangeLoops, before_exchangeLoops]
      exact h4
    · rw [before_exchangeLoops, before_exchangeLoops]
      exact h5
    · unfold swapMarks
      rw [mapMarks_exchangeLoops, mapMarks_exchangeLoops, mapMarks_exchangeLoops]
  · obtain ⟨up, v, hv, l, c, hc, hn, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨up, v, hv, l, c, hc, hn,
      (slide_exchangeLoops up v l c i d).symm⟩))))

/-- Exchanging two closed components respects isotopy. -/
theorem Isotopic.exchangeLoops (h : Isotopic d d') (i : ℕ) :
    Isotopic (exchangeLoops i d) (SKTG.exchangeLoops i d') := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.exchangeLoops i)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-! ### The operations with one input -/

section Unary

variable {σ : Type}

/-- Joining two edges at an end commutes with the exchange of two closed components. A closed
component that arises is listed first, so that the numbers of the others are raised by one. -/
theorem exists_fuse_exchangeLoops (ε : End) (i : ℕ) (d : Diagram σ) :
    ∃ i', fuse ε (exchangeLoops i d) = exchangeLoops i' (fuse ε d) := by
  unfold fuse
  rw [strandInto_exchangeLoops, strandFrom_exchangeLoops]
  rcases d.strandInto ε with _ | x
  · exact ⟨i, rfl⟩
  rcases d.strandFrom ε with _ | y
  · exact ⟨i, rfl⟩
  dsimp only
  split_ifs
  · exact ⟨i + 1, rfl⟩
  · exact ⟨i, rfl⟩

/-- The name of an edge or closed component after two closed components are exchanged. -/
def exchangeEdge (i : ℕ) : Edge → Edge :=
  Sum.map id (exchangeName i)

theorem switchLoop_exchangeLoops (flip : σ → σ) (k : ℕ) {i : ℕ} {d : Diagram σ}
    (h : i + 1 < d.loops.length) :
    switchLoop flip (exchangeName i k) (exchangeLoops i d) =
      exchangeLoops i (switchLoop flip k d) := by
  unfold switchLoop
  rw [loops_exchangeLoops, getElem?_exchange h]
  cases d.loops[k]? with
  | none => rfl
  | some w =>
    dsimp only
    rw [set_exchange h]
    rfl

theorem switchWith_exchangeLoops (flip : σ → σ) (ε : End) (i : ℕ) (d : Diagram σ) :
    switchWith flip ε (exchangeLoops i d) = exchangeLoops i (switchWith flip ε d) := by
  unfold switchWith Diagram.switch
  rw [strandAt_exchangeLoops]
  cases d.strandAt ε <;> rfl

theorem exists_unzipWith_exchangeLoops (v v' : ℕ) (ww we : List Mark) (i : ℕ) (d : Diagram σ) :
    ∃ i', unzipWith v v' ww we (exchangeLoops i d) = exchangeLoops i' (unzipWith v v' ww we d) := by
  have key : ∀ (ε₁ ε₂ ε₃ ε₄ : End) (D : Diagram σ), ∃ i',
      fuse ε₁ (fuse ε₂ (fuse ε₃ (fuse ε₄ (exchangeLoops i D)))) =
        exchangeLoops i' (fuse ε₁ (fuse ε₂ (fuse ε₃ (fuse ε₄ D)))) := fun ε₁ ε₂ ε₃ ε₄ D => by
    obtain ⟨i₁, h₁⟩ := exists_fuse_exchangeLoops ε₄ i D
    obtain ⟨i₂, h₂⟩ := exists_fuse_exchangeLoops ε₃ i₁ (fuse ε₄ D)
    obtain ⟨i₃, h₃⟩ := exists_fuse_exchangeLoops ε₂ i₂ (fuse ε₃ (fuse ε₄ D))
    obtain ⟨i₄, h₄⟩ := exists_fuse_exchangeLoops ε₁ i₃ (fuse ε₂ (fuse ε₃ (fuse ε₄ D)))
    exact ⟨i₄, by rw [h₁, h₂, h₃, h₄]⟩
  unfold unzipWith
  rw [strandFrom_exchangeLoops]
  cases d.strandFrom (End.leg v 0) with
  | none => exact ⟨i, rfl⟩
  | some s =>
    simp only [strands_exchangeLoops, setStrands_exchangeLoops, vertices_exchangeLoops]
    obtain ⟨i', h⟩ := key (End.leg v' 1) (End.leg v 2) (End.leg v' 2) (End.leg v 1) (d.setStrands
      ((End.leg v 1, ww, End.leg v' 2) :: (End.leg v 2, we, End.leg v' 1) :: d.strands.erase s))
    exact ⟨i', by rw [h, mapEnds_exchangeLoops, setVertices_exchangeLoops]⟩

end Unary

theorem doubleEdge_exchangeLoops (v : ℕ) (w : List Mark) (i : ℕ) (d : Diagram Bool) :
    doubleEdge v w (exchangeLoops i d) =
      (exchangeLoops i (doubleEdge v w d).1, (doubleEdge v w d).2) := by
  unfold doubleEdge
  simp only [chords_exchangeLoops, vertices_exchangeLoops, bindMarks_exchangeLoops,
    setChords_exchangeLoops]

theorem unzippable_exchangeLoops (v v' i : ℕ) (d : Diagram Bool) :
    Unzippable v v' (exchangeLoops i d) ↔ Unzippable v v' d := Iff.rfl

theorem exists_unzipFrom_exchangeLoops (v i : ℕ) (d : Diagram Bool) :
    ∃ i', unzipFrom v (exchangeLoops i d) = exchangeLoops i' (unzipFrom v d) := by
  unfold unzipFrom
  rw [strandFrom_exchangeLoops]
  split
  · rename_i a w v' l hs
    by_cases hc : l = 0 ∧ Unzippable v v' d
    · rw [if_pos hc, if_pos (And.imp_right (unzippable_exchangeLoops v v' i d).2 hc),
        doubleEdge_exchangeLoops, vertices_exchangeLoops]
      dsimp only
      obtain ⟨i', h⟩ := exists_unzipWith_exchangeLoops v v'
        (if d.vertices.getD v true then (doubleEdge v w d).2.2 else (doubleEdge v w d).2.1)
        (if d.vertices.getD v true then (doubleEdge v w d).2.1 else (doubleEdge v w d).2.2) i
        (doubleEdge v w d).1
      exact ⟨i', by rw [h, compact_exchangeLoops]⟩
    · rw [if_neg hc, if_neg fun h => hc (And.imp_right (unzippable_exchangeLoops v v' i d).1 h)]
      exact ⟨i, rfl⟩
  · exact ⟨i, rfl⟩

theorem exists_unzip_exchangeLoops (ε : End) (i : ℕ) (d : Diagram Bool) :
    ∃ i', unzip ε (exchangeLoops i d) = exchangeLoops i' (unzip ε d) := by
  unfold unzip
  split
  · rename_i v l
    rw [strandFrom_exchangeLoops, strandInto_exchangeLoops]
    split_ifs
    · split
      · exact exists_unzipFrom_exchangeLoops _ i d
      · split_ifs
        · exact exists_unzipFrom_exchangeLoops _ i d
        · exact ⟨i, rfl⟩
      · exact ⟨i, rfl⟩
    · exact ⟨i, rfl⟩
  · exact ⟨i, rfl⟩

/-- **The orientation switches and the unzips do not depend on the numbers of the closed
components.** The operation at the renamed edge or closed component, applied to a diagram with two
closed components exchanged, gives the result of the operation with two closed components exchanged
or unchanged. -/
theorem exists_gaussUnary_exchangeLoops (j : Op₁) {i : ℕ} {d : Diagram Bool}
    (h : i + 1 < d.loops.length) :
    ∃ i', gaussUnary (Sum.map (exchangeEdge i) id j) (exchangeLoops i d) =
      exchangeLoops i' (gaussUnary j d) := by
  rcases j with (ε | k) | ε
  · exact ⟨i, switchWith_exchangeLoops not ε i d⟩
  · exact ⟨i, switchLoop_exchangeLoops not k h⟩
  · exact exists_unzip_exchangeLoops ε i d

/-! ### The operations with two inputs -/

section Binary

variable {σ : Type} {T : Diagram σ}

theorem juxt_exchangeLoops_left {i : ℕ} (h : i + 1 < T.loops.length) (S : Diagram σ) :
    juxt (exchangeLoops i T) S = exchangeLoops i (juxt T S) :=
  congrArg (fun L => Diagram.mk _ _ _ _ L _) (exchange_append_of_lt h _).symm

theorem juxt_exchangeLoops_right (T : Diagram σ) (i : ℕ) (S : Diagram σ) :
    juxt T (exchangeLoops i S) = exchangeLoops (i + T.loops.length) (juxt T S) :=
  congrArg (fun L => Diagram.mk _ _ _ _ L _)
    ((congrArg (T.loops ++ ·) (map_exchange _ i S.loops)).trans (exchange_add_append _ _ _).symm)

/-- A diagram is unchanged when two closed components that it does not have are exchanged. -/
theorem exists_eq_exchangeLoops (d : Diagram σ) : ∃ i, d = exchangeLoops i d :=
  ⟨d.loops.length, (exchangeLoops_of_length_le (Nat.le_succ _)).symm⟩

theorem setEnds_exchangeLoops (i : ℕ) (d : Diagram σ) (n : ℕ) :
    (exchangeLoops i d).setEnds n = exchangeLoops i (d.setEnds n) := rfl

/-- The joining of a diagram at two ends, with new edges and a new number of tangle ends, commutes
with the exchange of two closed components. -/
theorem exists_plug_exchangeLoops (a b : End) (n : ℕ) (ss : List Strand) (i : ℕ) (J : Diagram σ) :
    ∃ i', (fuse a (fuse b ((exchangeLoops i J).setStrands ss))).setEnds n =
      exchangeLoops i' ((fuse a (fuse b (J.setStrands ss))).setEnds n) := by
  obtain ⟨i₁, h₁⟩ := exists_fuse_exchangeLoops b i (J.setStrands ss)
  obtain ⟨i₂, h₂⟩ := exists_fuse_exchangeLoops a i₁ (fuse b (J.setStrands ss))
  exact ⟨i₂, by rw [setStrands_exchangeLoops, h₁, h₂, setEnds_exchangeLoops]⟩

theorem insertable_exchangeLoops (i : ℕ) (S : Diagram σ) :
    Insertable (exchangeLoops i S) ↔ Insertable S := Iff.rfl

theorem exists_insert_exchangeLoops_left (ε : End) {i : ℕ} (h : i + 1 < T.loops.length)
    (S : Diagram σ) :
    ∃ i', SKTG.insert ε (exchangeLoops i T) S = exchangeLoops i' (SKTG.insert ε T S) := by
  unfold SKTG.insert
  rw [strandAt_exchangeLoops]
  cases T.strandAt ε with
  | none => exact ⟨i, rfl⟩
  | some s =>
    by_cases hS : Insertable S
    · simp only [if_pos hS, juxt_exchangeLoops_left h, strands_exchangeLoops, ends_exchangeLoops]
      exact exists_plug_exchangeLoops _ _ _ _ i _
    · simp only [if_neg hS]
      exact ⟨i, rfl⟩

theorem exists_insert_exchangeLoops_right (ε : End) (T : Diagram σ) (i : ℕ) (S : Diagram σ) :
    ∃ i', SKTG.insert ε T (exchangeLoops i S) = exchangeLoops i' (SKTG.insert ε T S) := by
  unfold SKTG.insert
  cases T.strandAt ε with
  | none => exact exists_eq_exchangeLoops T
  | some s =>
    by_cases hS : Insertable S
    · have hS' := (insertable_exchangeLoops i S).2 hS
      cases hb : S.isOut (End.tangle 0) <;>
      · have hb' := (isOut_exchangeLoops i S (End.tangle 0)).trans hb
        simp only [if_pos hS, if_pos hS', juxt_exchangeLoops_right, strands_exchangeLoops, hb']
        exact exists_plug_exchangeLoops _ _ _ _ _ _
    · simp only [if_neg hS, if_neg fun h => hS ((insertable_exchangeLoops i S).1 h)]
      exact exists_eq_exchangeLoops T

/-- Removing a closed component, at its new number, from a diagram with two closed components
exchanged. -/
theorem exists_setLoops_eraseIdx_exchangeLoops {i : ℕ} {D : Diagram σ} (h : i + 1 < D.loops.length)
    (k : ℕ) : ∃ i', ((exchangeLoops i D).setLoops
        ((exchangeLoops i D).loops.eraseIdx (exchangeName i k))) =
      exchangeLoops i' (D.setLoops (D.loops.eraseIdx k)) := by
  obtain ⟨i', e⟩ := exists_eraseIdx_exchange h k
  exact ⟨i', congrArg (fun L => Diagram.mk D.ends D.vertices D.caps D.strands L D.chords) e⟩

theorem exists_setLoops_eraseIdx_exchangeLoops_of_lt {i k : ℕ} (hk : k < i) (D : Diagram σ) :
    ∃ i', ((exchangeLoops i D).setLoops ((exchangeLoops i D).loops.eraseIdx k)) =
      exchangeLoops i' (D.setLoops (D.loops.eraseIdx k)) := by
  obtain ⟨i', e⟩ := exists_eraseIdx_exchange_of_lt hk D.loops
  exact ⟨i', congrArg (fun L => Diagram.mk D.ends D.vertices D.caps D.strands L D.chords) e⟩

theorem setStrands_setLoops (D : Diagram σ) (ss : List Strand) (L : List (List Mark)) :
    (D.setStrands ss).setLoops L = (D.setLoops L).setStrands ss := rfl

theorem exists_insertLoop_exchangeLoops_left (k : ℕ) {i : ℕ} (h : i + 1 < T.loops.length)
    (S : Diagram σ) : ∃ i', insertLoop (exchangeName i k) (exchangeLoops i T) S =
      exchangeLoops i' (insertLoop k T S) := by
  unfold insertLoop
  rw [loops_exchangeLoops, getElem?_exchange h]
  cases T.loops[k]? with
  | none => exact ⟨i, rfl⟩
  | some w =>
    by_cases hS : Insertable S
    · have hl : i + 1 < (juxt T S).loops.length :=
        h.trans_le (List.length_append.symm ▸ Nat.le_add_right _ _)
      obtain ⟨i₀, e₀⟩ := exists_setLoops_eraseIdx_exchangeLoops hl k
      simp only [if_pos hS, juxt_exchangeLoops_left h, strands_exchangeLoops, ends_exchangeLoops]
      simp only [setStrands_setLoops _ _ (List.eraseIdx _ _), e₀]
      exact exists_plug_exchangeLoops _ _ _ _ i₀ _
    · simp only [if_neg hS]
      exact ⟨i, rfl⟩

theorem exists_insertLoop_exchangeLoops_right (k : ℕ) (T : Diagram σ) (i : ℕ) (S : Diagram σ) :
    ∃ i', insertLoop k T (exchangeLoops i S) = exchangeLoops i' (insertLoop k T S) := by
  unfold insertLoop
  cases hk : T.loops[k]? with
  | none => exact exists_eq_exchangeLoops T
  | some w =>
    by_cases hS : Insertable S
    · have hS' := (insertable_exchangeLoops i S).2 hS
      have hki : k < i + T.loops.length :=
        (List.getElem?_eq_some_iff.1 hk).1.trans_le (Nat.le_add_left _ _)
      obtain ⟨i₀, e₀⟩ := exists_setLoops_eraseIdx_exchangeLoops_of_lt hki (juxt T S)
      cases hb : S.isOut (End.tangle 0) <;>
      · have hb' := (isOut_exchangeLoops i S (End.tangle 0)).trans hb
        simp only [if_pos hS, if_pos hS', juxt_exchangeLoops_right, strands_exchangeLoops, hb']
        simp only [setStrands_setLoops _ _ (List.eraseIdx _ _), e₀]
        exact exists_plug_exchangeLoops _ _ _ _ i₀ _
    · simp only [if_neg hS, if_neg fun h => hS ((insertable_exchangeLoops i S).1 h)]
      exact exists_eq_exchangeLoops T

theorem exists_union_exchangeLoops_left {i : ℕ} (h : i + 1 < T.loops.length) (S : Diagram σ) :
    ∃ i', SKTG.union (exchangeLoops i T) S = exchangeLoops i' (SKTG.union T S) := by
  unfold SKTG.union
  rw [juxt_exchangeLoops_left h, ends_exchangeLoops]
  split_ifs
  exacts [⟨i, rfl⟩, ⟨i, rfl⟩]

theorem exists_union_exchangeLoops_right (T : Diagram σ) (i : ℕ) (S : Diagram σ) :
    ∃ i', SKTG.union T (exchangeLoops i S) = exchangeLoops i' (SKTG.union T S) := by
  unfold SKTG.union
  rw [juxt_exchangeLoops_right, ends_exchangeLoops]
  split_ifs
  exacts [⟨_, rfl⟩, exists_eq_exchangeLoops T]

theorem mk_exchange (n : ℕ) (vs : List Bool) (c : ℕ) (ss : List Strand) (L : List (List Mark))
    (cs : List σ) (i : ℕ) :
    Diagram.mk n vs c ss (exchange i L) cs = exchangeLoops i (Diagram.mk n vs c ss L cs) := rfl

theorem exists_stick_exchangeLoops_left (ε : End) (sg : Bool) {i : ℕ} (h : i + 1 < T.loops.length)
    (S : Diagram σ) :
    ∃ i', stick ε sg (exchangeLoops i T) S = exchangeLoops i' (stick ε sg T S) := by
  unfold stick
  rw [strandAt_exchangeLoops]
  cases T.strandAt ε with
  | none => exact ⟨i, rfl⟩
  | some s =>
    by_cases hS : S.ends = 1
    · simp only [if_pos hS, juxt_exchangeLoops_left h, ends_exchangeLoops, vertices_exchangeLoops,
        caps_exchangeLoops, chords_exchangeLoops, loops_exchangeLoops, mapEnds_exchangeLoops,
        strands_exchangeLoops, mk_exchange]
      exact ⟨i, rfl⟩
    · simp only [if_neg hS]
      exact ⟨i, rfl⟩

theorem exists_stick_exchangeLoops_right (ε : End) (sg : Bool) (T : Diagram σ) (i : ℕ)
    (S : Diagram σ) :
    ∃ i', stick ε sg T (exchangeLoops i S) = exchangeLoops i' (stick ε sg T S) := by
  unfold stick
  cases T.strandAt ε with
  | none => exact exists_eq_exchangeLoops T
  | some s =>
    by_cases hS : S.ends = 1
    · simp only [ends_exchangeLoops, if_pos hS, juxt_exchangeLoops_right, vertices_exchangeLoops,
        caps_exchangeLoops, chords_exchangeLoops, loops_exchangeLoops, mapEnds_exchangeLoops,
        strands_exchangeLoops, mk_exchange]
      exact ⟨_, rfl⟩
    · have hS' : ¬ (exchangeLoops i S).ends = 1 := hS
      simp only [if_neg hS, if_neg hS']
      exact exists_eq_exchangeLoops T

theorem exists_stickLoop_exchangeLoops_left (k : ℕ) (sg : Bool) {i : ℕ}
    (h : i + 1 < T.loops.length) (S : Diagram σ) :
    ∃ i', stickLoop (exchangeName i k) sg (exchangeLoops i T) S =
      exchangeLoops i' (stickLoop k sg T S) := by
  unfold stickLoop
  rw [loops_exchangeLoops, getElem?_exchange h]
  cases T.loops[k]? with
  | none => exact ⟨i, rfl⟩
  | some w =>
    by_cases hS : S.ends = 1
    · have hl : i + 1 < (juxt T S).loops.length :=
        h.trans_le (List.length_append.symm ▸ Nat.le_add_right _ _)
      obtain ⟨i₀, e₀⟩ := exists_eraseIdx_exchange hl k
      simp only [if_pos hS, juxt_exchangeLoops_left h, ends_exchangeLoops, vertices_exchangeLoops,
        caps_exchangeLoops, chords_exchangeLoops, loops_exchangeLoops, mapEnds_exchangeLoops,
        strands_exchangeLoops, e₀, mk_exchange]
      exact ⟨i₀, rfl⟩
    · simp only [if_neg hS]
      exact ⟨i, rfl⟩

theorem exists_stickLoop_exchangeLoops_right (k : ℕ) (sg : Bool) (T : Diagram σ) (i : ℕ)
    (S : Diagram σ) :
    ∃ i', stickLoop k sg T (exchangeLoops i S) = exchangeLoops i' (stickLoop k sg T S) := by
  unfold stickLoop
  cases hk : T.loops[k]? with
  | none => exact exists_eq_exchangeLoops T
  | some w =>
    by_cases hS : S.ends = 1
    · have hki : k < i + T.loops.length :=
        (List.getElem?_eq_some_iff.1 hk).1.trans_le (Nat.le_add_left _ _)
      obtain ⟨i₀, e₀⟩ := exists_eraseIdx_exchange_of_lt hki (juxt T S).loops
      simp only [ends_exchangeLoops, if_pos hS, juxt_exchangeLoops_right, vertices_exchangeLoops,
        caps_exchangeLoops, chords_exchangeLoops, loops_exchangeLoops, mapEnds_exchangeLoops,
        strands_exchangeLoops, e₀, mk_exchange]
      exact ⟨i₀, rfl⟩
    · have hS' : ¬ (exchangeLoops i S).ends = 1 := hS
      simp only [if_neg hS, if_neg hS']
      exact exists_eq_exchangeLoops T

/-- The name of an operation with two inputs after two closed components of the first input are
exchanged. -/
def exchangeOp (i : ℕ) : Op₂ → Op₂ :=
  Sum.map (exchangeEdge i) (Sum.map id (Prod.map (exchangeEdge i) id))

/-- **The operations with two inputs do not depend on the numbers of the closed components of the
first input.** The operation at the renamed edge or closed component, applied to a first input with
two closed components exchanged, gives the result of the operation with two closed components
exchanged or unchanged. -/
theorem exists_glue_exchangeLoops_left (j : Op₂) {i : ℕ} (h : i + 1 < T.loops.length)
    (S : Diagram σ) :
    ∃ i', glue (exchangeOp i j) (exchangeLoops i T) S = exchangeLoops i' (glue j T S) := by
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  exacts [exists_insert_exchangeLoops_left ε h S, exists_insertLoop_exchangeLoops_left k h S,
    exists_union_exchangeLoops_left h S, exists_stick_exchangeLoops_left ε sg h S,
    exists_stickLoop_exchangeLoops_left k sg h S]

/-- **The operations with two inputs do not depend on the numbers of the closed components of the
second input.** -/
theorem exists_glue_exchangeLoops_right (j : Op₂) (T : Diagram σ) (i : ℕ) (S : Diagram σ) :
    ∃ i', glue j T (exchangeLoops i S) = exchangeLoops i' (glue j T S) := by
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  exacts [exists_insert_exchangeLoops_right ε T i S, exists_insertLoop_exchangeLoops_right k T i S,
    exists_union_exchangeLoops_right T i S, exists_stick_exchangeLoops_right ε sg T i S,
    exists_stickLoop_exchangeLoops_right k sg T i S]

end Binary

end WFoamB.SKTG
