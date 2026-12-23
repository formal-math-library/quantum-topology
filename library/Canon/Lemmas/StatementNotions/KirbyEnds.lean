/-
The ends of a Kirby tangle on the bottom and on the top.
-/
import Canon.Lemmas.Tangle.WordExamples
import Canon.StatementNotions.KirbyTangle

/-!
# The ends of a Kirby tangle

The underlying tangle determines the ends of a Kirby tangle, and every framed tangle with the
blackboard framing and spanning disks is a Kirby tangle between its own ends.

## Main results

* `StatementNotions.endSet T top`: the ends of a tangle on one face.
* `StatementNotions.KirbyTangle.ofDisks`: the Kirby tangle of a framed tangle with spanning disks.
* `StatementNotions.KirbyTangle.source_eq`, `StatementNotions.KirbyTangle.target_eq`.
* `StatementNotions.KirbyTangle.card_source`, `StatementNotions.KirbyTangle.card_target`.
-/

open Set TangleB

noncomputable section

namespace StatementNotions

variable {a c m : ℕ}

open Classical in
/-- The first coordinates of the ends of a tangle on the top, for `top = true`, or on the bottom. -/
def endSet (T : TangleB a c) (top : Bool) : Finset ℝ :=
  (Finset.univ.filter fun e : Fin a × Bool => T.IsTopEnd e ↔ top = true).image
    fun e => (T.endPoint e).1

/-- The ends on a face are the points of the tangle on it. -/
theorem mem_endSet_iff (T : TangleB a c) (top : Bool) (x : ℝ) :
    x ∈ endSet T top ↔ (x, 0, cond top T.height 0) ∈ T.carrier := by
  classical
  have hz : cond top T.height 0 = 0 ∨ cond top T.height 0 = T.height := by cases top <;> simp
  simp only [endSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, rfl⟩
    refine Or.inl (mem_iUnion.2 ⟨e.1, if e.2 then 1 else 0, by cases e.2 <;> simp, ?_⟩)
    refine Prod.ext rfl (Prod.ext (T.endPoint_mem_endLines e).2.2.1 ?_)
    cases top
    · exact (T.not_isTopEnd_iff e).1 (by simpa using he)
    · exact he.2 rfl
  · rintro (h | h)
    · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
      have h0 : t = 0 ∨ t = 1 := by
        by_contra h0
        rw [not_or] at h0
        have h1 := (T.arc_mem_openBox i t ⟨ht.1.lt_of_ne' h0.1, ht.2.lt_of_ne h0.2⟩).2.2.2.2
        rw [e] at h1
        exact hz.elim h1.1.ne' h1.2.ne
      obtain ⟨p, hp⟩ : ∃ p, T.endPoint p = (x, 0, cond top T.height 0) := by
        obtain rfl | rfl := h0
        exacts [⟨(i, false), e⟩, ⟨(i, true), e⟩]
      refine ⟨p, ?_, congrArg Prod.fst hp⟩
      rw [IsTopEnd, hp]
      cases top <;> simp [T.height_pos.ne]
    · obtain ⟨j, t, e⟩ := mem_iUnion.1 h
      have h1 := (T.circle_mem_openBox j t).2.2.2.2
      rw [e] at h1
      exact (hz.elim h1.1.ne' h1.2.ne).elim

/-- The ends on a face are the letters of the word of signs on it. -/
theorem card_endSet (T : TangleB a c) (top : Bool) :
    (endSet T top).card = (T.faceWord top).length := by
  classical
  rw [length_faceWord, endSet, Finset.card_image_of_injOn]
  intro e he e' he' h
  by_contra hne
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at he he'
  exact T.fst_endPoint_ne hne (he.trans he'.symm) h

/-- A tangle with `a` arcs has `2 * a` ends. -/
theorem card_endSet_add_card_endSet (T : TangleB a c) :
    (endSet T false).card + (endSet T true).card = 2 * a := by
  rw [card_endSet, card_endSet, add_comm]
  exact T.length_topWord_add_length_botWord

/-- Every arc of a tangle ends in one of its ends. -/
theorem arc_end_mem_endSet (T : TangleB a c) (i : Fin a) (t : ℝ) (ht : t ∈ ({0, 1} : Set ℝ)) :
    (∃ x ∈ endSet T false, T.arc i t = (x, 0, 0)) ∨
      ∃ x ∈ endSet T true, T.arc i t = (x, 0, T.height) := by
  classical
  obtain ⟨e, he⟩ : ∃ e, T.endPoint e = T.arc i t := by
    obtain rfl | rfl := ht
    exacts [⟨(i, false), T.endPoint_false i⟩, ⟨(i, true), T.endPoint_true i⟩]
  obtain ⟨-, -, h0, -⟩ := T.endPoint_mem_endLines e
  rw [← he]
  by_cases h : T.IsTopEnd e
  · exact Or.inr ⟨_, Finset.mem_image.2 ⟨e, by simp [h], rfl⟩, Prod.ext rfl (Prod.ext h0 h)⟩
  · exact Or.inl ⟨_, Finset.mem_image.2 ⟨e, by simp [h], rfl⟩,
      Prod.ext rfl (Prod.ext h0 ((T.not_isTopEnd_iff e).1 h))⟩

namespace KirbyTangle

/-- A framed tangle with the blackboard framing and with spanning disks, as a Kirby tangle between
its own ends. -/
def ofDisks (T : FramedTangleB a c) (Δ : Fin m → ℂ → ℝ × ℝ × ℝ) (hT : T.IsBlackboard)
    (hΔ : AreSpanningDisks T.toTangleB Δ) : KirbyTangle a c m where
  toFramedTangleB := T
  source := endSet T.toTangleB false
  target := endSet T.toTangleB true
  disk := Δ
  card_source_add_card_target := card_endSet_add_card_endSet T.toTangleB
  arc_end_mem := arc_end_mem_endSet T.toTangleB
  isBlackboard := hT
  areSpanningDisks := hΔ

variable (K : KirbyTangle a c m)

theorem endSet_eq : endSet K.toTangleB false = K.source ∧ endSet K.toTangleB true = K.target := by
  classical
  have h0 : endSet K.toTangleB false ⊆ K.source := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, iff_false,
      K.not_isTopEnd_iff] at he
    obtain ⟨y, hy, e'⟩ | ⟨y, -, e'⟩ := K.arc_end_mem e.1 (if e.2 then 1 else 0) (by
      cases e.2 <;> simp)
    · rwa [endPoint, e']
    · rw [endPoint, e'] at he
      exact absurd he K.height_pos.ne'
  have h1 : endSet K.toTangleB true ⊆ K.target := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, IsTopEnd] at he
    obtain ⟨y, -, e'⟩ | ⟨y, hy, e'⟩ := K.arc_end_mem e.1 (if e.2 then 1 else 0) (by
      cases e.2 <;> simp)
    · rw [endPoint, e'] at he
      exact absurd he K.height_pos.ne
    · rwa [endPoint, e']
  have h := card_endSet_add_card_endSet K.toTangleB
  have h' := K.card_source_add_card_target
  exact ⟨Finset.eq_of_subset_of_card_le h0 (by have := Finset.card_le_card h1; omega),
    Finset.eq_of_subset_of_card_le h1 (by have := Finset.card_le_card h0; omega)⟩

/-- The source of a Kirby tangle consists of the ends of its tangle on the bottom. -/
theorem source_eq : K.source = endSet K.toTangleB false :=
  K.endSet_eq.1.symm

/-- The target of a Kirby tangle consists of the ends of its tangle on the top. -/
theorem target_eq : K.target = endSet K.toTangleB true :=
  K.endSet_eq.2.symm

/-- The source consists of the points of the tangle on the bottom. -/
theorem mem_source_iff (x : ℝ) : x ∈ K.source ↔ (x, 0, 0) ∈ K.carrier := by
  rw [source_eq, mem_endSet_iff]
  rfl

/-- The target consists of the points of the tangle on the top. -/
theorem mem_target_iff (x : ℝ) : x ∈ K.target ↔ (x, 0, K.height) ∈ K.carrier := by
  rw [target_eq, mem_endSet_iff]
  rfl

theorem card_source : K.source.card = K.botWord.length := by
  rw [source_eq, card_endSet, botWord]

theorem card_target : K.target.card = K.topWord.length := by
  rw [target_eq, card_endSet, topWord]

end KirbyTangle

end StatementNotions

end
