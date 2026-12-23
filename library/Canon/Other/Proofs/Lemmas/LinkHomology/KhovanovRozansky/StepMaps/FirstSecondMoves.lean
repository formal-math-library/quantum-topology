import Canon.Other.Proofs.Lemmas.Knot.Reidemeister
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.ErasureReplacement

/-!
# Replacements of first and second moves

A loop or a bigon has each strand through its crossings on one of its sides, so erasing it gives
a replacement with one arc for a loop and two for a bigon. A free circle of the smaller diagram
goes to the circle, or to the round of names, at the point that the move gives for it.

## Main results

* `exists_isMove_one`, `exists_isMove_two`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open UnorientedDiagram

variable {D D' : LinkDiagram}

section Kink

variable (M : ReidemeisterOneData D D')

lemma edge_loop : D'.edge (M.crossing, M.s) = (M.crossing, M.s + 1) := M.isKink

/-- The strands through a curl pass its loop. -/
def kinkPassing : Passing D D' where
  erased := {M.crossing}
  old := M.old
  isErasure := M.isErasure
  isPositive_eq c := (M.isPositive_eq c).symm
  IsEnd := IsSideEnd [(M.crossing, M.s)]
  isEnd_edge := isSideEnd_edge
  fst_mem y h := by
    refine Finset.mem_singleton.2 ?_
    rcases h with h | h <;> simp only [List.mem_singleton] at h
    · rw [h]
    · rw [← D'.edge_edge y, h, edge_loop M]
  isEnd_opposite := by
    rintro ⟨c, r⟩ hc
    obtain rfl : c = M.crossing := Finset.mem_singleton.1 hc
    have hloop : ∀ q, IsSideEnd [(M.crossing, M.s)] (M.crossing, q) ↔
        q = M.s ∨ q = M.s + 1 := fun q => by
      simp only [IsSideEnd, List.mem_singleton]
      refine or_congr (by simp) ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg D'.edge h
        rw [D'.edge_edge, edge_loop M] at this
        exact (Prod.ext_iff.1 this).2
      · rw [h, ← edge_loop M, D'.edge_edge]
    show IsSideEnd _ (M.crossing, r + 2) ↔ ¬ IsSideEnd _ (M.crossing, r)
    rw [hloop, hloop]
    exact (by decide : ∀ s r : Fin 4, (r + 2 = s ∨ r + 2 = s + 1) ↔ ¬ (r = s ∨ r = s + 1)) M.s r

/-- A slot at the curl that is off the loop is beside it. -/
lemma eq_beside {y : (kinkPassing M).FreeSlot} (h : y.1.1 = M.crossing) :
    y.1 = (M.crossing, M.s + 2) ∨ y.1 = (M.crossing, M.s + 3) := by
  obtain ⟨⟨c, r⟩, hy⟩ := y
  obtain rfl : c = M.crossing := h
  have h₁ : r ≠ M.s := fun e => hy (.inl (by simp [e]))
  have h₂ : r ≠ M.s + 1 := fun e => hy (.inr (by
    rw [e, ← edge_loop M, D'.edge_edge]; simp))
  simp only [Prod.mk.injEq, true_and]
  exact (by decide : ∀ s r : Fin 4, r ≠ s → r ≠ s + 1 → r = s + 2 ∨ r = s + 3) M.s r h₁ h₂

/-- The slot beside the loop is off it. -/
lemma not_isEnd_beside : ¬ (kinkPassing M).IsEnd (D'.opposite (M.crossing, M.s)) :=
  fun h => ((kinkPassing M).isEnd_opposite _ (Finset.mem_singleton_self _)).1 h (.inl (by simp))

/-- First names for the free circles of the diagram without the curl, on the rounds at their
points. -/
theorem exists_firstNames_one :
    ∃ pt, (∀ a, ∃! z, (kinkPassing M).next.SameCycle ((kinkPassing M).firstName pt z) a) ∧
      ∀ i a, (kinkPassing M).next.SameCycle (pt i) a → ∃ z, z = kinkPoint M.crossing M.s i ∧
        pointMark D' (Sum.map Subtype.val id a) = pointMark D' z := by
  classical
  let P := kinkPassing M
  let side : P.FreeSlot := ⟨D'.opposite (M.crossing, M.s), not_isEnd_beside M⟩
  let pt : Fin D.numFreeCircles → P.FreeSlot ⊕ Fin D'.numFreeCircles := fun i =>
    if h : (i : ℕ) < D'.numFreeCircles then .inr ⟨i, h⟩ else .inl side
  -- how many free circles there are
  have hn : D'.numFreeCircles ≤ D.numFreeCircles ∧ D.numFreeCircles ≤ D'.numFreeCircles + 1 := by
    by_cases h : D'.edge (M.crossing, M.s + 2) = (M.crossing, M.s + 3)
    · have := M.isKink.numFreeCircles_of_loop M.isErasure h; omega
    · have := M.isKink.numFreeCircles_eq M.isErasure h; omega
  have hloop : ∀ i : Fin D.numFreeCircles, ¬ (i : ℕ) < D'.numFreeCircles →
      D'.edge (M.crossing, M.s + 2) = (M.crossing, M.s + 3) := fun i hi => by
    by_contra h
    have := M.isKink.numFreeCircles_eq M.isErasure h
    have := i.isLt
    omega
  have hoff : ∀ x : Fin D.numCrossings × Fin 4, (P.oldFree x).1.1 ≠ M.crossing := fun x h =>
    P.oldSlot_fst_not_mem x (Finset.mem_singleton.2 h)
  -- the round of the strand beside the loop stays at the curl if that closes up
  have hround : D'.edge (M.crossing, M.s + 2) = (M.crossing, M.s + 3) → ∀ a,
      P.next.SameCycle (.inl side) a → ∃ w : P.FreeSlot, a = .inl w ∧ w.1.1 = M.crossing := by
    intro hl a h
    have hstay : ∀ r, (D'.edge (M.crossing, r)).1 = M.crossing := fun r => by
      have hr : r = M.s ∨ r = M.s + 1 ∨ r = M.s + 2 ∨ r = M.s + 3 := by
        generalize M.s = s
        revert r s; decide
      rcases hr with rfl | rfl | rfl | rfl
      · exact congrArg Prod.fst M.isKink
      · rw [← edge_loop M, D'.edge_edge]
      · rw [hl]
      · rw [← hl, D'.edge_edge]
    obtain ⟨w, rfl, hw⟩ := P.rel_of_sameCycle_inl (Setoid.ker fun z => z.1 = M.crossing)
      (fun y => propext ⟨fun h => by
          rw [show y.1 = (M.crossing, y.1.2) from Prod.ext h rfl]; exact hstay _,
        fun h => by
          rw [← D'.edge_edge y.1, show D'.edge y.1 = (M.crossing, _) from Prod.ext h rfl]
          exact hstay _⟩)
      (fun y => propext (by
        by_cases hy : y.1.1 ∈ P.erased
        · refine iff_of_true (Finset.mem_singleton.1 hy) ?_
          rw [P.beyond_of_mem hy]
          exact Finset.mem_singleton.1 (P.fst_partner y hy)
        · obtain ⟨x, rfl⟩ := P.exists_oldFree hy
          rw [P.beyond_oldFree]
          exact iff_of_false (hoff x) (hoff _))) h
    exact ⟨w, rfl, (iff_of_eq hw).1 rfl⟩
  have hpt : ∀ (i : Fin D.numFreeCircles) a, P.next.SameCycle (pt i) a →
      (∃ g : Fin D'.numFreeCircles, (g : ℕ) = i ∧ a = .inr g) ∨
        ¬ (i : ℕ) < D'.numFreeCircles ∧ ∃ w : P.FreeSlot, a = .inl w ∧ w.1.1 = M.crossing := by
    intro i a h
    simp only [pt] at h
    split at h
    · exact .inl ⟨_, rfl, P.eq_of_sameCycle_inr h⟩
    · rename_i hi
      exact .inr ⟨hi, hround (hloop i hi) a h⟩
  refine ⟨pt, Passing.existsUnique_firstName (fun i j h => ?_) (fun i x h => ?_) (fun a h => ?_),
    fun i a h => ?_⟩
  · refine Fin.ext ?_
    rcases hpt i _ h with ⟨g, hg, e⟩ | ⟨hi, w, e, -⟩ <;> simp only [pt] at e <;> split at e
    · rw [← hg, ← congrArg Fin.val (Sum.inr.inj e)]
    · exact absurd e Sum.inl_ne_inr
    · exact absurd e Sum.inr_ne_inl
    · have := i.isLt
      have := j.isLt
      omega
  · rcases hpt i _ h with ⟨g, -, e⟩ | ⟨-, w, e, hw⟩
    · exact absurd e Sum.inl_ne_inr
    · exact hoff x (Sum.inl.inj e ▸ hw)
  · rcases a with y | g
    · have hy : y.1.1 = M.crossing := by
        by_contra hy
        obtain ⟨x, rfl⟩ := P.exists_oldFree (fun hm => hy (Finset.mem_singleton.1 hm))
        exact h x (.refl _ _)
      have hy' : (P.across y).1.1 = M.crossing := by
        by_contra hy'
        obtain ⟨x, hx⟩ := P.exists_oldFree (y := P.across y)
          (fun hm => hy' (Finset.mem_singleton.1 hm))
        exact h x (hx ▸ P.sameCycle_across y)
      have hne : y.1 ≠ (P.across y).1 := (D'.edge_ne y.1).symm
      have hl : D'.edge (M.crossing, M.s + 2) = (M.crossing, M.s + 3) := by
        rcases eq_beside M hy with e | e <;> rcases eq_beside M hy' with e' | e' <;>
          change D'.edge y.1 = _ at e'
        · exact absurd (e.trans e'.symm) hne
        · rwa [e] at e'
        · rw [← e', D'.edge_edge, e]
        · exact absurd (e.trans e'.symm) hne
      have hsucc := M.isKink.numFreeCircles_of_loop M.isErasure hl
      refine ⟨⟨D'.numFreeCircles, by omega⟩, ?_⟩
      simp only [pt]
      rw [dif_neg (lt_irrefl _)]
      rcases eq_beside M hy with e | e
      · rw [show side = y from Subtype.ext e.symm]
      · rw [show side = P.across y from Subtype.ext (by
          show (M.crossing, M.s + 2) = D'.edge y.1
          rw [e, ← hl, D'.edge_edge])]
        exact (P.sameCycle_across y).symm
    · refine ⟨⟨g, lt_of_lt_of_le g.isLt hn.1⟩, ?_⟩
      simp only [pt]
      rw [dif_pos g.isLt]
  · refine ⟨_, rfl, ?_⟩
    rcases hpt i a h with ⟨g, hg, rfl⟩ | ⟨hi, w, rfl, hw⟩
    · rw [kinkPoint, dif_pos (hg ▸ g.isLt)]
      simp only [pointMark, Sum.map_inr, id_eq, Sum.elim_inr, Sum.inr.injEq]
      exact Fin.ext hg
    · rw [kinkPoint, dif_neg hi]
      show markAt D' w.1 = markAt D' (M.crossing, M.s + 2)
      rcases eq_beside M hw with e | e
      · rw [e]
      · rw [e, ← hloop i hi, markAt_edge]

variable {pt : Fin D.numFreeCircles → (kinkPassing M).FreeSlot ⊕ Fin D'.numFreeCircles}
  (hbase : ∀ a, ∃! z, (kinkPassing M).next.SameCycle ((kinkPassing M).firstName pt z) a)

/-- The replacement of a curl with given first names. -/
abbrev kinkReplacement : DiagramMatching D D' :=
  ((kinkPassing M).replacement (sides := [(M.crossing, M.s)]) (fun _ => Iff.rfl) hbase).toLocal

/-- The replacement of a curl is that of the first move. -/
theorem isMove_kinkReplacement
    (hpoint : ∀ i a, (kinkPassing M).next.SameCycle (pt i) a →
      ∃ z, z = kinkPoint M.crossing M.s i ∧
        pointMark D' (Sum.map Subtype.val id a) = pointMark D' z) :
    (kinkReplacement M hbase).IsMove (.one M) :=
  (kinkPassing M).isPrescribed_replacement (fun _ => Iff.rfl) hbase hpoint (List.nodup_singleton _)
    fun z hz => by
      rw [List.mem_singleton] at hz
      simp only [hz, List.mem_singleton]
      exact D'.edge_ne _

/-- A first move has a replacement. -/
theorem exists_isMove_one : ∃ L : DiagramMatching D D', L.IsMove (.one M) :=
  have ⟨_, hbase, hpoint⟩ := exists_firstNames_one M
  ⟨_, isMove_kinkReplacement M hbase hpoint⟩

end Kink

section Bigon

variable (M : ReidemeisterTwoData D D')

/-- The slots at the ends of the sides of a bigon. -/
lemma isSideEnd_bigon_iff (y : Fin D'.numCrossings × Fin 4) :
    IsSideEnd [(M.crossingA, M.s), (M.crossingA, M.s + 3)] y ↔
      (y.1 = M.crossingA ∧ (y.2 = M.s ∨ y.2 = M.s + 3)) ∨
        (y.1 = M.crossingB ∧ (y.2 = M.t ∨ y.2 = M.t + 1)) := by
  have h₁ : D'.edge (M.crossingA, M.s) = (M.crossingB, M.t) := M.isBigon.2.1
  have h₂ : D'.edge (M.crossingA, M.s + 3) = (M.crossingB, M.t + 1) := M.isBigon.2.2.1
  have key : ∀ z w, D'.edge z = w → (D'.edge y = z ↔ y = w) := fun z w h =>
    ⟨fun e => by rw [← h, ← e, D'.edge_edge], fun e => by rw [e, ← h, D'.edge_edge]⟩
  simp only [IsSideEnd, List.mem_cons, List.not_mem_nil, or_false, key _ _ h₁, key _ _ h₂,
    Prod.ext_iff]
  constructor
  · rintro ((⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩))
    exacts [.inl ⟨a, .inl b⟩, .inl ⟨a, .inr b⟩, .inr ⟨a, .inl b⟩, .inr ⟨a, .inr b⟩]
  · rintro (⟨a, b | b⟩ | ⟨a, b | b⟩)
    exacts [.inl (.inl ⟨a, b⟩), .inl (.inr ⟨a, b⟩), .inr (.inl ⟨a, b⟩), .inr (.inr ⟨a, b⟩)]

/-- The strands through a bigon pass its sides. -/
def bigonPassing : Passing D D' where
  erased := {M.crossingA, M.crossingB}
  old := M.old
  isErasure := M.isErasure
  isPositive_eq c := (M.isPositive_eq c).symm
  IsEnd := IsSideEnd [(M.crossingA, M.s), (M.crossingA, M.s + 3)]
  isEnd_edge := isSideEnd_edge
  fst_mem y h := by
    rcases (isSideEnd_bigon_iff M y).1 h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  isEnd_opposite := by
    rintro ⟨c, r⟩ hc
    have hne : M.crossingA ≠ M.crossingB := M.isBigon.1
    rw [isSideEnd_bigon_iff, isSideEnd_bigon_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [UnorientedDiagram.opposite]
    rcases hc with rfl | rfl
    · simp only [true_and, hne, false_and, or_false]
      generalize M.s = s
      revert r s
      decide
    · simp only [true_and, hne.symm, false_and, false_or]
      generalize M.t = t
      revert r t
      decide

/-- At a bigon the smoothing that gives back the smaller diagram puts ends of sides in the place of
slots off them, and following it twice round a side is straight passage. -/
lemma smoothPartner_bigon (y : Fin D'.numCrossings × Fin 4) (hy : y.1 ∈ (bigonPassing M).erased) :
    ((bigonPassing M).IsEnd (D'.smoothPartner {M.crossingB} y) ↔ ¬ (bigonPassing M).IsEnd y) ∧
      (¬ (bigonPassing M).IsEnd y →
        D'.smoothPartner {M.crossingB} (D'.edge (D'.smoothPartner {M.crossingB} y)) =
          D'.opposite (D'.edge (D'.opposite y))) := by
  have hne : M.crossingA ≠ M.crossingB := M.isBigon.1
  have h₁ : D'.edge (M.crossingA, M.s) = (M.crossingB, M.t) := M.isBigon.2.1
  have h₂ : D'.edge (M.crossingA, M.s + 3) = (M.crossingB, M.t + 1) := M.isBigon.2.2.1
  have h₁' : D'.edge (M.crossingB, M.t) = (M.crossingA, M.s) := by rw [← h₁, D'.edge_edge]
  have h₂' : D'.edge (M.crossingB, M.t + 1) = (M.crossingA, M.s + 3) := by rw [← h₂, D'.edge_edge]
  have ht : (M.t : ℕ) % 2 = 0 := M.isBigon.2.2.2.symm.trans M.s_even
  have hA : ∀ u : Fin 4, D'.smoothPartner {M.crossingB} (M.crossingA, u) =
      (M.crossingA, ![1, 0, 3, 2] u) := fun u => by
    simp [smoothPartner, hne]
  have hB : ∀ u : Fin 4, D'.smoothPartner {M.crossingB} (M.crossingB, u) =
      (M.crossingB, ![3, 2, 1, 0] u) := fun u => by
    simp [smoothPartner]
  have keyA : ∀ s : Fin 4, (s : ℕ) % 2 = 0 → ∀ r : Fin 4,
      ((![1, 0, 3, 2] r : Fin 4) = s ∨ (![1, 0, 3, 2] r : Fin 4) = s + 3 ↔
        ¬ (r = s ∨ r = s + 3)) ∧
      (¬ (r = s ∨ r = s + 3) →
        ((![1, 0, 3, 2] r : Fin 4) = s ∧ r + 2 = s + 3) ∨
          ((![1, 0, 3, 2] r : Fin 4) = s + 3 ∧ r + 2 = s)) := by decide
  have keyB : ∀ t : Fin 4, (t : ℕ) % 2 = 0 → ∀ r : Fin 4,
      ((![3, 2, 1, 0] r : Fin 4) = t ∨ (![3, 2, 1, 0] r : Fin 4) = t + 1 ↔
        ¬ (r = t ∨ r = t + 1)) ∧
      (¬ (r = t ∨ r = t + 1) →
        ((![3, 2, 1, 0] r : Fin 4) = t ∧ r + 2 = t + 1) ∨
          ((![3, 2, 1, 0] r : Fin 4) = t + 1 ∧ r + 2 = t)) := by decide
  have outA : ∀ s : Fin 4, (s : ℕ) % 2 = 0 → (![1, 0, 3, 2] s : Fin 4) = s + 3 + 2 ∧
      (![1, 0, 3, 2] (s + 3) : Fin 4) = s + 2 := by decide
  have outB : ∀ t : Fin 4, (t : ℕ) % 2 = 0 → (![3, 2, 1, 0] t : Fin 4) = t + 1 + 2 ∧
      (![3, 2, 1, 0] (t + 1) : Fin 4) = t + 2 := by decide
  obtain ⟨c, r⟩ := y
  simp only [bigonPassing, Finset.mem_insert, Finset.mem_singleton] at hy
  simp only [bigonPassing, isSideEnd_bigon_iff]
  rcases hy with rfl | rfl
  · rw [hA]
    simp only [true_and, hne, false_and, or_false]
    refine ⟨(keyA _ M.s_even r).1, fun h => ?_⟩
    rcases (keyA _ M.s_even r).2 h with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e, h₁, hB, show D'.opposite (M.crossingA, r) = (M.crossingA, M.s + 3) from
        congrArg (Prod.mk _) e', h₂, (outB _ ht).1]
      rfl
    · rw [e, h₂, hB, show D'.opposite (M.crossingA, r) = (M.crossingA, M.s) from
        congrArg (Prod.mk _) e', h₁, (outB _ ht).2]
      rfl
  · rw [hB]
    simp only [true_and, hne.symm, false_and, false_or]
    refine ⟨(keyB _ ht r).1, fun h => ?_⟩
    rcases (keyB _ ht r).2 h with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e, h₁', hA, show D'.opposite (M.crossingB, r) = (M.crossingB, M.t + 1) from
        congrArg (Prod.mk _) e', h₂', (outA _ M.s_even).1]
      rfl
    · rw [e, h₂', hA, show D'.opposite (M.crossingB, r) = (M.crossingB, M.t) from
        congrArg (Prod.mk _) e', h₁', (outA _ M.s_even).2]
      rfl

/-- First names for the free circles of the diagram without the bigon, on the rounds at their
points. -/
theorem exists_firstNames_two :
    ∃ pt, (∀ a, ∃! z, (bigonPassing M).next.SameCycle ((bigonPassing M).firstName pt z) a) ∧
      ∀ i a, (bigonPassing M).next.SameCycle (pt i) a → ∃ z,
        markedCircle z {M.crossingB} = markedCircle (M.freeCircle i) {M.crossingB} ∧
        pointMark D' (Sum.map Subtype.val id a) = pointMark D' z := by
  classical
  let P := bigonPassing M
  let B : Finset (Fin D'.numCrossings) := {M.crossingB}
  let ρ := D'.smoothPartner B
  have hρ : ∀ y, P.IsEnd y → ¬ P.IsEnd (ρ y) := fun y hy h =>
    (smoothPartner_bigon M y (P.fst_mem y hy)).1.1 h hy
  let circle : P.FreeSlot ⊕ Fin D'.numFreeCircles → D'.Circle B := fun a =>
    markedCircle (Sum.map Subtype.val id a) B
  let pt : Fin D.numFreeCircles → P.FreeSlot ⊕ Fin D'.numFreeCircles := fun i =>
    Sum.map (P.retract ρ hρ) id (M.freeCircle i)
  have hretract : ∀ y, D'.circleThrough B (P.retract ρ hρ y).1 = D'.circleThrough B y := fun y => by
    by_cases hy : P.IsEnd y
    · rw [Passing.retract_of_isEnd hy]
      exact D'.circleThrough_smoothPartner B y
    · rw [Passing.retract_of_not_isEnd hy]
  have hpt : ∀ i, circle (pt i) = markedCircle (M.freeCircle i) B := fun i => by
    simp only [circle, pt]
    rcases M.freeCircle i with y | g
    · exact hretract y
    · rfl
  let Avoids : D'.Circle B → Prop := fun C => ∀ x, D'.circleThrough B (P.oldFree x).1 ≠ C
  have havoid : ∀ i, Avoids (markedCircle (M.freeCircle i) B) := fun i x =>
    (M.freeCircle_range _).1 ⟨i, rfl⟩ x.1 x.2
  -- a round off the old crossings lies on one circle
  have hround : ∀ a a', P.next.SameCycle a a' → Avoids (circle a) → circle a' = circle a := by
    intro a a' h ha
    rcases a with y | g
    swap
    · rw [P.eq_of_sameCycle_inr h]
    let r : Setoid (Fin D'.numCrossings × Fin 4) := Setoid.ker fun z =>
      if Avoids (D'.circleThrough B z) then some (D'.circleThrough B z) else none
    have hstep : ∀ z w, D'.circleThrough B z = D'.circleThrough B w → r z w := fun z w e => by
      show ite _ _ _ = ite _ _ _
      rw [e]
    obtain ⟨w, rfl, hw⟩ := P.rel_of_sameCycle_inl r
      (fun z => hstep _ _ (D'.circleThrough_edge B z.1).symm) (fun z => by
        by_cases hz : z.1.1 ∈ P.erased
        · refine hstep _ _ ?_
          rw [P.beyond_of_mem hz, ← (smoothPartner_bigon M z.1 hz).2 z.2,
            D'.circleThrough_smoothPartner, D'.circleThrough_edge, D'.circleThrough_smoothPartner]
        · obtain ⟨x, rfl⟩ := P.exists_oldFree hz
          rw [P.beyond_oldFree]
          show ite _ _ _ = ite _ _ _
          rw [if_neg fun H => H x rfl, if_neg fun H => H _ rfl]) h
    change (if Avoids (D'.circleThrough B y.1) then some (D'.circleThrough B y.1) else none) =
      ite _ _ _ at hw
    rw [if_pos (show Avoids (D'.circleThrough B y.1) from ha)] at hw
    split at hw
    · exact (Option.some.inj hw).symm
    · cases hw
  -- a circle is one round, unless it meets an old crossing
  have hsame : ∀ y z : P.FreeSlot, D'.circleThrough B y.1 = D'.circleThrough B z.1 →
      (∃ x, P.next.SameCycle (.inl y) (.inl (P.oldFree x))) ∨
        P.next.SameCycle (.inl y) (.inl z) := by
    intro y z h
    let S := generatedSetoid D'.edge fun u => if u.1 ∈ P.erased then ρ u else u
    let meets : (Fin D'.numCrossings × Fin 4) → Prop := fun u => ∃ x, S u (P.oldSlot x)
    have key : ∀ {u v}, D'.stateSetoid B u v → (meets u ∧ meets v) ∨ S u v := by
      intro u v huv
      induction huv with
      | rel u v e =>
        rcases e with rfl | rfl
        · exact .inr (.rel _ _ (.inl rfl))
        · by_cases hu : u.1 ∈ P.erased
          · exact .inr (.rel _ _ (.inr (if_pos hu)))
          · obtain ⟨x, hx⟩ := (P.isErasure.mem_range_map u).2 hu
            have hu' : (D'.smoothPartner B u).1 ∉ P.erased := hu
            obtain ⟨x', hx'⟩ := (P.isErasure.mem_range_map _).2 hu'
            exact .inl ⟨⟨x, hx ▸ Setoid.refl' _ _⟩, ⟨x', hx' ▸ Setoid.refl' _ _⟩⟩
      | refl u => exact .inr (Setoid.refl' _ _)
      | symm u v _ ih => exact ih.imp (fun h => ⟨h.2, h.1⟩) fun h => Setoid.symm' _ h
      | trans u v w _ _ ih ih' =>
        rcases ih with ⟨hu, hv⟩ | huv <;> rcases ih' with ⟨hv', hw⟩ | hvw
        · exact .inl ⟨hu, hw⟩
        · obtain ⟨x, hx⟩ := hv
          exact .inl ⟨hu, x, Setoid.trans' _ (Setoid.symm' _ hvw) hx⟩
        · obtain ⟨x, hx⟩ := hv'
          exact .inl ⟨⟨x, Setoid.trans' _ huv hx⟩, hw⟩
        · exact .inr (Setoid.trans' _ huv hvw)
    have hcycle : ∀ {u v}, S u v → P.next.SameCycle (.inl (P.retract ρ hρ u))
        (.inl (P.retract ρ hρ v)) := fun h =>
      P.sameCycle_retract ρ (D'.smoothPartner_involutive B) (fun _ => rfl)
        (fun u hu => (smoothPartner_bigon M u hu).1)
        (fun u hu hu' => (smoothPartner_bigon M u hu).2 hu') h
    rcases key ((D'.circleThrough_eq_iff B).1 h) with ⟨⟨x, hx⟩, -⟩ | hs
    · refine .inl ⟨x, ?_⟩
      have := hcycle hx
      rw [Passing.retract_of_not_isEnd y.2,
        Passing.retract_of_not_isEnd (y := P.oldSlot x) (P.oldFree x).2] at this
      exact this
    · refine .inr ?_
      have := hcycle hs
      rwa [Passing.retract_of_not_isEnd y.2, Passing.retract_of_not_isEnd z.2] at this
  have hof_circle : ∀ a a', circle a = circle a' →
      (∀ x, ¬ P.next.SameCycle a (.inl (P.oldFree x))) → P.next.SameCycle a a' := by
    intro a a' h ha
    rcases a with y | g <;> rcases a' with z | g'
    · exact (hsame y z h).resolve_left fun ⟨x, hx⟩ => ha x hx
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · obtain rfl : g = g' := Sum.inr.inj h
      exact .refl _ _
  refine ⟨pt, Passing.existsUnique_firstName (fun i j h => ?_) (fun i x h => ?_) (fun a h => ?_),
    fun i a h => ?_⟩
  · refine M.freeCircle_injective ?_
    show markedCircle (M.freeCircle i) B = markedCircle (M.freeCircle j) B
    rw [← hpt, ← hpt, hround _ _ h (hpt i ▸ havoid i)]
  · exact havoid i x ((hround _ _ h (hpt i ▸ havoid i)).trans (hpt i))
  · have havoida : Avoids (circle a) := by
      intro x hx
      rcases a with y | g
      · rcases hsame y (P.oldFree x) hx.symm with ⟨x', hx'⟩ | hx'
        exacts [h x' hx', h x hx']
      · exact absurd hx Sum.inl_ne_inr
    obtain ⟨i, hi⟩ := (M.freeCircle_range (circle a)).2 fun c k => havoida (c, k)
    exact ⟨i, (hof_circle a (pt i) (hi.symm.trans (hpt i).symm) h).symm⟩
  · exact ⟨Sum.map Subtype.val id a,
      (hround _ _ h (hpt i ▸ havoid i)).trans (hpt i), rfl⟩

variable {pt : Fin D.numFreeCircles → (bigonPassing M).FreeSlot ⊕ Fin D'.numFreeCircles}
  (hbase : ∀ a, ∃! z, (bigonPassing M).next.SameCycle ((bigonPassing M).firstName pt z) a)

/-- The replacement of a bigon with given first names. -/
abbrev bigonReplacement : DiagramMatching D D' :=
  ((bigonPassing M).replacement (sides := [(M.crossingA, M.s), (M.crossingA, M.s + 3)])
    (fun _ => Iff.rfl) hbase).toLocal

/-- The replacement of a bigon is that of the second move. -/
theorem isMove_bigonReplacement
    (hpoint : ∀ i a, (bigonPassing M).next.SameCycle (pt i) a → ∃ z,
      markedCircle z {M.crossingB} = markedCircle (M.freeCircle i) {M.crossingB} ∧
        pointMark D' (Sum.map Subtype.val id a) = pointMark D' z) :
    (bigonReplacement M hbase).IsMove (.two M) :=
  (bigonPassing M).isPrescribed_replacement (fun _ => Iff.rfl) hbase hpoint
    (by
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true, Prod.mk.injEq, true_and]
      generalize M.s = s
      revert s
      decide)
    fun z hz => by
      have hne : M.crossingA ≠ M.crossingB := M.isBigon.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl
      · rw [show D'.edge (M.crossingA, M.s) = (M.crossingB, M.t) from M.isBigon.2.1]
        simp [hne.symm]
      · rw [show D'.edge (M.crossingA, M.s + 3) = (M.crossingB, M.t + 1) from M.isBigon.2.2.1]
        simp [hne.symm]

/-- A second move has a replacement. -/
theorem exists_isMove_two : ∃ L : DiagramMatching D D', L.IsMove (.two M) :=
  have ⟨_, hbase, hpoint⟩ := exists_firstNames_two M
  ⟨_, isMove_bigonReplacement M hbase hpoint⟩

end Bigon

end Canon.LinkHomology.KhovanovRozansky
