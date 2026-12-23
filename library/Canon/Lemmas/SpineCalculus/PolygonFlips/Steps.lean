/-
Steps of homotopies of flip sequences.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Sequences

/-!
# Steps of homotopies

Both sequences of a step of a homotopy are sequences of flips as soon as one is, since the five
triangulations of a pentagon are joined in a circle by flips.  In a square the two flips have
quadrilaterals without a common triangle, and the other order has the same quadrilaterals.

## Main results

* `SpineCalculus.PolygonFlips.IsPentagon.isFlip`: the five flips of a pentagon.
* `SpineCalculus.PolygonFlips.HomotopyStep.isChain_iff`: steps keep sequences of flips.
* `SpineCalculus.PolygonFlips.IsSquare.flipPoints_eq`, `card_flipPoints_inter_lt`: the square.
-/

open Finset

namespace SpineCalculus.PolygonFlips

variable {ι : Type*} [DecidableEq ι]

/-- Flipping the first diagonal of a fan gives the fan at its fourth point. -/
theorem isFlip_fan {a b c d e : ι} {X : Triangles ι} (hn : [a, b, c, d, e].Nodup)
    (hX : Disjoint X (fan a b c d e ∪ fan d e a b c)) :
    IsFlip (fan a b c d e ∪ X) (fan d e a b c ∪ X) := by
  have e1 : ({d, e, a} : Finset ι) = {a, d, e} := by ext; simp; tauto
  have e2 : ({d, a, b} : Finset ι) = {a, b, d} := by ext; simp; tauto
  have e3 : ({d, b, c} : Finset ι) = {b, c, d} := by ext; simp; tauto
  simp only [fan, e1, e2, e3, disjoint_union_right, disjoint_insert_right,
    disjoint_singleton_right] at hX ⊢
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn
  have hne : ∀ {s t : Finset ι}, e ∈ s → e ∉ t → t ≠ s := fun h h' e' => h' (e' ▸ h)
  refine ⟨a, b, c, d, insert {a, d, e} X, ?_, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    tauto
  · simp only [disjoint_insert_right, disjoint_singleton_right, mem_insert, not_or]
    refine ⟨⟨hne ?_ ?_, ?_⟩, ⟨hne ?_ ?_, ?_⟩, ⟨hne ?_ ?_, ?_⟩, ⟨hne ?_ ?_, ?_⟩⟩
    all_goals first
      | tauto
      | (simp only [mem_insert, mem_singleton, not_or]; grind)
  · ext
    simp only [mem_insert, mem_union, mem_singleton]
    tauto
  · ext
    simp only [mem_insert, mem_union, mem_singleton]
    tauto

/-- The five triangulations of a pentagon are joined by flips. -/
theorem IsPentagon.isFlip {A B C D E : Triangles ι} (h : IsPentagon A B C D E) :
    (IsFlip A B ∧ IsFlip B C) ∧ IsFlip A D ∧ IsFlip D E ∧ IsFlip E C := by
  obtain ⟨a, b, c, d, e, X, hn, hX, rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [disjoint_union_right] at hX
  have hf : ∀ {p q r s t : ι}, [p, q, r, s, t].Nodup → Disjoint X (fan p q r s t) →
      Disjoint X (fan s t p q r) → IsFlip (fan p q r s t ∪ X) (fan s t p q r ∪ X) :=
    fun hn h h' => isFlip_fan hn (disjoint_union_right.2 ⟨h, h'⟩)
  have hr : ∀ n, ([a, b, c, d, e].rotate n).Nodup := fun n => List.nodup_rotate.2 hn
  obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩ := hX
  exact ⟨⟨hf hn hA hB, hf (hr 3) hB hC⟩, (hf (hr 2) hD hA).symm, (hf (hr 4) hE hD).symm,
    (hf (hr 1) hC hE).symm⟩

/-- The two ways of a square consist of flips. -/
theorem IsSquare.isFlip {A B C D : Triangles ι} (h : IsSquare A B C D) :
    (IsFlip A B ∧ IsFlip B D) ∧ IsFlip A C ∧ IsFlip C D := by
  obtain ⟨P, P', Q, Q', hP, hQ, hd, rfl, rfl, rfl, rfl⟩ := h
  simp only [disjoint_union_left, disjoint_union_right] at hd
  obtain ⟨⟨hPQ, hP'Q⟩, hPQ', hP'Q'⟩ := hd
  refine ⟨⟨hP.union ?_, ?_⟩, ?_, hP.union ?_⟩
  · exact disjoint_union_left.2 ⟨hPQ, hP'Q⟩
  · rw [union_comm P', union_comm P']
    exact hQ.union (disjoint_union_left.2 ⟨hP'Q.symm, hP'Q'.symm⟩)
  · rw [union_comm P, union_comm P]
    exact hQ.union (disjoint_union_left.2 ⟨hPQ.symm, hPQ'.symm⟩)
  · exact disjoint_union_left.2 ⟨hPQ', hP'Q'⟩

/-- **Steps of homotopies keep sequences of flips.** -/
theorem HomotopyStep.isChain_iff {p q : List (Triangles ι)} (h : HomotopyStep p q) :
    (List.IsChain IsFlip p ↔ List.IsChain IsFlip q) ∧ p.head? = q.head? ∧
      p.getLast? = q.getLast? := by
  cases h with
  | @back A B l r hf =>
    refine ⟨?_, by cases l <;> rfl, by simp [List.getLast?_append, List.getLast?_cons_cons]⟩
    have hs := fun m => List.isChain_split (R := IsFlip) (l₁ := l) (c := A) (l₂ := m)
    rw [hs (B :: A :: r), hs r]
    simp only [List.isChain_cons_cons, hf, hf.symm, true_and]
  | @square A B C D l r hsq =>
    refine ⟨?_, by cases l <;> rfl, by simp [List.getLast?_append, List.getLast?_cons_cons]⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsq.isFlip
    have hs := fun m => List.isChain_split (R := IsFlip) (l₁ := l) (c := A) (l₂ := m)
    rw [hs (B :: D :: r), hs (C :: D :: r)]
    simp only [List.isChain_cons_cons, h1, h2, h3, h4, true_and]
  | @pentagon A B C D E l r hp =>
    refine ⟨?_, by cases l <;> rfl, by simp [List.getLast?_append, List.getLast?_cons_cons]⟩
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hp.isFlip
    have hs := fun m => List.isChain_split (R := IsFlip) (l₁ := l) (c := A) (l₂ := m)
    rw [hs (B :: C :: r), hs (D :: E :: C :: r)]
    simp only [List.isChain_cons_cons, h1, h2, h3, h4, h5, true_and]

/-- Three points of a flip form one of its four triangles. -/
theorem IsFlip.mem_of_subset_flipPoints {A A' : Triangles ι} (h : IsFlip A A') {t : Finset ι}
    (ht : #(t) = 3) (hsub : t ⊆ flipPoints A A') : t ∈ A ∪ A' := by
  obtain ⟨a, b, c, d, X, hn, -, rfl, rfl⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hn
  have hV : t ⊆ ({a, b, c, d} : Finset ι) := fun x hx => by
    obtain ⟨T, hT, hxT⟩ := mem_biUnion.1 (hsub hx)
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton, not_or] at hT
    obtain ⟨(rfl | rfl) | hTX, hno⟩ := hT
    · revert hxT; simp only [id_eq, mem_insert, mem_singleton]; tauto
    · revert hxT; simp only [id_eq, mem_insert, mem_singleton]; tauto
    · exact absurd hTX hno.2
  have hc : #({a, b, c, d} : Finset ι) = 4 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had]),
      card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
  obtain ⟨x, hx⟩ := card_eq_one.1
    (show #(({a, b, c, d} : Finset ι) \ t) = 1 by rw [card_sdiff_of_subset hV, hc, ht])
  have hte : t = ({a, b, c, d} : Finset ι).erase x := by
    rw [erase_eq, ← hx, sdiff_sdiff_self_left, inter_eq_right.2 hV]
  have hxm : x ∈ ({a, b, c, d} : Finset ι) := (mem_sdiff.1 (hx ▸ mem_singleton_self x)).1
  simp only [mem_insert, mem_singleton] at hxm
  simp only [mem_union, mem_insert, mem_singleton]
  rcases hxm with rfl | rfl | rfl | rfl
  · exact .inr (.inl (.inr (hte.trans (by ext; simp; grind))))
  · exact .inl (.inl (.inr (hte.trans (by ext; simp; grind))))
  · exact .inr (.inl (.inl (hte.trans (by ext; simp; grind))))
  · exact .inl (.inl (.inl (hte.trans (by ext; simp; grind))))

/-- The two ways of a square have the same quadrilaterals in the other order. -/
theorem IsSquare.flipPoints_eq {A B C D : Triangles ι} (h : IsSquare A B C D) :
    flipPoints A B = flipPoints C D ∧ flipPoints B D = flipPoints A C := by
  obtain ⟨P, P', Q, Q', -, -, hd, rfl, rfl, rfl, rfl⟩ := h
  simp only [disjoint_union_left, disjoint_union_right] at hd
  obtain ⟨⟨hPQ, hP'Q⟩, hPQ', -⟩ := hd
  constructor
  · rw [flipPoints_union hPQ.symm, flipPoints_union hPQ'.symm]
  · rw [union_comm P', union_comm P', union_comm P, union_comm P, flipPoints_union hP'Q,
      flipPoints_union hPQ]

/-- The quadrilaterals of a square have at most two common points. -/
theorem IsSquare.card_flipPoints_inter_lt {A B C D : Triangles ι} (h : IsSquare A B C D) :
    #(flipPoints A B ∩ flipPoints B D) < 3 := by
  obtain ⟨P, P', Q, Q', hP, hQ, hd, rfl, rfl, rfl, rfl⟩ := h
  have hd' := hd
  simp only [disjoint_union_left, disjoint_union_right] at hd'
  rw [flipPoints_union hd'.1.1.symm, union_comm P', union_comm P',
    flipPoints_union hd'.1.2]
  refine Nat.lt_of_not_le fun h3 => ?_
  obtain ⟨t, ht, htc⟩ := exists_subset_card_eq h3
  exact disjoint_left.1 hd (hP.mem_of_subset_flipPoints htc (ht.trans inter_subset_left))
    (hQ.mem_of_subset_flipPoints htc (ht.trans inter_subset_right))

end SpineCalculus.PolygonFlips
