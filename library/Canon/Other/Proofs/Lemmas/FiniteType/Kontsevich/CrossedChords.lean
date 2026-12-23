import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.PairingDiagram
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.TwoChords

/-!
# Two crossed chords

The functional on unframed diagrams of order two that reads the coefficient of two crossed chords,
and its value on the diagrams of pairings.
-/

noncomputable section

open Set

namespace Canon.Kontsevich

open FiniteType

/-- The diagram of two crossed chords. -/
def crossedChords : ChordDiagram Skeleton.circle 2 := ChordDiagram.mk TwoChords.crossed

/-- Whether a diagram consists of two crossed chords. -/
def crossedIndicator (D : ChordDiagram Skeleton.circle 2) : ℂ :=
  if D = crossedChords then 1 else 0

lemma fourTerm_crossedIndicator : SatisfiesFourTerm crossedIndicator := by
  rintro ⟨word, a, b, hab, hcount⟩
  obtain ⟨L, rfl⟩ : ∃ L, word = fun _ => L :=
    ⟨word (.inl 0), funext fun c => by
      rcases c with c | c
      · rw [Fin.fin_one_eq_zero c]
      · exact c.elim0⟩
  have hlen : L.length = 3 := by
    have h := (Multiset.sum_count_eq_card (s := Finset.univ) (m := (L : Multiset (Fin 2)))
      (by simp)).symm
    simp only [Multiset.coe_card, Multiset.coe_count, Fin.sum_univ_two] at h
    have h0 := hcount 0
    have h1 := hcount 1
    simp at h0 h1
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 hlen
  have key : ∀ (x y z a b : Fin 2) (hab : a ≠ b)
      (h : ∀ d, ∑ _c : Skeleton.circle.Component, [x, y, z].count d = if d = b then 1 else 2),
      let T : FourTermData Skeleton.circle 2 := ⟨fun _ => [x, y, z], a, b, hab, h⟩
      ∑ p ∈ T.fixedEnds, ((if T.insertAfter p = crossedChords then (1 : ℤ) else 0) -
        if T.insertBefore p = crossedChords then 1 else 0) = 0 := by
    decide +kernel
  have h := congrArg (fun k : ℤ => (k : ℂ)) (key x y z a b hab hcount)
  simp only [Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero] at h
  exact h

lemma not_hasIsolatedChord_crossed : ¬crossedChords.HasIsolatedChord := by
  intro hD
  obtain ⟨a, c, u, v, s, hc, hv⟩ := ChordDiagram.hasIsolatedChord_mk.1 hD
  rcases c with c | c
  swap; · exact c.elim0
  obtain ⟨k, hk⟩ := (hc : List.IsRotated _ _)
  have hlen := congrArg List.length hk
  simp [TwoChords.crossed] at hlen
  have hrot : ∀ k, [(0 : Fin 2), 1, 0, 1].rotate k = [0, 1, 0, 1] ∨
      [(0 : Fin 2), 1, 0, 1].rotate k = [1, 0, 1, 0] := fun k => by
    rw [← List.rotate_mod]
    have : k % [(0 : Fin 2), 1, 0, 1].length < 4 := Nat.mod_lt _ (by simp)
    generalize k % [(0 : Fin 2), 1, 0, 1].length = r at this
    interval_cases r <;> decide
  have h2 : ∀ b ∈ v, 2 ≤ v.length := fun b hb => (hv b hb).ge.trans List.count_le_length
  rcases hrot k with h | h <;>
    rw [show TwoChords.crossed.word (Sum.inl c) = [0, 1, 0, 1] from rfl, h] at hk <;>
    rcases u with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, u'⟩⟩⟩ <;>
    rcases v with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, v'⟩⟩⟩ <;>
    rcases s with _ | ⟨s₀, _ | ⟨s₁, _ | ⟨s₂, s'⟩⟩⟩ <;>
    simp at hlen hk h2 hv <;> omega

lemma oneTerm_crossedIndicator : SatisfiesOneTerm crossedIndicator := fun D hD => by
  refine if_neg ?_
  rintro rfl
  exact not_hasIsolatedChord_crossed hD

/-- The coefficient of two crossed chords. -/
def crossedCoeff : ChordSpace ℂ Skeleton.circle 2 →ₗ[ℂ] ℂ :=
  ChordSpace.lift crossedIndicator fourTerm_crossedIndicator oneTerm_crossedIndicator

open scoped Classical in
/-- The crossed coefficient of the diagram of a pairing by the order of the four parameters. -/
lemma crossedCoeff_pairingDiagram {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hP : Function.Injective (endpoints P)) (h0 : (P 0).1.2 < (P 0).2.2)
    (h1 : (P 1).1.2 < (P 1).2.2) :
    crossedCoeff (ChordSpace.ofDiagram ℂ (pairingDiagram P)) =
      if ((P 1).1.2 ∈ Ioo (P 0).1.2 (P 0).2.2 ↔ (P 1).2.2 ∈ Ioo (P 0).1.2 (P 0).2.2)
        then 0 else 1 := by
  rw [crossedCoeff, ChordSpace.lift_ofDiagram]
  split_ifs with h
  · refine oneTerm_crossedIndicator _ (hasIsolatedChord_pairingDiagram hP 0
      (Subsingleton.elim _ _) h0 fun i hi => ?_)
    obtain rfl : i = 1 := by omega
    simpa [Subsingleton.elim (P 1).1.1 (P 0).1.1, Subsingleton.elim (P 1).2.1 (P 0).1.1] using h
  · refine if_pos (ChordDiagram.mk_eq_mk.2 ?_)
    have hne : ∀ e e', e ≠ e' → (endpoints P e).2 ≠ (endpoints P e').2 := fun e e' he h' =>
      he (hP (Prod.ext (Subsingleton.elim _ _) h'))
    have e₁ := hne (0, false) (1, false) (by decide)
    have e₂ := hne (0, false) (1, true) (by decide)
    have e₃ := hne (0, true) (1, false) (by decide)
    have e₄ := hne (0, true) (1, true) (by decide)
    simp only [endpoints, if_true, Bool.false_eq_true, if_false] at e₁ e₂ e₃ e₄
    simp only [mem_Ioo] at h
    have hor : ((P 0).1.2 < (P 1).1.2 ∧ (P 1).1.2 < (P 0).2.2 ∧ (P 0).2.2 < (P 1).2.2) ∨
        ((P 1).1.2 < (P 0).1.2 ∧ (P 0).1.2 < (P 1).2.2 ∧ (P 1).2.2 < (P 0).2.2) := by grind
    rcases hor with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · refine ⟨Equiv.refl _, fun x => .of_eq ?_⟩
      rcases x with x | x
      swap; · exact x.elim0
      rw [pairingWord_word, sortedEnds_eq hP _ (L := [(0, false), (1, false), (0, true),
          (1, true)])]
      · rfl
      · intro e; simp [Subsingleton.elim (endpoints P e).1 x]; fin_cases e <;> simp
      · simp [endpoints]; grind
    · refine ⟨Equiv.swap 0 1, fun x => .of_eq ?_⟩
      rcases x with x | x
      swap; · exact x.elim0
      rw [pairingWord_word, sortedEnds_eq hP _ (L := [(1, false), (0, false), (1, true),
          (0, true)])]
      · simp [TwoChords.crossed]
      · intro e; simp [Subsingleton.elim (endpoints P e).1 x]; fin_cases e <;> simp
      · simp [endpoints]; grind

end Canon.Kontsevich
