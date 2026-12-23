import Canon.Other.Proofs.FiniteType.SingleChord
import Canon.Other.Proofs.FiniteType.DrinfeldKohno

/-!
# Single chords among chord diagrams on strands

The diagrams with one chord between two different strands satisfy the infinitesimal pure braid
relations among series of chord diagrams, so horizontal chord diagrams map to chord diagrams.
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {m : ℕ}

namespace FramedChordSpace

open ChordWord

theorem stack_eq_classOf {i j : ℕ} (w : ChordWord (Skeleton.strands m) (Fin i))
    (w' : ChordWord (Skeleton.strands m) (Fin j)) :
    stack (ofDiagram R (.mk w)) (ofDiagram R (.mk w')) = classOf R (i + j) (w.stack w').word := by
  rw [stack_ofDiagram, ChordDiagram.stack_mk]
  exact (classOf_word (w.stack w') (by simp)).symm

theorem stack_singleChord_disjoint {i j k l : Fin m} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) :
    stack (ofDiagram R (.mk (singleChord i j))) (ofDiagram R (.mk (singleChord k l))) =
      stack (ofDiagram R (.mk (singleChord k l))) (ofDiagram R (.mk (singleChord i j))) := by
  rw [stack_eq_classOf, stack_eq_classOf]
  refine classOf_congr (Equiv.sumComm _ _) fun c => .of_eq ?_
  rcases c with c | s
  · exact c.elim0
  · by_cases hi : s = i <;> by_cases hj : s = j <;> by_cases hk : s = k <;> by_cases hl : s = l <;>
      simp_all [ChordWord.stack, singleChord]

theorem singleChord_comm (i j : Fin m) :
    ofDiagram R (.mk (singleChord i j)) = ofDiagram R (.mk (singleChord j i)) := by
  refine congrArg _ (ChordDiagram.mk_eq_mk.2 ⟨Equiv.refl _, fun c => .of_eq ?_⟩)
  rcases c with c | s
  · exact c.elim0
  · by_cases hi : s = i <;> by_cases hj : s = j <;> simp_all [singleChord]

theorem stack_singleChord_fourTerm {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    stack (ofDiagram R (.mk (singleChord i j)))
        (ofDiagram R (.mk (singleChord i k)) + ofDiagram R (.mk (singleChord j k))) =
      stack (ofDiagram R (.mk (singleChord i k)) + ofDiagram R (.mk (singleChord j k)))
        (ofDiagram R (.mk (singleChord i j))) := by
  let word : (Skeleton.strands m).Component → List (Fin 2) := Sum.elim (fun c => c.elim0) fun s =>
    (if s = i then [0] else []) ++ (if s = j then [0] else []) ++ if s = k then [1] else []
  have hcount : ∀ b : Fin 2, ∑ c, (word c).count b = if b = 1 then 1 else 2 := by
    intro b
    rw [Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, word, Sum.elim_inr,
      List.count_append, apply_ite (List.count b), List.count_nil, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    revert b
    decide
  have key := sum_travel_classOf_eq_zero (R := R) (n := 2) word 0 1 (by decide) rfl hcount
  have hi : word (.inr i) = [0] := by simp [word, hij, hik]
  have hj : word (.inr j) = [0] := by simp [word, hij.symm, hjk]
  rw [Fintype.sum_sum_type] at key
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at key
  rw [Finset.sum_eq_add i j hij (fun s _ hs => by
      rw [travel_eq_zero
          (by by_cases hk : s = k <;> simp [word, hs.1, hs.2, hk, hik.symm, hjk.symm])])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), hi, hj] at key
  simp only [travel, if_true, add_zero] at key
  have above : ∀ p q : Fin m, p ≠ q → p ≠ k → q ≠ k → word (.inr p) = [0] →
      word (.inr q) = [0] → (∀ s, s ≠ p → s ≠ q → s ≠ k → word (.inr s) = []) →
      classOf R 2 (Function.update word (.inr p) [0, 1]) =
          stack (ofDiagram R (.mk (singleChord p k))) (ofDiagram R (.mk (singleChord p q))) ∧
        classOf R 2 (Function.update word (.inr p) [1, 0]) =
          stack (ofDiagram R (.mk (singleChord p q))) (ofDiagram R (.mk (singleChord p k))) := by
    intro p q hpq hpk hqk hp hq hs
    have hk : word (.inr k) = [1] := by simp [word, hik.symm, hjk.symm]
    constructor <;> rw [stack_eq_classOf]
    · refine classOf_congr (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 1) (Fin 1)))
        fun c => .of_eq ?_
      rcases c with c | s
      · exact c.elim0
      · by_cases h1 : s = p
        · subst h1; simp [ChordWord.stack, singleChord, hpq, hpk]; decide
        · by_cases h2 : s = q
          · subst h2; simp [ChordWord.stack, singleChord, h1, hq, hqk]; decide
          · by_cases h3 : s = k
            · subst h3; simp [ChordWord.stack, singleChord, h1, h2, hk]; decide
            · simp [ChordWord.stack, singleChord, h1, h2, h3, hs s h1 h2 h3]
    · refine classOf_congr (finSumFinEquiv.symm : Fin (1 + 1) ≃ Fin 1 ⊕ Fin 1)
        fun c => .of_eq ?_
      rcases c with c | s
      · exact c.elim0
      · by_cases h1 : s = p
        · subst h1; simp [ChordWord.stack, singleChord, hpq, hpk]; decide
        · by_cases h2 : s = q
          · subst h2; simp [ChordWord.stack, singleChord, h1, hq, hqk]; decide
          · by_cases h3 : s = k
            · subst h3; simp [ChordWord.stack, singleChord, h1, h2, hk]; decide
            · simp [ChordWord.stack, singleChord, h1, h2, h3, hs s h1 h2 h3]
  have ha := above i j hij hik hjk hi hj fun s h1 h2 h3 => by simp [word, h1, h2, h3]
  have hb := above j i hij.symm hjk hik hj hi fun s h1 h2 h3 => by simp [word, h1, h2, h3]
  rw [ha.1, ha.2, hb.1, hb.2, singleChord_comm j i] at key
  simp only [map_add, LinearMap.add_apply]
  exact (eq_of_sub_eq_zero (by rw [← key]; abel)).symm

end FramedChordSpace

namespace ChordSeries

open FramedChordSpace

/-- The chord between two different strands, and zero for a strand with itself. -/
def chordFamily (R : Type*) [CommRing R] (i j : Fin m) : ChordSeries R m :=
  if i = j then 0 else singleChord i j

theorem singleChord_mul (i j k l : Fin m) :
    singleChord (R := R) i j * singleChord k l = mk fun n => if h : n = 2 then
      degreeCast h.symm (stack (ofDiagram R (.mk (ChordWord.singleChord i j)))
        (ofDiagram R (.mk (ChordWord.singleChord k l)))) else 0 := by
  refine GradedCompletion.ext fun n => ?_
  rw [GradedCompletion.component_mul, ← lof_component, component_mk]
  have hz : ∀ (p q : Fin m) (a : ℕ), a ≠ 1 →
      GradedCompletion.component a (singleChord (R := R) p q) = 0 := fun p q a ha => by
    rw [← lof_component, component_singleChord_of_ne p q ha, map_zero]
  by_cases hn : n = 2
  · subst hn
    rw [Finset.sum_eq_single (1, 1) (fun p hp hp' => ?_) (by simp), dif_pos rfl,
      ← lof_component, ← lof_component, component_singleChord, component_singleChord]
    · exact DirectSum.of_mul_of (A := FramedChordSpace R (Skeleton.strands m)) _ _
    · rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : p.1 = 1
      · exact absurd (Prod.ext h1 (show p.2 = 1 by omega)) hp'
      · rw [hz _ _ _ h1, zero_mul]
  · rw [dif_neg hn, map_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 = 1
    · rw [hz _ _ p.2 (by omega), mul_zero]
    · rw [hz _ _ _ h1, zero_mul]

/-- Single chords satisfy the infinitesimal pure braid relations. -/
theorem isInfinitesimalBraidFamily_chordFamily :
    IsInfinitesimalBraidFamily (chordFamily R : Fin m → Fin m → ChordSeries R m) where
  symm i j := by
    rcases eq_or_ne i j with rfl | h
    · rfl
    simp only [chordFamily, if_neg h, if_neg h.symm]
    refine ChordSeries.ext fun n => ?_
    by_cases hn : n = 1
    · subst hn
      rw [component_singleChord, component_singleChord, FramedChordSpace.singleChord_comm]
    · rw [component_singleChord_of_ne _ _ hn, component_singleChord_of_ne _ _ hn]
  diag i := if_pos rfl
  disjoint {i j k l} hij hkl hik hil hjk hjl := by
    simp only [chordFamily, if_neg hij, if_neg hkl, Commute, SemiconjBy, singleChord_mul,
      stack_singleChord_disjoint hik hil hjk hjl]
  fourTerm {i j k} hij hik hjk := by
    simp only [chordFamily, if_neg hij, if_neg hik, if_neg hjk, Commute, SemiconjBy, mul_add,
      add_mul, singleChord_mul]
    refine ChordSeries.ext fun n => ?_
    simp only [map_add, component_mk]
    split_ifs with hn
    · subst hn
      simpa using stack_singleChord_fourTerm (R := R) hij hik hjk
    · rfl

end ChordSeries

end Canon.FiniteType

end
