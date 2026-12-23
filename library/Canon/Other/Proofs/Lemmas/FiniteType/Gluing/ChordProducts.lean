import Canon.Other.Proofs.FiniteType.SingleChord
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BlockSplice

/-!
# Products of chords on strands

A product of single chords has one part, the diagram with these chords stacked, the first on top.

## Main definitions

* `Canon.FiniteType.ChordWord.stackedChords`: the word of that diagram.

## Main results

* `Canon.FiniteType.ChordSeries.component_prod_singleChord`: the parts of a product of chords.
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {N k : ℕ}

namespace ChordWord

/-- Chords between given pairs of strands, stacked with the first on top: on each strand the ends
are read from the bottom. -/
def stackedChords (q : Fin k → Fin N × Fin N) : ChordWord (Skeleton.strands N) (Fin k) where
  word := Sum.elim (fun c => c.elim0) fun s => (List.finRange k).reverse.flatMap fun j =>
    (if s = (q j).1 then [j] else []) ++ if s = (q j).2 then [j] else []
  count_eq_two a := by
    simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Sum.elim_inr, List.count_flatMap, List.map_reverse, List.sum_reverse, Function.comp_def,
      List.count_append, apply_ite (List.count a), List.count_nil, ← List.ofFn_eq_map,
      List.sum_ofFn]
    rw [Finset.sum_comm, Finset.sum_eq_single a (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [Finset.sum_add_distrib]

end ChordWord

namespace ChordSeries

open FramedChordSpace

/-- A product of `k` single chords is the diagram with these chords stacked. -/
theorem component_prod_singleChord (q : Fin k → Fin N × Fin N) :
    component R N k ((List.ofFn fun j => singleChord (q j).1 (q j).2).prod) =
      ofDiagram R (.mk (ChordWord.stackedChords q)) ∧
    ∀ j ≠ k, component R N j ((List.ofFn fun j => singleChord (R := R) (q j).1 (q j).2).prod) = 0 :=
        by
  induction k with
  | zero =>
    refine ⟨?_, fun j hj => ?_⟩
    · rw [List.ofFn_zero, List.prod_nil, component_zero_one, FramedChordSpace.one,
        ChordDiagram.empty]
      exact congrArg _ (congrArg _ (ChordWord.ext (funext fun c => by
        rcases c with c | c
        · exact c.elim0
        · simp [ChordWord.stackedChords, ChordWord.empty])))
    · rw [List.ofFn_zero, List.prod_nil, component, LinearMap.comp_apply,
        GradedCompletion.component_one, if_neg hj, map_zero]
  | succ k ih =>
    obtain ⟨hk, hne⟩ := ih fun j => q j.succ
    refine ⟨?_, fun j hj => ?_⟩
    · rw [List.ofFn_succ, List.prod_cons, component_mul_eq_sum,
        Finset.sum_eq_single ⟨(1, k), Finset.mem_antidiagonal.2 (add_comm 1 k)⟩
          (fun ⟨⟨a, b⟩, hab⟩ _ h => ?_) (fun h => absurd (Finset.mem_attach _ _) h),
        component_singleChord, hk, stack_ofDiagram, ChordDiagram.stack_mk]
      · refine (degreeCast_ofDiagram _ _ (ChordWord.stackedChords q) _ (Fintype.card_fin _)
          ⟨finSumFinEquiv.trans (finCongr (add_comm 1 k)), fun c => .of_eq ?_⟩).trans
          (congrArg _ ((ChordWord.stackedChords q).diagram_eq_mk _ (Equiv.refl _) |>.trans
            (congrArg _ (ChordWord.ext (funext fun c => by simp)))))
        rcases c with c | s
        · exact c.elim0
        · have e : ∀ j : Fin k, finCongr (add_comm 1 k) (finSumFinEquiv (Sum.inr j)) = j.succ :=
            fun j => Fin.ext (by simp)
          have e0 : finCongr (add_comm 1 k) (finSumFinEquiv (Sum.inl 0)) = 0 :=
            Fin.ext (by simp)
          simp only [ChordWord.stack, ChordWord.stackedChords, ChordWord.singleChord, Sum.elim_inr,
            List.map_append, List.map_flatMap, Equiv.trans_apply,
            List.finRange_succ, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, ← List.map_reverse, List.flatMap_map,
            apply_ite (List.map _), List.map_cons, List.map_nil, e, e0]
      · rw [component_singleChord_of_ne _ _ ?_, map_zero, LinearMap.zero_apply, map_zero]
        intro ha
        rw [Finset.mem_antidiagonal] at hab
        exact h (Subtype.ext (Prod.ext ha (by dsimp only at ha hab ⊢; omega)))
    · rw [List.ofFn_succ, List.prod_cons, component_mul_eq_sum]
      refine Finset.sum_eq_zero fun ⟨⟨a, b⟩, hab⟩ _ => ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : a = 1
      · rw [hne b (by omega), map_zero, map_zero]
      · rw [component_singleChord_of_ne _ _ ha, map_zero, LinearMap.zero_apply, map_zero]

end ChordSeries

end Canon.FiniteType
