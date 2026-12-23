import Canon.Other.Proofs.Lemmas.FiniteType.Chord.FourTermTravel

/-!
# Sliding a closed block past chord ends

A block is a piece of one component that contains both ends or neither end of every chord. Modulo
the four-term relations a block may be slid along its component: over all fixed chords of the
block the moves of an end standing next to it telescope.
-/

noncomputable section

namespace Canon.FiniteType.ChordWord

variable {X : Skeleton} {α : Type*} [DecidableEq α] [Fintype α] {R : Type*} [CommRing R] {n : ℕ}

/-- A chord end next to a closed block may be moved to the other side of the block. -/
theorem classOf_cons_block (word : X.Component → List α) (c : X.Component) (P B Q : List α)
    (m : α) (hcard : Fintype.card α = n) (hB : ∀ b ∈ B, B.count b = 2) (hm : m ∉ B)
    (hcount : ∀ b, ∑ d, (Function.update word c (P ++ m :: (B ++ Q)) d).count b = 2) :
    classOf R n (Function.update word c (P ++ m :: (B ++ Q))) =
      classOf R n (Function.update word c (P ++ (B ++ m :: Q))) := by
  set v : X.Component → List α := Function.update word c (P ++ B ++ Q) with hv
  have hsplit : ∀ (u : List α) b, ∑ d, (Function.update word c u d).count b =
      u.count b + ∑ d ∈ Finset.univ.erase c, (word d).count b := fun u b => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun d hd => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)])
  have hvm : ∀ b, ∑ d, (v d).count b = if b = m then 1 else 2 := fun b => by
    have := hcount b
    rw [hsplit] at this
    rw [hv, hsplit]
    by_cases hb : b = m
    · subst hb
      simp [List.count_append] at this ⊢
      omega
    · simp [List.count_append, hb, Ne.symm hb] at this ⊢
      omega
  let g : List α → FramedChordSpace R X n := fun r =>
    classOf R n (Function.update word c (P ++ (r ++ Q)))
  have hg : ∑ a, travel a m B g = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a ∈ B
    · have ham : a ≠ m := fun h => hm (h ▸ ha)
      have h2 := hvm a
      rw [if_neg ham, hv, hsplit, List.count_append, List.count_append, hB a ha] at h2
      have hP : a ∉ P := fun h => by have := List.count_pos_iff.2 h; omega
      have hQ : a ∉ Q := fun h => by have := List.count_pos_iff.2 h; omega
      have h := sum_travel_classOf_eq_zero (R := R) v a m ham hcard hvm
      have hv' : ∀ d, d ≠ c → a ∉ v d := fun d hd hmem => by
        have := Finset.single_le_sum (f := fun d => (word d).count a)
          (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hd, Finset.mem_univ d⟩)
        rw [hv, Function.update_of_ne hd] at hmem
        have := List.count_pos_iff.2 hmem
        omega
      rw [Finset.sum_eq_single c (fun d _ hd => travel_eq_zero (hv' d hd) _)
        (fun h => absurd (Finset.mem_univ c) h), hv, Function.update_self, travel_append,
        travel_append, travel_eq_zero hP, travel_eq_zero hQ, zero_add, add_zero] at h
      simpa [g] using h
    · exact travel_eq_zero ha _
  rw [sum_travel, sub_eq_zero] at hg
  simpa [g] using hg.symm

/-- A closed block may be moved to the end of its component. -/
theorem classOf_block_to_end (word : X.Component → List α) (c : X.Component) (P B Q : List α)
    (hcard : Fintype.card α = n) (hB : ∀ b ∈ B, B.count b = 2) (hQ : ∀ b ∈ Q, b ∉ B)
    (hcount : ∀ b, ∑ d, (Function.update word c (P ++ B ++ Q) d).count b = 2) :
    classOf R n (Function.update word c (P ++ B ++ Q)) =
      classOf R n (Function.update word c (P ++ Q ++ B)) := by
  induction Q generalizing P with
  | nil => simp
  | cons m Q ih =>
    have hperm : (P ++ m :: (B ++ Q)).Perm (P ++ B ++ m :: Q) := by
      rw [List.append_assoc]
      exact List.Perm.append_left P List.perm_middle.symm
    have hcount' : ∀ b, ∑ d, (Function.update word c (P ++ m :: (B ++ Q)) d).count b = 2 :=
      fun b => (Finset.sum_congr rfl fun d _ => by
        by_cases hd : d = c
        · subst hd
          simp only [Function.update_self]
          exact hperm.count_eq b
        · simp only [Function.update_of_ne hd]).trans (hcount b)
    rw [List.append_assoc P B, ← classOf_cons_block word c P B Q m hcard hB
      (hQ m List.mem_cons_self) hcount']
    rw [show P ++ m :: (B ++ Q) = (P ++ [m]) ++ B ++ Q by simp,
      ih (P ++ [m]) (fun b hb => hQ b (List.mem_cons_of_mem _ hb)) (by simpa using hcount')]
    simp

end Canon.FiniteType.ChordWord
