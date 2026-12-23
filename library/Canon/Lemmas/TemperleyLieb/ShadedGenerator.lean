/-
Generator diagrams in stackings with two kinds of closed loops.
-/
import Canon.Lemmas.TemperleyLieb.ShadedStack
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram

/-!
# Generator diagrams and the two kinds of closed loops

The loop closed when a generator diagram is stacked on an arc at the same place is of the first
kind when the generator joins the strands `i`, `i + 1` with `i` even, and of the second kind when
`i` is odd (`Diagram.shadedLoops_cupCap_of_top_arc`).
The numbers of loops of the two kinds of a stacking are determined by its number of loops and
by the arcs that start at an even position (`Diagram.shadedLoops_eq_of_comp_eq`).
-/

namespace TemperleyLiebB

/-- Counting in the list of all elements of `Fin n`, as a sum. -/
theorem countP_finRange (n : ℕ) (P : Fin n → Bool) :
    (List.finRange n).countP P = ∑ j : Fin n, if P j then 1 else 0 := by
  rw [Fin.sum_univ_def, List.countP_eq_length_filter]
  induction List.finRange n with
  | nil => rfl
  | cons a L ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    split_ifs <;> simp
    omega

namespace Diagram

variable {l m n p : ℕ}

/-- The numbers of loops of the two kinds are determined by the number of loops and by the arcs
that start at an even position. -/
theorem shadedLoops_eq_of_comp_eq {a : Diagram l m} {b : Diagram m p} {a' : Diagram l m}
    {b' : Diagram m p} (hc : a.comp b = a'.comp b') (hl : a.loops b = a'.loops b')
    (he : a.evenArcs + b.evenArcs = a'.evenArcs + b'.evenArcs) :
    a.shadedLoops b = a'.shadedLoops b' := by
  have h1 := shadedLoops_add_evenArcs a b
  have h2 := shadedLoops_add_evenArcs a' b'
  have h3 := shadedLoops_fst_add_snd a b
  have h4 := shadedLoops_fst_add_snd a' b'
  rw [hc] at h1
  exact Prod.ext (by omega) (by omega)

/-- The arcs of a generator diagram that start at an even position. -/
theorem evenArcs_cupCap (i : ℕ) (h : i + 1 < n) :
    (cupCap i h).evenArcs + 1 =
      (if Even i then 2 else 0) + (List.finRange n).countP (fun j : Fin n => decide (Even
          (j : ℕ))) := by
  rw [countP_finRange]
  unfold evenArcs evenStarts
  rw [Fintype.sum_sum_type]
  have h1 : ∀ k : Fin n, (if boundaryPos (Sum.inl k : Fin n ⊕ Fin n) <
      boundaryPos ((cupCap i h).1 (Sum.inl k)) ∧ Even (boundaryPos (Sum.inl k : Fin n ⊕ Fin n))
        then 1 else 0) =
      if k = ⟨i + 1, h⟩ then 0 else if decide (Even (k : ℕ)) then 1 else 0 := by
    intro k
    have hk := k.isLt
    simp only [cupCap, cupCapPartner, Fin.ext_iff, decide_eq_true_eq]
    by_cases hk1 : (k : ℕ) = i
    · have hk2 : (k : ℕ) ≠ i + 1 := by omega
      simp only [hk1, if_true, boundaryPos]
      simp
    · by_cases hk2 : (k : ℕ) = i + 1
      · simp only [hk2, if_true, boundaryPos]
        simp
      · simp only [hk1, hk2, if_false, boundaryPos]
        have : (k : ℕ) < n + (n - 1 - k) := by omega
        simp [this]
  have h2 : ∀ j : Fin n, (if boundaryPos (Sum.inr j : Fin n ⊕ Fin n) <
      boundaryPos ((cupCap i h).1 (Sum.inr j)) ∧ Even (boundaryPos (Sum.inr j : Fin n ⊕ Fin n))
        then 1 else 0) =
      if j = ⟨i + 1, h⟩ then (if Even i then 1 else 0) else 0 := by
    intro j
    have hj := j.isLt
    simp only [cupCap, cupCapPartner, Fin.ext_iff]
    by_cases hj1 : (j : ℕ) = i
    · have hj2 : (j : ℕ) ≠ i + 1 := by omega
      simp only [hj1, if_true, boundaryPos]
      have : ¬ (n + (n - 1 - i) < n + (n - 1 - (i + 1))) := by omega
      simp [this]
    · by_cases hj2 : (j : ℕ) = i + 1
      · simp only [hj2, if_true, boundaryPos]
        have h1 : n + (n - 1 - (i + 1)) < n + (n - 1 - i) := by omega
        have h2 : Even (n + (n - 1 - (i + 1))) ↔ Even i := by
          rw [Nat.even_iff, Nat.even_iff]; omega
        simp [h1, h2]
      · simp only [hj1, hj2, if_false, boundaryPos]
        have : ¬ (n + (n - 1 - j) < (j : ℕ)) := by omega
        simp [this]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_congr rfl fun j _ => h2 j,
    Finset.sum_ite_eq' Finset.univ (⟨i + 1, h⟩ : Fin n), if_pos (Finset.mem_univ _),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨i + 1, h⟩ : Fin n)),
    ← Finset.add_sum_erase Finset.univ (fun j : Fin n => if decide (Even (j : ℕ)) then 1 else 0)
      (Finset.mem_univ (⟨i + 1, h⟩ : Fin n)),
    Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)]
  simp only [if_true, decide_eq_true_eq, Nat.even_add_one]
  split_ifs <;> omega

/-- A diagram with an arc joining the top points `i` and `i + 1` absorbs the generator diagram
stacked above it: the closed loop is of the first kind when `i` is even and of the second kind
when `i` is odd. -/
theorem shadedLoops_cupCap_of_top_arc (i : ℕ) (h : i + 1 < n) (D : Diagram l n)
    (hD : D.1 (Sum.inr ⟨i, Nat.lt_of_succ_lt h⟩) = Sum.inr ⟨i + 1, h⟩) :
    D.shadedLoops (cupCap i h) = if Even i then (1, 0) else (0, 1) := by
  have h1 := shadedLoops_add_evenArcs D (cupCap i h)
  have h2 := shadedLoops_fst_add_snd D (cupCap i h)
  have h3 := evenArcs_cupCap i h
  rw [comp_cupCap_of_top_arc i h D hD] at h1
  rw [loops_cupCap_of_top_arc i h D hD] at h2
  split_ifs at h3 ⊢ <;> exact Prod.ext (by simp only; omega) (by simp only; omega)

end Diagram

end TemperleyLiebB
