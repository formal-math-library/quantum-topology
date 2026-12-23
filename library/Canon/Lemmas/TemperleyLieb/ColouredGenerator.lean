/-
Generator diagrams in stackings with coloured loops.
-/
import Canon.Lemmas.TemperleyLieb.ColouredStack
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram

/-!
# Generator diagrams and coloured loops

A generator diagram that joins two neighbouring places of one colour respects the colouring
(`Diagram.isColoured_cupCap`), and the loop closed when it is stacked on an arc at the same place
has the colour of these places (`Diagram.colouredLoops_cupCap_of_top_arc`).
-/

namespace TemperleyLiebB

open Sum

namespace Diagram

variable {ι : Type*} {l n : ℕ}

/-- A generator diagram respects a colouring in which the two places that it joins have one
colour. -/
theorem isColoured_cupCap {col : ℕ → ι} (i : ℕ) (h : i + 1 < n) (hc : col i = col (i + 1)) :
    (cupCap i h).IsColoured col := by
  intro x
  show boundaryColour col (cupCapPartner i h x) = boundaryColour col x
  rcases x with j | j
  · by_cases h1 : (j : ℕ) = i
    · obtain rfl : j = ⟨i, Nat.lt_of_succ_lt h⟩ := Fin.ext h1
      rw [cupCapPartner_inl_left]
      exact hc.symm
    · by_cases h2 : (j : ℕ) = i + 1
      · obtain rfl : j = ⟨i + 1, h⟩ := Fin.ext h2
        rw [cupCapPartner_inl_right]
        exact hc
      · rw [cupCapPartner_inl_of_ne i h j h1 h2]
        rfl
  · by_cases h1 : (j : ℕ) = i
    · obtain rfl : j = ⟨i, Nat.lt_of_succ_lt h⟩ := Fin.ext h1
      rw [cupCapPartner_inr_left]
      exact hc.symm
    · by_cases h2 : (j : ℕ) = i + 1
      · obtain rfl : j = ⟨i + 1, h⟩ := Fin.ext h2
        rw [cupCapPartner_inr_right]
        exact hc
      · rw [cupCapPartner_inr_of_ne i h j h1 h2]
        rfl

/-- The two ends of a top arc of a diagram that respects a colouring have one colour. -/
theorem IsColoured.colour_eq_of_top_arc {col : ℕ → ι} {D : Diagram l n} (hD : D.IsColoured col)
    (i : ℕ) (h : i + 1 < n)
    (harc : D.1 (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩) : col i = col (i + 1) := by
  have := hD (inr ⟨i, Nat.lt_of_succ_lt h⟩)
  rw [harc] at this
  exact this.symm

variable [DecidableEq ι]

/-- A generator diagram stacked on a top arc at its place closes no loop of a colour other than
the colour of that place. -/
theorem colouredLoops_cupCap_of_top_arc_of_ne {col : ℕ → ι} (i : ℕ) (h : i + 1 < n)
    (D : Diagram l n) (hD : D.IsColoured col)
    (harc : D.1 (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩) {c : ι}
    (hc : col (i + 1) ≠ c) : D.colouredLoops col c (cupCap i h) = 0 := by
  classical
  have hcol := hD.colour_eq_of_top_arc i h harc
  have hE := isColoured_cupCap (col := col) i h hcol
  have key := markedMatrix_mul D.isPairing (cupCap i h).isPairing (hD.compat_decide c)
    (hE.compat_decide c)
  have h1 := congrFun (congrFun key (fun _ => false)) (fun _ => false)
  rw [Matrix.mul_apply, Matrix.smul_apply, markedMatrix_false, smul_eq_mul, mul_one] at h1
  have hY : ∀ Y : Fin n → Bool, markedMatrix (fun y : Fin n => decide (col y = c))
      (fun y : Fin n => decide (col y = c)) (cupCap i h).1 Y (fun _ => false) ≠ 0 →
      Y = fun _ => false := by
    intro Y hne
    unfold markedMatrix at hne
    by_cases hcond : Compat (cupCap i h).1 (Sum.elim Y fun _ => false) ∧
        (∀ x : Fin n, decide (col x = c) = false → Y x = false) ∧
        ∀ y : Fin n, decide (col y = c) = false → (fun _ => false) y = false
    · obtain ⟨hcompat, hallow, -⟩ := hcond
      funext j
      by_cases h1 : (j : ℕ) = i
      · exact hallow j (by rw [h1, hcol]; simpa using hc)
      · by_cases h2 : (j : ℕ) = i + 1
        · exact hallow j (by rw [h2]; simpa using hc)
        · have := hcompat (inl j)
          rw [show (cupCap i h).1 (inl j) = inr j from cupCapPartner_inl_of_ne i h j h1 h2] at this
          exact this.symm
    · rw [if_neg hcond] at hne
      exact absurd rfl hne
  rw [Finset.sum_eq_single (fun _ => false)] at h1
  · rw [markedMatrix_false, markedMatrix_false] at h1
    by_contra hL
    have h3 := Nat.one_lt_two_pow hL
    have h4 : (1 : ℕ) * 1 = 2 ^ D.colouredLoops col c (cupCap i h) := h1
    omega
  · intro Y _ hYne
    by_contra hne'
    exact hYne (hY Y fun h0 => hne' (by rw [h0, mul_zero]))
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

variable [Fintype ι]

/-- A diagram with an arc joining the top points `i` and `i + 1` absorbs the generator diagram
stacked above it: the closed loop has the colour of the place `i + 1`. -/
theorem colouredLoops_cupCap_of_top_arc {col : ℕ → ι} (i : ℕ) (h : i + 1 < n) (D : Diagram l n)
    (hD : D.IsColoured col) (harc : D.1 (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩)
    (c : ι) : D.colouredLoops col c (cupCap i h) = if col (i + 1) = c then 1 else 0 := by
  split_ifs with hc
  · have hsum := sum_colouredLoops col D (cupCap i h)
    rw [loops_cupCap_of_top_arc i h D harc, Finset.sum_eq_single c] at hsum
    · exact hsum
    · intro c' _ hne
      exact colouredLoops_cupCap_of_top_arc_of_ne i h D hD harc fun e => hne (by rw [← e, hc])
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · exact colouredLoops_cupCap_of_top_arc_of_ne i h D hD harc hc

end Diagram

end TemperleyLiebB
