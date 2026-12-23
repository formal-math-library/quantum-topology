import Canon.Other.Proofs.KnotPolynomial.KauffmanBracket
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LaurentTopTerm

/-!
# Extreme terms of the Kauffman bracket of an adequate diagram

For an `A`-adequate diagram the all-`A` state alone reaches the highest exponent `c + 2 s_A`, and
for a `B`-adequate diagram the all-`B` state alone reaches the lowest exponent `-(c + 2 s_B)`.
-/

open LaurentPolynomial Finset

namespace Canon

/-- A function on finite sets which changes by at most one under insertion is bounded by its value
at the empty set plus the cardinality, and by two less if every singleton lowers it. -/
theorem le_add_card_of_insert_le {ι : Type*} [DecidableEq ι] {f : Finset ι → ℕ}
    (hf : ∀ s x, f (insert x s) ≤ f s + 1) (s : Finset ι) : f s ≤ f ∅ + s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => have := hf t x; rw [card_insert_of_notMem hx]; omega

theorem add_two_le_of_singleton_lt {ι : Type*} [DecidableEq ι] {f : Finset ι → ℕ}
    (hf : ∀ s x, f (insert x s) ≤ f s + 1) (h1 : ∀ x, f {x} < f ∅) {s : Finset ι}
    (hs : s.Nonempty) : f s + 2 ≤ f ∅ + s.card := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert x t hx ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · have := h1 x; simp; omega
    · have := hf t x; have := ih ht; rw [card_insert_of_notMem hx]; omega

/-- The extreme term of a state sum in which the all-`A` state strictly dominates. -/
theorem hasTopTerm_stateSum {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → ℕ}
    (hf : ∀ s x, f (insert x s) ≤ f s + 1) (h1 : ∀ x, f {x} < f ∅) :
    HasTopTerm (∑ s : Finset ι, T ((Fintype.card ι : ℤ) - 2 * s.card) *
        (-T 2 - T (-2)) ^ f s : ℤ[T;T⁻¹])
      (Fintype.card ι + 2 * f ∅) ((-1) ^ f ∅) := by
  set D : ℤ := Fintype.card ι + 2 * f ∅
  have hδ : HasTopTerm (-T 2 - T (-2) : ℤ[T;T⁻¹]) 2 (-1) := by
    have h := ((hasTopTerm_C_mul_T (1 : ℤ) 2).neg).add
      (((hasTopTerm_C_mul_T (1 : ℤ) (-2)).of_lt (by norm_num : (-2 : ℤ) < 2)).neg)
    simpa [sub_eq_add_neg] using h
  have hterm : ∀ s ∈ (univ : Finset (Finset ι)), HasTopTerm (T ((Fintype.card ι : ℤ) - 2 * s.card) *
      (-T 2 - T (-2)) ^ f s : ℤ[T;T⁻¹]) D (if s = ∅ then (-1) ^ f ∅ else 0) := fun s _ => by
    have h := (hasTopTerm_C_mul_T (1 : ℤ) ((Fintype.card ι : ℤ) - 2 * s.card)).mul (hδ.pow (f s))
    simp only [map_one, one_mul] at h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [if_pos rfl]
      rw [Finset.card_empty] at h ⊢
      simp only [Nat.cast_zero, mul_zero, sub_zero] at h ⊢
      rwa [mul_comm ((f ∅ : ℤ)) 2] at h
    · rw [if_neg hs.ne_empty]
      refine h.of_lt ?_
      have := add_two_le_of_singleton_lt hf h1 hs
      simp only [D]; omega
  simpa using hasTopTerm_sum univ hterm


/-- No term of a state sum is above the bound given by the all-`A` state. -/
theorem hasTopTerm_stateSum_le {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → ℕ}
    (hf : ∀ s x, f (insert x s) ≤ f s + 1) :
    ∃ a, HasTopTerm (∑ s : Finset ι, T ((Fintype.card ι : ℤ) - 2 * s.card) *
        (-T 2 - T (-2)) ^ f s : ℤ[T;T⁻¹])
      (Fintype.card ι + 2 * f ∅) a := by
  have hδ : HasTopTerm (-T 2 - T (-2) : ℤ[T;T⁻¹]) 2 (-1) := by
    have h := ((hasTopTerm_C_mul_T (1 : ℤ) 2).neg).add
      (((hasTopTerm_C_mul_T (1 : ℤ) (-2)).of_lt (by norm_num : (-2 : ℤ) < 2)).neg)
    simpa [sub_eq_add_neg] using h
  choose a ha using fun s : Finset ι => (show ∃ a, HasTopTerm
      (T ((Fintype.card ι : ℤ) - 2 * s.card) * (-T 2 - T (-2)) ^ f s : ℤ[T;T⁻¹])
      (Fintype.card ι + 2 * f ∅) a from by
    have h := (hasTopTerm_C_mul_T (1 : ℤ) ((Fintype.card ι : ℤ) - 2 * s.card)).mul (hδ.pow (f s))
    simp only [map_one, one_mul] at h
    have := le_add_card_of_insert_le hf s
    rcases eq_or_lt_of_le (show (Fintype.card ι : ℤ) - 2 * s.card + f s * 2 ≤
        Fintype.card ι + 2 * f ∅ by omega) with he | hlt
    · exact ⟨_, he ▸ h⟩
    · exact ⟨0, h.of_lt hlt⟩)
  exact ⟨_, hasTopTerm_sum univ fun s _ => ha s⟩

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

/-- No term of a bracket is above `c + 2 s_A`. -/
theorem exists_hasTopTerm_kauffmanBracket (D : UnorientedDiagram) :
    ∃ a, HasTopTerm D.kauffmanBracket (D.numCrossings + 2 * D.stateCircles ∅) a := by
  obtain ⟨a, ha⟩ := hasTopTerm_stateSum_le (f := D.stateCircles)
    fun s x => D.stateCircles_insert_le s x
  exact ⟨a, by simpa [kauffmanBracket, circleValue] using ha⟩

theorem invert_kauffmanBracket (D : UnorientedDiagram) :
    invert D.kauffmanBracket = ∑ B : Finset (Fin D.numCrossings),
      T ((D.numCrossings : ℤ) - 2 * B.card) * (-T 2 - T (-2)) ^ D.stateCircles Bᶜ := by
  rw [kauffmanBracket, map_sum]
  refine Fintype.sum_equiv (Equiv.ofBijective _ compl_bijective) _ _ fun B => ?_
  simp only [Equiv.ofBijective_apply, compl_compl, map_mul, map_pow, circleValue, map_sub, map_neg,
    invert_T, neg_neg, card_compl, Fintype.card_fin]
  have hB : B.card ≤ D.numCrossings := by simpa using B.card_le_univ
  congr 1
  · congr 1
    push_cast [Nat.cast_sub hB]
    ring
  · congr 1
    ring

theorem stateCircles_compl_insert_le (D : UnorientedDiagram) (s : Finset (Fin D.numCrossings))
    (x : Fin D.numCrossings) : D.stateCircles (insert x s)ᶜ ≤ D.stateCircles sᶜ + 1 :=
  D.stateCircles_le_add_one (c := x) fun d hd => by simp [hd]

/-- No term of a bracket is below `-(c + 2 s_B)`. -/
theorem exists_hasTopTerm_invert_kauffmanBracket (D : UnorientedDiagram) :
    ∃ a, HasTopTerm (invert D.kauffmanBracket) (D.numCrossings + 2 * D.stateCircles univ) a := by
  obtain ⟨a, ha⟩ := hasTopTerm_stateSum_le (f := fun s => D.stateCircles sᶜ)
    D.stateCircles_compl_insert_le
  refine ⟨a, ?_⟩
  rw [compl_empty, Fintype.card_fin] at ha
  rwa [invert_kauffmanBracket]

/-- The highest term of the bracket of an `A`-adequate diagram. -/
theorem IsAAdequate.hasTopTerm_kauffmanBracket (h : D.IsAAdequate) :
    HasTopTerm D.kauffmanBracket (D.numCrossings + 2 * D.stateCircles ∅)
      ((-1) ^ D.stateCircles ∅) := by
  have := hasTopTerm_stateSum (f := D.stateCircles) (fun s x => D.stateCircles_insert_le s x)
    (fun x => by have := h.stateCircles_singleton_add_one x; omega)
  simpa [kauffmanBracket, circleValue] using this

/-- The lowest term of the bracket of a `B`-adequate diagram, as the highest one after `A ↦ A⁻¹`. -/
theorem IsBAdequate.hasTopTerm_invert_kauffmanBracket (h : D.IsBAdequate) :
    HasTopTerm (invert D.kauffmanBracket) (D.numCrossings + 2 * D.stateCircles univ)
      ((-1) ^ D.stateCircles univ) := by
  have h1 : ∀ x, D.stateCircles {x}ᶜ < D.stateCircles (∅ : Finset (Fin D.numCrossings))ᶜ := by
    intro x
    have := h.stateCircles_compl_singleton_add_one x
    rw [compl_empty, compl_singleton]
    omega
  have := hasTopTerm_stateSum (f := fun s => D.stateCircles sᶜ) D.stateCircles_compl_insert_le h1
  rw [compl_empty, Fintype.card_fin] at this
  rwa [invert_kauffmanBracket]

end UnorientedDiagram

end Canon
