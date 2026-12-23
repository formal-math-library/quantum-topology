/-
Powers of a composite field of two letters at a point, as states of bounded order.
-/
import Canon.FieldTheoryResults.BVBFV.BoundedOrder
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteStates
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualStates

/-!
# Powers of a composite field of two letters

At a point the antisymmetrised composite field of two letters is even, so its powers are states.
With the factor `ħ ^ (-m)` in degree `m` they have bounded order, as such a field has weight two;
counting one for each field their order would be unbounded.

## Main definitions

* `QuantisationTheory.BVBFV.WordPowers.wordValue`: the antisymmetrised value of a field of two letters.
* `QuantisationTheory.BVBFV.WordPowers.wordPowers`: its powers, with powers of `ħ`.

## Main results

* `QuantisationTheory.BVBFV.WordPowers.wordPowers_mem`: they are states of bounded order.
* `QuantisationTheory.BVBFV.WordPowers.exists_wordPowers_coeff_ne_zero`: their order is unbounded when each
  field counts once.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.WordPowers

open _root_.BVBFV FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- The manifold of one point. -/
abbrev Pt : Type := EuclideanSpace ℝ (Fin 0)

/-- The sign of a word of two different letters, zero on the other words. -/
def wordSign : List Bool → ℝ
  | [true, false] => 1
  | [false, true] => -1
  | _ => 0

/-- The antisymmetrised value at the point of a `𝔹`-field of two different letters of degree zero,
and zero on the other variables. -/
def wordValue : (boundarySpace 0 Pt Bool (∅ : Set Pt)).Point → ℝ
  | ⟨Sum.inr (false, I, 0), α⟩ =>
      wordSign I.1 * (show sideForms 0 Pt (∅ : Set Pt)ᶜ 0 from α).1 0 fun _ => 0
  | _ => 0

/-- The powers of the antisymmetrised field, that of degree `m` times `ħ ^ (-m)`. -/
def wordPowers (l : List (boundarySpace 0 Pt Bool (∅ : Set Pt)).Point) : LaurentSeries ℂ :=
  HahnSeries.single (-(l.length : ℤ)) (((l.map wordValue).prod : ℝ) : ℂ)

/-- The value is linear in the field. -/
theorem wordValue_linear (i : (boundarySpace 0 Pt Bool (∅ : Set Pt)).Index)
    (v v' : (boundarySpace 0 Pt Bool (∅ : Set Pt)).space i) (r : ℝ) :
    wordValue ⟨i, v + v'⟩ = wordValue ⟨i, v⟩ + wordValue ⟨i, v'⟩ ∧
      wordValue ⟨i, r • v⟩ = r * wordValue ⟨i, v⟩ := by
  match i, v, v' with
  | Sum.inl _, _, _ => simp [wordValue]
  | Sum.inr (false, _, 0), _, _ => exact ⟨mul_add _ _ _, mul_left_comm _ _ _⟩
  | Sum.inr (true, _, _), _, _ => simp [wordValue]
  | Sum.inr (false, _, _ + 1), _, _ => simp [wordValue]

/-- Where the value is not zero the field has two letters and degree zero. -/
theorem exists_of_wordValue_ne_zero {x : (boundarySpace 0 Pt Bool (∅ : Set Pt)).Point}
    (h : wordValue x ≠ 0) : ∃ (a : Bool) (α : sideForms 0 Pt (∅ : Set Pt)ᶜ 0),
      x = ⟨Sum.inr (false, ⟨[a, !a], List.cons_ne_nil _ _⟩, 0), α⟩ := by
  match x with
  | ⟨Sum.inl _, _⟩ => exact absurd rfl h
  | ⟨Sum.inr (true, _, _), _⟩ => exact absurd rfl h
  | ⟨Sum.inr (false, _, _ + 1), _⟩ => exact absurd rfl h
  | ⟨Sum.inr (false, ⟨I, hI⟩, 0), α⟩ =>
    have h' : wordSign I ≠ 0 := fun h0 => h (mul_eq_zero_of_left h0 _)
    unfold wordSign at h'
    split at h'
    · exact ⟨true, α, rfl⟩
    · exact ⟨false, α, rfl⟩
    · exact absurd rfl h'

/-- A field on which the value is not zero is even. -/
theorem degree_eq_of_wordValue_ne_zero {x : (boundarySpace 0 Pt Bool (∅ : Set Pt)).Point}
    (h : wordValue x ≠ 0) : (boundarySpace 0 Pt Bool (∅ : Set Pt)).degree x.1 = -2 := by
  obtain ⟨a, α, rfl⟩ := exists_of_wordValue_ne_zero h
  rfl

/-- The powers form a formal functional. -/
theorem wordPowers_formal :
    wordPowers ∈ formalFunctionals (boundarySpace 0 Pt Bool (∅ : Set Pt)) (LaurentSeries ℂ) := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp only [wordPowers, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      (wordValue_linear i v v' 0).1, List.length_append, List.length_cons, mul_add, add_mul,
      Complex.ofReal_add, HahnSeries.single_add]
  · simp only [wordPowers, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      (wordValue_linear i v v c).2, List.length_append, List.length_cons]
    rw [Algebra.smul_def, ← ResidualStates.single_ofReal_mul]
    congr 1
    push_cast
    ring
  · by_cases h : wordValue x = 0 ∨ wordValue y = 0
    · rcases h with h | h <;> simp [wordPowers, h]
    · push Not at h
      rw [degree_eq_of_wordValue_ne_zero h.1, degree_eq_of_wordValue_ne_zero h.2]
      rw [show koszulSign (LaurentSeries ℂ) (-2) (-2) = 1 by
        norm_num [koszulSign, Int.negOnePow_even]]
      simp [wordPowers, mul_left_comm]

/-- Exchanging the two letters changes the sign of the value. -/
theorem wordValue_exchange (inA : Bool) (u v : List Bool) (a b : Bool) (q : ℕ)
    (α : sideForms 0 Pt (bif inA then (∅ : Set Pt) else (∅ : Set Pt)ᶜ) q) :
    wordValue ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ =
      -wordValue ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ := by
  rcases inA with _ | _ <;> [skip; exact neg_zero.symm]
  rcases q with _ | q <;> [skip; exact neg_zero.symm]
  have hs : wordSign (u ++ a :: b :: v) = -wordSign (u ++ b :: a :: v) := by
    rcases u with _ | ⟨c, u⟩
    · rcases v with _ | ⟨e, v⟩ <;> cases a <;> cases b <;> simp [wordSign]
    · rcases u with _ | ⟨d, _ | ⟨d', u⟩⟩ <;> cases a <;> cases b <;> simp [wordSign]
  exact (congrArg (· * _) hs).trans (neg_mul _ _)

/-- The powers are states. -/
theorem wordPowers_mem_stateSpace :
    wordPowers ∈
      stateSpace Bool (∅ : Set Pt) Empty Empty.elim (Manifold.Orientation.euclidean 0) := by
  have : DiscreteTopology Pt := Subsingleton.discreteTopology
  have : Finite Pt := Finite.of_subsingleton
  refine (mem_stateSpace_iff_of_dim_zero _).2
    ⟨wordPowers_formal, fun pre post inA u v a b q α => ?_⟩
  have hs : koszulSign (LaurentSeries ℂ) (if inA then ((0 : ℕ) : ℤ) - 1 else 1)
      (if inA then ((0 : ℕ) : ℤ) - 1 else 1) = -1 := by
    cases inA <;> simp [koszulSign]
  rw [hs, neg_one_mul]
  simp only [wordPowers, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    List.length_append, List.length_cons, wordValue_exchange inA u v a b q α]
  rw [← HahnSeries.single_neg]
  congr 1
  push_cast
  ring

/-- **The powers have bounded order**: a field of two letters weighs two. -/
theorem wordPowers_mem :
    wordPowers ∈
      boundedOrderStates Bool Empty (∅ : Set Pt) Empty.elim (Manifold.Orientation.euclidean 0) := by
  refine ⟨wordPowers_mem_stateSpace, 0, fun l e he => ?_⟩
  by_cases h : ∀ x ∈ l, wordValue x ≠ 0
  · have hw : listWeight l = 2 * l.length := by
      clear he
      induction l with
      | nil => rfl
      | cons x l ih =>
        obtain ⟨a, α, rfl⟩ := exists_of_wordValue_ne_zero (h x List.mem_cons_self)
        have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
        simp [listWeight] at this ⊢
        omega
    exact HahnSeries.coeff_single_of_ne fun he' => by omega
  · push Not at h
    obtain ⟨x, hx, hx0⟩ := h
    rw [wordPowers, List.prod_eq_zero (List.mem_map.2 ⟨x, hx, hx0⟩)]
    simp

/-- **Counting one for each field the order is unbounded**: for every bound a list of fields has a
coefficient that is not zero below it. -/
theorem exists_wordPowers_coeff_ne_zero (c : ℤ) :
    ∃ l e, 2 * e + (l.length : ℤ) < c ∧ (wordPowers l).coeff e ≠ 0 := by
  have : DiscreteTopology Pt := Subsingleton.discreteTopology
  let x : (boundarySpace 0 Pt Bool (∅ : Set Pt)).Point :=
    ⟨Sum.inr (false, ⟨[true, false], List.cons_ne_nil _ _⟩, 0), pointField (∅ : Set Pt)ᶜ 0⟩
  have hx : wordValue x = 1 := by
    change wordSign [true, false] *
      (pointField (∅ : Set Pt)ᶜ (0 : Pt)).1 (0 : Pt) (fun _ => 0) = 1
    simp [wordSign, pointField]
  refine ⟨List.replicate ((-c).toNat + 1) x, -(((-c).toNat + 1 : ℕ) : ℤ), ?_, ?_⟩
  · rw [List.length_replicate]
    omega
  · rw [wordPowers, List.map_replicate, hx, List.prod_replicate, one_pow, List.length_replicate,
      HahnSeries.coeff_single_same]
    simp

end QuantisationTheory.BVBFV.WordPowers

end
