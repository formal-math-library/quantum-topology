/-
Generators of changes of data lower the perturbative order they read.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Scaling
import Canon.Lemmas.FieldTheory.BVBFV.Closure

/-!
# Generators of changes of data are triangular for the perturbative order

The order of the coefficient of `ħ ^ e` on a list is twice `e` plus the weight of the list.  A
generator raises it, so the coefficient of its operator at some order reads the functional only at
lower orders, and on a functional of bounded order only finitely many coefficients contribute.

## Main results

* `QuantisationTheory.BVBFV.seriesOperator_congr`: only lower orders are read.
* `QuantisationTheory.BVBFV.seriesOperator_eq_zero_of_le`: the bound of the order is raised.
* `QuantisationTheory.BVBFV.finite_operatorTerm`: finitely many words and powers contribute.
-/

open scoped Manifold ContDiff Classical

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The functional `F` vanishes at the orders below `c`. -/
def VanishesBelow (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (c : ℤ) : Prop :=
  ∀ l e, 2 * e + listWeight l < c → (F l).coeff e = 0

/-- The words of the composite fields at the positions `A`. -/
def wordsAt (inA : Bool) (l : List (compositeSpace n N ι ρ aPart deg).Point)
    (A : Finset (Fin l.length)) : List (List ι) :=
  ((List.finRange l.length).filter fun a => a ∈ A).map fun a =>
    ((CompositeIndex.block? (l.get a).1).getD (inA, [])).2

/-- The variables outside the positions `A`. -/
def othersThan (l : List (compositeSpace n N ι ρ aPart deg).Point) (A : Finset (Fin l.length)) :
    List (compositeSpace n N ι ρ aPart deg).Point :=
  ((List.finRange l.length).filter fun a => a ∉ A).map l.get

/-- The weight of a list is that of the collapsed words plus that of the other variables. -/
theorem listWeight_eq_words_add_others (inA : Bool)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (A : Finset (Fin l.length))
    (hA : ∀ a ∈ A, ∃ I, CompositeIndex.block? (l.get a).1 = some (inA, I)) :
    listWeight l = (((wordsAt inA l A).map List.length).sum : ℕ) +
      listWeight (othersThan l A) := by
  have hsplit := (List.filter_append_perm (fun a => decide (a ∈ A))
    (List.finRange l.length)).map fun a => (l.get a).1.elim (fun _ => (1 : ℤ))
      fun c => (c.2.1.1.length : ℤ)
  have hl : listWeight l = ((List.finRange l.length).map fun a => (l.get a).1.elim
      (fun _ => (1 : ℤ)) fun c => (c.2.1.1.length : ℤ)).sum := by
    conv_lhs => rw [← List.map_get_finRange l]
    rw [listWeight, List.map_map]
    rfl
  rw [hl, ← hsplit.sum_eq, List.map_append, List.sum_append, wordsAt, othersThan, listWeight,
    List.map_map, List.map_map]
  congr 1
  · rw [Nat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    obtain ⟨I, hI⟩ := hA a (of_decide_eq_true (List.mem_filter.1 ha).2)
    simp only [Function.comp_apply]
    revert hI
    generalize (l.get a).1 = c
    rcases c with r | ⟨b, J, q⟩ <;> simp [CompositeIndex.block?]
  · simp [Function.comp_def]

/-- The new field of a term of degree zero has the degree of the fields it replaces. -/
theorem degree_newField (inA : Bool) (l : List (compositeSpace n N ι ρ aPart deg).Point)
    (A : Finset (Fin l.length))
    (hA : ∀ a ∈ A, ∃ I, CompositeIndex.block? (l.get a).1 = some (inA, I)) (J : List ι)
    (hk : (coefficientDegree n ι inA J (wordsAt inA l A) : ℤ) = compositeDegree n inA J.length -
      ((wordsAt inA l A).map fun I => compositeDegree n inA I.length).sum) :
    compositeDegree n inA J.length - ((coefficientDegree n ι inA J (wordsAt inA l A) +
        (((List.finRange l.length).filter fun a => a ∈ A).map fun a =>
          (l.get a).1.elim (fun _ => 0) fun c => c.2.2).sum : ℕ) : ℤ) =
      (((List.finRange l.length).filter fun a => a ∈ A).map fun a =>
        (compositeSpace n N ι ρ aPart deg).degree (l.get a).1).sum := by
  have hin : ∀ a ∈ (List.finRange l.length).filter fun a => a ∈ A,
      (compositeSpace n N ι ρ aPart deg).degree (l.get a).1 =
      compositeDegree n inA ((CompositeIndex.block? (l.get a).1).getD (inA, [])).2.length -
        (((l.get a).1.elim (fun _ => 0) fun c => c.2.2 : ℕ) : ℤ) := fun a ha => by
    obtain ⟨I, hI⟩ := hA a (of_decide_eq_true (List.mem_filter.1 ha).2)
    revert hI
    generalize (l.get a).1 = x
    rcases x with r | ⟨s, J, q⟩
    · simp [CompositeIndex.block?]
    · simp only [CompositeIndex.block?, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      rfl
  rw [List.map_congr_left hin, Nat.cast_add, hk, wordsAt, List.map_map]
  generalize (List.finRange l.length).filter (fun a => a ∈ A) = s
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, Nat.cast_add] at ih ⊢
    linarith

/-- The degree of a list is that of the collapsed fields plus that of the other variables. -/
theorem listDegree_eq_inside_add_others (l : List (compositeSpace n N ι ρ aPart deg).Point)
    (A : Finset (Fin l.length)) :
    (compositeSpace n N ι ρ aPart deg).listDegree l =
      (((List.finRange l.length).filter fun a => a ∈ A).map fun a =>
          (compositeSpace n N ι ρ aPart deg).degree (l.get a).1).sum +
        (compositeSpace n N ι ρ aPart deg).listDegree (othersThan l A) := by
  have hsplit := (List.filter_append_perm (fun a => decide (a ∈ A))
    (List.finRange l.length)).map fun a => (compositeSpace n N ι ρ aPart deg).degree (l.get a).1
  conv_lhs => rw [GradedSpace.listDegree, ← List.map_get_finRange l, List.map_map]
  rw [GradedSpace.listDegree, othersThan, List.map_map]
  refine (hsplit.sum_eq.symm.trans ?_)
  rw [List.map_append, List.sum_append]
  simp [Function.comp_def]

variable [T2Space N] [CompactSpace N]

/-- The term of the word `Je.1` and the power `Je.2` at the positions `A`, without its sign. -/
def operatorTerm (oN : Manifold.Orientation (𝓡 n) N) (L : OperatorCoefficients n N ι)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) (inA : Bool)
    (A : Finset (Fin l.length)) (Je : List ι × ℤ) (b : Bool) : ℂ :=
  (substitutedValue oN inA Je.1 (L inA Je.1 (wordsAt inA l A) Je.2 b)
    (((List.finRange l.length).filter fun a => a ∈ A).map l.get)
    (coefficientDegree n ι inA Je.1 (wordsAt inA l A) +
      (((List.finRange l.length).filter fun a => a ∈ A).map fun a =>
        (l.get a).1.elim (fun _ => 0) fun c => c.2.2).sum) F (othersThan l A)).coeff (e - Je.2)

/-- The sign of the term of the word `J` at the positions `A`. -/
def operatorSign (l : List (compositeSpace n N ι ρ aPart deg).Point) (inA : Bool)
    (A : Finset (Fin l.length)) (J : List ι) : ℤˣ :=
  let inside := (List.finRange l.length).filter fun a => a ∈ A
  sortingSign ((inside ++ (List.finRange l.length).filter fun a => a ∉ A).map fun a =>
      ((compositeSpace n N ι ρ aPart deg).degree (l.get a).1, a.1)) *
    (formParity ((coefficientDegree n ι inA J (wordsAt inA l A), 0) ::
      (inside.map fun a => (l.get a).1.elim (fun _ => 0) fun c => c.2.2).zip
        ((inside.map l.get).map fun x =>
          (compositeSpace n N ι ρ aPart deg).degree x.1))).negOnePow

/-- The operator as the sum of its terms. -/
theorem seriesOperator_eq_sum_terms (oN : Manifold.Orientation (𝓡 n) N)
    (L : OperatorCoefficients n N ι)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    seriesOperator oN L F l e = ∑ inA : Bool,
      ∑ A ∈ (Finset.univ : Finset (Fin l.length)).powerset.filter (fun A =>
          ∀ a ∈ A, ∃ I, CompositeIndex.block? (l.get a).1 = some (inA, I)),
        ∑ᶠ Je : List ι × ℤ, ((operatorSign l inA A Je.1 : ℤ) : ℂ) *
          (operatorTerm oN L F l e inA A Je true +
            Complex.I * operatorTerm oN L F l e inA A Je false) :=
  rfl

/-- A substituted value reads the functional at one list, of the weight of the new word plus
that of the other variables. -/
theorem coeff_substitutedValue_congr (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool)
    (J : List ι) {k : ℕ} (L : (y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ)
    {F G : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ)
    (h : ∀ l, listWeight l = J.length + listWeight rest → (F l).coeff m = (G l).coeff m) :
    (substitutedValue oN inA J L S q F rest).coeff m =
      (substitutedValue oN inA J L S q G rest).coeff m := by
  simp only [substitutedValue]
  split_ifs with hJ hσ
  · exact h _ (by simp [listWeight])
  · rfl
  · rw [HahnSeries.coeff_smul, HahnSeries.coeff_smul, h rest]
    simp [not_not.1 hJ]

variable {L : OperatorCoefficients n N ι} (oN : Manifold.Orientation (𝓡 n) N)
  {F G : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- Where a coefficient vanishes the term vanishes. -/
theorem operatorTerm_eq_zero_of_coefficient
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) (inA : Bool)
    (A : Finset (Fin l.length)) (Je : List ι × ℤ) (b : Bool)
    (h : L inA Je.1 (wordsAt inA l A) Je.2 b = 0) :
    operatorTerm oN L F l e inA A Je b = 0 := by
  rw [operatorTerm, h, ← zero_smul ℝ (0 : (y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin _]→L[ℝ] ℝ),
    substitutedValue_smul oN _ _ _ _ _ _ hF]
  simp

/-- A term reads only orders lower by the order of its coefficient. -/
theorem operatorTerm_congr (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ)
    (inA : Bool) (A : Finset (Fin l.length))
    (hA : ∀ a ∈ A, ∃ I, CompositeIndex.block? (l.get a).1 = some (inA, I))
    (Je : List ι × ℤ) (b : Bool)
    (h : ∀ l' e', 2 * e' + listWeight l' = 2 * e + listWeight l - (2 * Je.2 +
      (((wordsAt inA l A).map List.length).sum : ℕ) - (Je.1.length : ℕ)) →
      (F l').coeff e' = (G l').coeff e') :
    operatorTerm oN L F l e inA A Je b = operatorTerm oN L G l e inA A Je b :=
  coeff_substitutedValue_congr oN _ _ _ _ _ _ _ fun l' hl' => h l' _ (by
    rw [hl', listWeight_eq_words_add_others inA l A hA]
    ring)

/-- The coefficient of a generator's operator reads only lower orders. -/
theorem seriesOperator_congr (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (hG : G ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ)
    (h : ∀ l' e', 2 * e' + listWeight l' < 2 * e + listWeight l →
      (F l').coeff e' = (G l').coeff e') :
    seriesOperator oN L F l e = seriesOperator oN L G l e := by
  simp only [seriesOperator_eq_sum_terms]
  refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun A hA =>
    finsum_congr fun Je => ?_
  have hb : ∀ b, operatorTerm oN L F l e inA A Je b = operatorTerm oN L G l e inA A Je b := by
    intro b
    by_cases hz : L inA Je.1 (wordsAt inA l A) Je.2 b = 0
    · rw [operatorTerm_eq_zero_of_coefficient oN hF _ _ _ _ _ _ hz,
        operatorTerm_eq_zero_of_coefficient oN hG _ _ _ _ _ _ hz]
    · refine operatorTerm_congr oN l e inA A (Finset.mem_filter.1 hA).2 Je b fun l' e' he => ?_
      have := (((hL inA _).2 Je.1 Je.2 b).2 hz).2.1
      exact h l' e' (by omega)
  rw [hb, hb]

/-- A generator raises the bound of the order. -/
theorem seriesOperator_eq_zero_of_le (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ)
    (he : 2 * e + listWeight l ≤ c) :
    seriesOperator oN L F l e = 0 := by
  rw [seriesOperator_congr oN hL hF (Submodule.zero_mem _) l e fun l' e' h' => by
    rw [hc l' e' (by omega)]; rfl]
  simp only [seriesOperator_eq_sum_terms]
  refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A _ =>
    finsum_eq_zero_of_forall_eq_zero fun Je => mul_eq_zero_of_right _ ?_
  simp [operatorTerm, substitutedValue]

/-- On a functional of bounded order finitely many words and powers of `ħ` contribute, also over
all the coefficients of `ħ` up to a given one. -/
theorem finite_operatorTerm (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) (inA : Bool)
    (A : Finset (Fin l.length))
    (hA : ∀ a ∈ A, ∃ I, CompositeIndex.block? (l.get a).1 = some (inA, I)) :
    {Je : List ι × ℤ | ∃ e' ≤ e, ∃ b, operatorTerm oN L F l e' inA A Je b ≠ 0}.Finite := by
  set σ : ℤ := ((((wordsAt inA l A).map List.length).sum : ℕ) : ℤ) with hσ
  refine ((hL inA (wordsAt inA l A)).1.biUnion fun J _ =>
    (Set.finite_Icc ((-(σ - (J.length : ℕ))) / 2)
      ((2 * e + listWeight l - c - σ + (J.length : ℕ)) / 2)).image
      (fun x => (J, x))).subset fun Je ⟨e', he, b, hb⟩ => ?_
  have hne : L inA Je.1 (wordsAt inA l A) Je.2 b ≠ 0 := fun hz =>
    hb (operatorTerm_eq_zero_of_coefficient oN hF _ _ _ _ _ _ hz)
  have hpos := (((hL inA _).2 Je.1 Je.2 b).2 hne).2.1
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
  refine ⟨Je.1, ⟨_, _, hne⟩, Je.2, ⟨by omega, ?_⟩, rfl⟩
  by_contra hlt
  refine hb ((operatorTerm_congr oN (G := 0) l e' inA A hA Je b fun l' e'' h' => ?_).trans ?_)
  · rw [hc l' e'' (by omega)]
    rfl
  · simp [operatorTerm, substitutedValue]

end QuantisationTheory.BVBFV
