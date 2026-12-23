/-
The operators of the faces with a mark raise the excess of `𝔸` over `𝔹` in BF theory.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Excess
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Lowering
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedCoefficients

/-!
# The excess of letters in BF theory

An internal edge joins an `A` to a `B`.  So in a collapsed graph the fields `A` less the fields `B`
at the vertices are the letters `𝔸` that it multiplies with less those that it takes away, or the
letters `𝔹` that it takes away less those that it multiplies with.  In BF theory every vertex has
more `A` than `B`, so the operators of the faces with a mark raise the excess of `𝔸` over `𝔹`.

## Main definitions

* `QuantisationTheory.BVBFV.HasMoreLetters`: coefficients of operators that raise the excess.

## Main results

* `QuantisationTheory.BVBFV.hasMoreLetters_markGenerator`: **those of the faces with a mark do.**
* `QuantisationTheory.BVBFV.mem_excessRaising`: **their operators raise the excess.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Graphs

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type}

/-- The sign of a part of the boundary: one for that of `𝔸`. -/
def partSign (inA : Bool) : ℤ :=
  if inA then 1 else -1

variable {V : Interaction n M ι} {G : GaugeData n M N} {S : List (G.variables ι).Point}

/-- **The letters of a collapsed graph**: those that it multiplies with less those that it takes
away are the fields `A` less the fields `B` at the vertices, with the sign of the part. -/
theorem partSign_mul_letters {k : ℕ} {τ : Fin (k + 1) → V.Monomial} {inA : Bool}
    (hS : IsOnPart G inA S)
    {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (hQ : IsCollapsedGraph V G τ S inA Q) :
    partSign inA * ((∑ b, ((blockAt G S b).2.length : ℤ)) - (externalWord V G τ S Q).length) =
      ∑ v, vertexExcess (V.field (τ v)) := by
  set s : HalfEdge V G τ S → ℤ := fun h => h.field.elim (fun _ => 1) fun _ => -1 with hs
  have hjoined : ∑ h ∈ Finset.univ.filter fun h => (Q h).isSome = true, s h = 0 := by
    refine Finset.sum_involution (fun h _ => (Q h).getD h) (fun h hh => ?_) (fun h hh _ => ?_)
      (fun h hh => ?_) fun h hh => ?_
    all_goals
      obtain ⟨h', he⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hh).2
      obtain ⟨he', ⟨i, hi, hi'⟩ | ⟨i, hi, hi'⟩, -⟩ := hQ.1 h h' he
    all_goals simp [hs, he, he', hi, hi']
    all_goals
      rintro rfl
      rw [hi] at hi'
      cases hi'
  have hrest : ∑ h ∈ Finset.univ.filter (fun h => ¬(Q h).isSome = true), s h =
      -partSign inA * (externalWord V G τ S Q).length := by
    rw [length_externalWord, Finset.sum_congr rfl fun h hh => ?_, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
    obtain ⟨i, hi⟩ := hQ.2 h (by simpa using (Finset.mem_filter.1 hh).2)
    cases inA <;> simp [hs, hi, partSign]
  have htot := Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => (Q h).isSome = true) s
  rw [hjoined, hrest, zero_add, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma] at htot
  have hword : ∀ b : Fin (boundaryCount G S), ∑ j, s (Sum.inr ⟨b, j⟩) =
      -partSign inA * (blockAt G S b).2.length := fun b => by
    have hb : (blockAt G S b).1 = inA := by
      obtain ⟨I, hI⟩ := hS _ (List.get_mem S ((boundaryPositions G S).get b))
      rw [blockAt, hI]
      rfl
    rw [Finset.sum_congr rfl fun j _ => ?_, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
    cases inA <;> simp [hs, HalfEdge.field, hb, partSign]
  rw [Finset.sum_congr rfl fun b _ => hword b, ← Finset.mul_sum] at htot
  have hv : ∑ v, ∑ j, s (Sum.inl ⟨v, j⟩) = ∑ v, vertexExcess (V.field (τ v)) := rfl
  rw [hv] at htot
  linarith

end Graphs

/-- The coefficients `L` multiply with more letters `𝔸` than they take away, and take away more
letters `𝔹` than they multiply with. -/
def HasMoreLetters {n : ℕ} {N ι : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (L : OperatorCoefficients n N ι) : Prop :=
  ∀ inA J Is e b, L inA J Is e b ≠ 0 →
    0 < partSign inA * (((Is.map List.length).sum : ℕ) - (J.length : ℤ))

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

/-- **The operators of the faces with a mark** have such coefficients if every vertex has more `A`
than `B`. -/
theorem hasMoreLetters_markGenerator {V : Interaction n P.M ι} (hV : HasMoreA V.field)
    {G : GaugeData n P.M P.N} (hA : IsClopen G.aPart) (φ : MarkFamily V G) :
    HasMoreLetters (markGenerator V G hA φ) := by
  intro inA J Is e b h
  obtain ⟨k, hk⟩ := exists_of_markGenerator_ne_zero hA h
  obtain ⟨hIs, -, τ, Q, g, hQ, -, rfl, -, -⟩ := exists_of_markCoefficient_ne_zero hA hk
  have := partSign_mul_letters (isOnPart_wordFields hA inA) hQ
  rw [sum_blockAt_wordFields hA inA hIs] at this
  rw [this]
  exact Finset.sum_pos (fun v _ => hV (τ v)) ⟨0, Finset.mem_univ _⟩

variable {ρ : Type} {deg : ρ → ℕ}

/-- The excess of a list is that of the collapsed words plus that of the other variables. -/
theorem listExcess_eq_words_add_others (inA : Bool)
    (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) (A : Finset (Fin l.length))
    (hA : ∀ a ∈ A, ∃ I, CompositeIndex.block? (l.get a).1 = some (inA, I)) :
    listExcess l = partSign inA * (((wordsAt inA l A).map List.length).sum : ℕ) +
      listExcess (othersThan l A) := by
  set f : (compositeSpace n P.N ι ρ P.aPart deg).Point → ℤ := fun x =>
    x.1.elim (fun _ => (0 : ℤ)) fun c => if c.1 then (c.2.1.1.length : ℤ) else -c.2.1.1.length
  have hsplit := (List.filter_append_perm (fun a => decide (a ∈ A))
    (List.finRange l.length)).map fun a => f (l.get a)
  have hl : listExcess l = ((List.finRange l.length).map fun a => f (l.get a)).sum := by
    conv_lhs => rw [← List.map_get_finRange l]
    rw [listExcess, List.map_map]
    rfl
  rw [hl, ← hsplit.sum_eq, List.map_append, List.sum_append, wordsAt, othersThan, listExcess,
    List.map_map, List.map_map]
  congr 1
  · rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    obtain ⟨I, hI⟩ := hA a (of_decide_eq_true (List.mem_filter.1 ha).2)
    simp only [Function.comp_apply, f]
    revert hI
    generalize (l.get a).1 = c
    rcases c with r | ⟨b, J, q⟩
    · simp [CompositeIndex.block?]
    · simp only [CompositeIndex.block?, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, -⟩
      cases b <;> simp [partSign]
  · simp [Function.comp_def, f]

variable (oN : Manifold.Orientation (𝓡 n) P.N)
  {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ}

/-- A substituted value reads the functional at a list whose excess is that of the new word plus
that of the other variables. -/
theorem substitutedValue_eq_zero (inA : Bool) (J : List ι) {k : ℕ}
    (L : (y : P.N) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (S : List (compositeSpace n P.N ι ρ P.aPart deg).Point) (q : ℕ)
    (rest : List (compositeSpace n P.N ι ρ P.aPart deg).Point)
    (h : ∀ l, listExcess l = partSign inA * J.length + listExcess rest → F l = 0) :
    substitutedValue oN inA J L S q F rest = 0 := by
  simp only [substitutedValue]
  split_ifs with hJ hσ
  · exact h _ (by cases inA <;> simp [listExcess, partSign])
  · rfl
  · rw [h rest (by simp [not_not.1 hJ]), smul_zero]

/-- **The operator of such coefficients raises the excess.** -/
theorem mem_excessRaising {L : OperatorCoefficients n P.N ι} (hL : HasMoreLetters L)
    {T : StateOperator P ι deg} (hT : ∀ F l e, ((T F).1 l).coeff e =
      seriesOperator P.boundaryOrientation L F.1 l e) : T ∈ excessRaising P ι deg := by
  refine fun c F hc l hl => HahnSeries.ext (funext fun e => (hT F l e).trans ?_)
  rw [seriesOperator_eq_sum_terms]
  refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A hA =>
    finsum_eq_zero_of_forall_eq_zero fun Je => mul_eq_zero_of_right _ ?_
  have hb : ∀ b, operatorTerm P.boundaryOrientation L F.1 l e inA A Je b = 0 := fun b => by
    by_cases hz : L inA Je.1 (wordsAt inA l A) Je.2 b = 0
    · exact operatorTerm_eq_zero_of_coefficient P.boundaryOrientation F.2.1.1 _ _ _ _ _ _ hz
    · rw [operatorTerm, substitutedValue_eq_zero P.boundaryOrientation inA Je.1 _ _ _ _
        fun l' hl' => hc l' ?_, HahnSeries.coeff_zero]
      have h₁ := hL _ _ _ _ _ hz
      have h₂ := listExcess_eq_words_add_others inA l A (Finset.mem_filter.1 hA).2
      rw [mul_sub] at h₁
      linarith
  rw [hb, hb, mul_zero, add_zero]

end QuantisationTheory.BVBFV
