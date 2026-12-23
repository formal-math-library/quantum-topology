/-
Many fields of one letter in one part of the boundary give zero at each order.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Bound

/-!
# Many fields of one letter

A field of one letter is in no component or in a component with a residual coordinate of its own.
So at each order in the vertices sums over graphs with marked variables vanish on more fields of
one letter in one part of the boundary than there are residual coordinates, letters in the other
part and fields at bulk vertices together.

## Main results

* `QuantisationTheory.BVBFV.coeff_markedSum_eq_zero_of_manyLetters`
-/

open scoped Manifold ContDiff
open Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- **The fields of one letter** are at most the residual coordinates, the letters in the other
part and the fields at bulk vertices. -/
theorem card_letter_le {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    (inA : Bool) :
    (Finset.univ.filter fun a => isLetterVariable inA (l.get a)).card ≤
      ∑ v, V.arity (τ v) + (l.map (sideWeight (!inA))).sum +
        (Finset.univ.filter fun a => isResidualVariable (l.get a)).card := by
  classical
  set m : Fin l.length → PairMark := fun a =>
    if ∀ c, ¬ IsLeafPair P a c then PairMark.single else PairMark.free
  have hR : RespectsMarks m P := fun a => by
    by_cases h : ∀ c, ¬ IsLeafPair P a c <;> simp [m, h]
  have hleaf : ∀ a, isLetterVariable inA (l.get a) → ¬ (∀ c, ¬ IsLeafPair P a c) →
      ∃ c, IsLeafPair P a c ∧ isResidualVariable (l.get c) := by
    intro a ha h
    push Not at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c, hc, ?_⟩
    rcases hc with ⟨b, p, -, hp, hb⟩ | ⟨b, p, -, hp, hb⟩
    · have e := block_eq_none_of_isGraph hP _ _ hp
      unfold isLetterVariable at ha
      rw [e] at ha
      exact absurd ha Bool.false_ne_true
    · unfold isResidualVariable
      rw [block_eq_none_of_isGraph hP _ _ hp]
      rfl
  rw [← Finset.card_filter_add_card_filter_not (fun a => ∀ c, ¬ IsLeafPair P a c),
    Finset.filter_filter, Finset.filter_filter]
  refine add_le_add (le_trans (Finset.card_le_card fun a ha => ?_)
    (card_single_letter_le hP hR inA)) ?_
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, if_pos h2, h1⟩
  · refine Finset.card_le_card_of_injOn
      (fun a => if h : ∃ c, IsLeafPair P a c then h.choose else a) (fun a ha => ?_)
      fun a ha a' ha' h => ?_
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
      obtain ⟨c, hc, hres⟩ := hleaf a h1 h2
      have hex : ∃ c, IsLeafPair P a c := ⟨c, hc⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      simp only [dif_pos hex, IsLeafPair.unique hP hex.choose_spec hc]
      exact hres
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
      obtain ⟨-, h1', h2'⟩ := Finset.mem_filter.1 ha'
      push Not at h2 h2'
      simp only [dif_pos h2, dif_pos h2'] at h
      have hc := h2'.choose_spec
      rw [← h] at hc
      exact IsLeafPair.unique hP h2.choose_spec.symm hc.symm

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- **Too many fields of one letter in one part of the boundary.** -/
theorem coeff_markedSum_eq_zero_of_manyLetters {K : ℕ} (inA : Bool)
    (ys l : List (G.variables ι).Point)
    (h : K * maxArity V + ((ys ++ l).map (sideWeight (!inA))).sum +
      (ys ++ l).countP isResidualVariable < (ys ++ l).countP (isLetterVariable inA)) :
    PowerSeries.coeff K (markedSum oM oN V ys l) = 0 := by
  classical
  set L := ys.map (·, PairMark.single) ++ l.map (·, PairMark.free) with hL
  rw [markedSum, ← hL, seamMarked, markedState, PowerSeries.coeff_mk]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => ?_)
  exfalso
  obtain ⟨hP, -⟩ := (Finset.mem_filter.1 hP).2
  have h1 := card_letter_le hP inA
  have h2 := sum_arity_le (V := V) τ
  have hmap : L.map Prod.fst = ys ++ l := by simp [hL, Function.comp_def]
  simp only [card_filter_get] at h1
  rw [hmap] at h1
  omega

end QuantisationTheory.BVBFV
