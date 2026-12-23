/-
Cutting cells along normal curves lowers one number unless prisms over lakes are cut off.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Prism
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The complexity of cells

The census of a cell, read lexicographically as weight, bridge darts, cap darts, glued rim darts
and lakes, is one number, its complexity, as long as the cell is small.  A piece of a cell is left
when disjoint far sides of normal curves are cut off; its census is that of the cell less the far
sides with one new corner for each crossed edge and one new lake for each curve.  A piece is never
more complex than the cell and is as complex only if all its far sides are prisms over lakes.

## Main definitions

* `PatternedComplex.IsPiece`, `PatternedComplex.pieceComplexity`, `PatternedComplex.complexity`.

## Main results

* `PatternedComplex.IsPiece.complexity_le_and`: no piece is more complex than the cell.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

open scoped Classical

/-- Five numbers below 256 written as one. -/
def censusCode (w b c r l : ℕ) : ℕ :=
  (((w * 256 + b) * 256 + c) * 256 + r) * 256 + l

/-- The complexity of a cell, given by the set of its darts. -/
noncomputable def complexity (K : Finset (Fin C.size)) : ℕ :=
  censusCode (weight K) (bridgeDarts K).card (capDarts K).card (rimDarts K).card (lakes K).card

/-- The curves crossing the edges of `X i` bound a piece of the cell `K` and have the disjoint far
sides `T i`. -/
structure IsPiece {n : ℕ} (K : Finset (Fin C.size)) (X T : Fin n → Finset (Fin C.size)) : Prop where
  /-- Each curve obeys the rules. -/
  normal : ∀ i, C.IsNormalCrossing (X i)
  /-- The far sides are sides. -/
  side : ∀ i, C.IsCurveSide (X i) (T i)
  /-- The far sides lie in the cell. -/
  subset : ∀ i, T i ⊆ K
  /-- A far side has a tail. -/
  nonempty : ∀ i, (T i).Nonempty
  /-- The far sides are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (T i) (T j)

/-- The lakes of the cell that reach into a piece. -/
noncomputable def keptLakes {n : ℕ} (K : Finset (Fin C.size))
    (X T : Fin n → Finset (Fin C.size)) : Finset (Fin C.size) :=
  {d ∈ K | C.kind d = .lake ∧ ∀ i, d ∈ T i → C.Crosses (X i) d}.image regionKey

/-- The complexity of a piece: the far sides go, each crossed edge gives a corner with three
darts, each arc in a glued region a rim dart and each curve a lake. -/
noncomputable def pieceComplexity {n : ℕ} (K : Finset (Fin C.size))
    (X T : Fin n → Finset (Fin C.size)) : ℕ :=
  censusCode
    (K.card - ∑ i, (T i).card + 3 * ∑ i, (legDarts (X i) (T i)).card +
      3 * ((bridgeDarts K).card - ∑ i, (bridgeDarts (innerDarts (X i) (T i))).card))
    ((bridgeDarts K).card - ∑ i, (bridgeDarts (innerDarts (X i) (T i))).card)
    ((capDarts K).card - ∑ i, (capDarts (innerDarts (X i) (T i))).card)
    ((rimDarts K).card - ∑ i, (rimDarts (innerDarts (X i) (T i))).card +
      ∑ i, {d ∈ legDarts (X i) (T i) | C.kind d = .glued}.card)
    ((keptLakes K X T).card + n)

/-- Small weight keeps every entry of a census small. -/
theorem card_le_weight (K : Finset (Fin C.size)) :
    K.card ≤ weight K ∧ (bridgeDarts K).card ≤ weight K ∧ (capDarts K).card ≤ K.card ∧
      (rimDarts K).card ≤ K.card ∧ (lakes K).card ≤ K.card :=
  ⟨Nat.le_add_right _ _, (Finset.card_filter_le _ _).trans (Nat.le_add_right _ _),
    Finset.card_filter_le _ _, Finset.card_filter_le _ _,
    Finset.card_image_le.trans (Finset.card_filter_le _ _)⟩

namespace IsPiece

variable {n : ℕ} {K : Finset (Fin C.size)} {X T : Fin n → Finset (Fin C.size)}
  (h : IsPiece K X T)
include h

/-- The darts of one kind on the far sides are no more than those of the cell. -/
theorem sum_card_filter_le (p : Fin C.size → Prop) [DecidablePred p] :
    ∑ i, {d ∈ innerDarts (X i) (T i) | p d}.card ≤ {d ∈ K | p d}.card := by
  have hd : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin n))
      fun i => {d ∈ innerDarts (X i) (T i) | p d} := fun i _ j _ hij =>
    (h.disjoint hij).mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  rw [← Finset.card_biUnion hd]
  exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ =>
    Finset.filter_subset_filter _ ((Finset.filter_subset _ _).trans (h.subset i)))

/-- A piece is no more complex than the cell, and as complex only if all its far sides are prisms
over lakes. -/
theorem complexity_le_and (hV : C.IsVertexCapped) (hB : C.IsBridgeless) (hw : weight K ≤ 120) :
    pieceComplexity K X T ≤ complexity K ∧
      (pieceComplexity K X T = complexity K → ∀ i, IsPrismSide (X i) (T i)) := by
  obtain ⟨hK₁, hK₂, hK₃, hK₄, hK₅⟩ := card_le_weight K
  have hsT : ∑ i, (T i).card ≤ K.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => h.disjoint hij)]
    exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ => h.subset i)
  have hn : n ≤ ∑ i, (T i).card :=
    le_of_eq_of_le (by simp) (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin n => 1)
      fun i _ => Finset.card_pos.2 (h.nonempty i))
  have hsL : (∑ i, 3 * (legDarts (X i) (T i)).card) ≤
      ∑ i, ((T i).card + 3 * (bridgeDarts (innerDarts (X i) (T i))).card) :=
    Finset.sum_le_sum fun i _ => (h.side i).three_mul_legs_le hV hB (h.normal i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsL
  have hsB : ∑ i, (bridgeDarts (innerDarts (X i) (T i))).card ≤ (bridgeDarts K).card :=
    h.sum_card_filter_le _
  have hsC : ∑ i, (capDarts (innerDarts (X i) (T i))).card ≤ (capDarts K).card :=
    h.sum_card_filter_le _
  have hsR : ∑ i, (rimDarts (innerDarts (X i) (T i))).card ≤ (rimDarts K).card :=
    h.sum_card_filter_le _
  have hsG : ∑ i, {d ∈ legDarts (X i) (T i) | C.kind d = .glued}.card ≤ ∑ i, (T i).card :=
    Finset.sum_le_sum fun i _ => (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
  have hkl : (keptLakes K X T).card ≤ K.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  by_cases hb : ∀ i, bridgeDarts (innerDarts (X i) (T i)) = ∅
  · have hr' : ∀ i ∈ Finset.univ, {d ∈ legDarts (X i) (T i) | C.kind d = .glued}.card ≤
        (rimDarts (innerDarts (X i) (T i))).card :=
      fun i _ => (h.side i).card_glued_legs_le hV (h.normal i) (hb i)
    have hsG' := Finset.sum_le_sum hr'
    by_cases hc : ∀ i, capDarts (innerDarts (X i) (T i)) = ∅
    · by_cases hr : ∀ i, (rimDarts (innerDarts (X i) (T i))).card ≤
          {d ∈ legDarts (X i) (T i) | C.kind d = .glued}.card
      · have hu : ∀ i, (∀ a ∈ T i, ¬ C.Crosses (X i) a → C.kind a = .lake) ∧
            ∃ u ∈ T i, ¬ C.Crosses (X i) u := fun i =>
          (h.side i).exists_uncrossed_lake hV (h.normal i) (h.nonempty i) (hb i) (hc i) (hr i)
        choose u huT hu' using fun i => (hu i).2
        have hwhole : ∀ i, ∀ a ∈ T i, ¬ C.Crosses (X i) a → ∀ b, C.SameRegion a b →
            b ∈ T i ∧ ¬ C.Crosses (X i) b := fun i a ha hca b hab => by
          obtain ⟨m, rfl⟩ := SameRegion.exists_iterate hab
          exact ⟨(h.side i).iterate_next_mem ha hca m, fun hc' => hca (hc'.congr hab.symm)⟩
        have hinj : Function.Injective fun i => regionKey (u i) := fun i j hij => by
          by_contra hne
          exact Finset.disjoint_left.1 (h.disjoint hne)
            (hwhole i _ (huT i) (hu' i) _ (regionKey_eq_iff.1 hij)).1 (huT j)
        have hout : ∀ i, ∀ a ∈ T i, ¬ C.Crosses (X i) a → regionKey a ∉ keptLakes K X T :=
          fun i a ha hca hmem => by
            obtain ⟨b, hb', hkey⟩ := Finset.mem_image.1 hmem
            obtain ⟨hbT, hbc⟩ := hwhole i a ha hca b (regionKey_eq_iff.1 hkey).symm
            exact hbc ((Finset.mem_filter.1 hb').2.2 i hbT)
        have hdisj : Disjoint (keptLakes K X T) (Finset.univ.image fun i => regionKey (u i)) := by
          refine Finset.disjoint_right.2 fun k hk => ?_
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
          exact hout i _ (huT i) (hu' i)
        have hcard : (keptLakes K X T ∪ Finset.univ.image fun i => regionKey (u i)).card =
            (keptLakes K X T).card + n := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
            Finset.card_fin]
        have hin : ∀ i, ∀ a ∈ T i, ¬ C.Crosses (X i) a → regionKey a ∈ lakes K := fun i a ha hca =>
          Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨h.subset i ha, (hu i).1 a ha hca⟩, rfl⟩
        have hsub : keptLakes K X T ∪ (Finset.univ.image fun i => regionKey (u i)) ⊆ lakes K := by
          refine Finset.union_subset ?_ fun k hk => ?_
          · exact Finset.image_subset_image fun d hd => Finset.mem_filter.2
              ⟨(Finset.mem_filter.1 hd).1, (Finset.mem_filter.1 hd).2.1⟩
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
            exact hin i _ (huT i) (hu' i)
        have hle := Finset.card_le_card hsub
        simp only [pieceComplexity, complexity, censusCode, weight] at *
        refine ⟨by omega, fun heq i => ?_⟩
        refine (h.side i).isPrismSide_of_unique hV hB (h.normal i) (hb i) (hr i) (huT i)
          ((hu i).1 _ (huT i) (hu' i)) (hu' i) fun a ha hca => ?_
        have hmem := hin i a ha hca
        rw [← Finset.eq_of_subset_of_card_le hsub (by omega), Finset.mem_union] at hmem
        rcases hmem with hmem | hmem
        · exact absurd hmem (hout i a ha hca)
        · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
          obtain rfl : j = i := by
            by_contra hne
            exact Finset.disjoint_left.1 (h.disjoint hne)
              (hwhole j _ (huT j) (hu' j) _ (regionKey_eq_iff.1 hj)).1 ha
          exact regionKey_eq_iff.1 hj
      · obtain ⟨i, hi⟩ := not_forall.1 hr
        have hlt := Finset.sum_lt_sum hr' ⟨i, Finset.mem_univ i, lt_of_not_ge hi⟩
        simp only [pieceComplexity, complexity, censusCode, weight] at *
        exact ⟨by omega, fun h' => by omega⟩
    · obtain ⟨i, hi⟩ := not_forall.1 hc
      have hpos := Finset.single_le_sum (f := fun i => (capDarts (innerDarts (X i) (T i))).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hi)
      simp only [pieceComplexity, complexity, censusCode, weight] at *
      exact ⟨by omega, fun h' => by omega⟩
  · obtain ⟨i, hi⟩ := not_forall.1 hb
    have hpos := Finset.single_le_sum (f := fun i => (bridgeDarts (innerDarts (X i) (T i))).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hi)
    simp only [pieceComplexity, complexity, censusCode, weight] at *
    exact ⟨by omega, fun h' => by omega⟩

end IsPiece

end NormalSurfaces.Knottedness.PatternedComplex
