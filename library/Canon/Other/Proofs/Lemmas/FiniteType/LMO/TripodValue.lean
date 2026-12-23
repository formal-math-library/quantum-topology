import Canon.Other.Proofs.Lemmas.Braid.Dehornoy.Basic
import Canon.Other.Proofs.Lemmas.Braid.Word.NatGenerator
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CommutatorInsertion

/-!
# The value of a conjugate of the Borromean braid

Up to two brackets the value of a conjugate of the commutator of the full twists of the strands
`0, 1` and `1, 2` is one plus the commutator of two chords at the image of the strand `1`.

## Main definitions

* `Canon.FiniteType.StrandBlocks.tripodSeries`: the commutator of two chords from one strand.

## Main results

* `Canon.FiniteType.StrandBlocks.exists_placeValue_conj_sub_mem`.
-/

noncomputable section

open scoped commutatorElement

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion BraidGroup

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The commutator of the chords from the strand `q` to the strands `r` and `p`. -/
def tripodSeries (R : Type*) [CommRing R] (q r p : Fin n) : gradedCompletion (degree R n) :=
  chordSeries q r * chordSeries q p - chordSeries q p * chordSeries q r

/-- A commutator has abelian image zero. -/
theorem abelianSeries_tripodSeries (q r p : Fin n) : abelianSeries (tripodSeries R q r p) = 0 :=
  (map_sub abelianSeries _ _).trans (by rw [map_mul, map_mul, mul_comm, sub_self])

/-- Renaming strands renames a commutator of chords. -/
theorem relabel_tripodSeries (σ : Equiv.Perm (Fin n)) (q r p : Fin n) :
    relabel σ (tripodSeries R q r p) = tripodSeries R (σ q) (σ r) (σ p) := by
  refine GradedCompletion.ext fun d => ?_
  rw [relabel, component_strandMapSeries', tripodSeries, tripodSeries,
    component_chordSeries_commutator, component_chordSeries_commutator]
  split_ifs
  · simp only [map_sub, map_mul, strandMap_symm_chord]
  · exact map_zero _

variable [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} (hΦ : IsDrinfeldSeries Φ)
include hΦ

omit hΦ in
/-- The permutation of a word read backwards. -/
theorem toPerm_ofWord_reverse : ∀ w : BraidWord n,
    toPerm (ofWord w.reverse) = (toPerm (ofWord w))⁻¹
  | [] => by simp
  | (i, b) :: w => by
    cases b <;> simp [ofWord_append, ofWord_cons, toPerm_ofWord_reverse w, Equiv.swap_inv]

/-- A conjugate of the Borromean braid has a word whose value is one plus a commutator of chords
up to two brackets. -/
theorem exists_placeValue_conj_sub_mem (hn : 3 ≤ n) (g : BraidGroup n) :
    ∃ c : BraidWord n,
      ofWord c = g * ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆ * g⁻¹ ∧ ofWord c ∈ abelianKernel hΦ ∧
        toChordSeries (placeValue Φ c) - 1 -
          toChordSeries (tripodSeries R (toPerm g ⟨1, by omega⟩) (toPerm g ⟨2, by omega⟩)
            (toPerm g ⟨0, by omega⟩)) ∈ bracketSeries R n 2 := by
  set i : Fin (n - 1) := ⟨0, by omega⟩
  set j : Fin (n - 1) := ⟨1, by omega⟩
  set A : BraidGroup n := σ i * σ i with hA
  set B : BraidGroup n := σ j * σ j with hB
  have hAπ : toPerm A = 1 := by simp [hA]
  have hBπ : toPerm B = 1 := by simp [hB]
  obtain ⟨u, rfl⟩ := ofWord_surjective g
  set b : BraidWord n := [(i, true), (i, true), (j, true), (j, true), (i, false), (i, false),
    (j, false), (j, false)] with hb
  have hbw : ofWord b = A * B * A⁻¹ * B⁻¹ := by simp [hb, hA, hB, mul_assoc]
  have hword : ofWord (u ++ b ++ FreeGroup.invRev u) =
      ofWord u * ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆ * (ofWord u)⁻¹ := by
    rw [ofWord_append, ofWord_append, hbw, ofWord_invRev, natGen_of_lt (show 0 < n - 1 by omega),
      natGen_of_lt (show 1 < n - 1 by omega), commutatorElement_def, sq, sq]
  have hker : ofWord (u ++ b ++ FreeGroup.invRev u) ∈ abelianKernel hΦ := by
    rw [ofWord_append, ofWord_append, hbw, ofWord_invRev]
    exact conj_mem_abelianKernel hΦ _ (commutator_mem_abelianKernel hΦ hAπ hBπ)
  refine ⟨u ++ b ++ FreeGroup.invRev u, hword, hker, ?_⟩
  set h : BraidGroup n := (ofWord u.reverse)⁻¹ with hh
  have hrev : ofWord (u ++ b ++ FreeGroup.invRev u).reverse =
      h * ((B * A)⁻¹ * (B * A * B⁻¹ * A⁻¹) * (B * A)⁻¹⁻¹) * h⁻¹ := by
    have e : (FreeGroup.invRev u).reverse = FreeGroup.invRev u.reverse := by
      simp [FreeGroup.invRev, List.map_reverse]
    rw [List.reverse_append, List.reverse_append, ofWord_append, ofWord_append, e, ofWord_invRev,
      show ofWord b.reverse = B⁻¹ * A⁻¹ * B * A by simp [hb, hA, hB, mul_assoc]]
    simp only [hh]
    group
  set T := tripodSeries R (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ ⟨0, by omega⟩
  have hTT : chordSeries (R := R) (BraidGroup.left j) (BraidGroup.right j) *
        chordSeries (BraidGroup.left i) (BraidGroup.right i) -
      chordSeries (BraidGroup.left i) (BraidGroup.right i) *
        chordSeries (BraidGroup.left j) (BraidGroup.right j) = T := by
    have hc : chordSeries (R := R) (BraidGroup.left i) (BraidGroup.right i) =
        chordSeries (BraidGroup.right i) (BraidGroup.left i) := by
      refine GradedCompletion.ext fun d => ?_
      simp only [chordSeries, component_of]
      split_ifs <;> simp [chord_comm]
    rw [hc]
    rfl
  have hT : abelianSeries T = 0 := abelianSeries_tripodSeries _ _ _
  have hC : toPerm (B * A * B⁻¹ * A⁻¹) = 1 := by simp [hAπ, hBπ]
  have hinner : toChordSeries (braidSeries hΦ
      ((B * A)⁻¹ * (B * A * B⁻¹ * A⁻¹) * (B * A)⁻¹⁻¹) - 1 - T) ∈ bracketSeries R n 2 := by
    have h0 := braidSeries_twist_commutator_sub_mem hΦ j i
    rw [hTT] at h0
    have h1 := braidSeries_conj_sub_mem hΦ (B * A)⁻¹ hC hT h0
    rwa [show toPerm (B * A)⁻¹ = 1 by simp [hAπ, hBπ], relabel_one] at h1
  have hperm : toPerm ((B * A)⁻¹ * (B * A * B⁻¹ * A⁻¹) * (B * A)⁻¹⁻¹) = 1 := by simp [hAπ, hBπ]
  have hmain := braidSeries_conj_sub_mem hΦ h hperm hT hinner
  rw [← hrev, show toPerm h = toPerm (ofWord u) by
      rw [hh, map_inv, toPerm_ofWord_reverse, inv_inv],
    relabel_tripodSeries] at hmain
  rw [placeValue_eq_relabel_braidSeries hΦ, hker.1, relabel_one]
  rw [toChordSeries_sub', toChordSeries_sub', map_one] at hmain
  exact hmain

end Canon.FiniteType.StrandBlocks

end
