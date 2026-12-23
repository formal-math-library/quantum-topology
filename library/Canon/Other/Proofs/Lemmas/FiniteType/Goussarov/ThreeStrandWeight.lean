import Canon.Other.Proofs.Lemmas.FiniteType.Chord.FourTermTravel
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# A weight of order 2 on three strands

The weight that sees only the diagrams of two chords sharing one strand whose other ends lie on
the two further strands; its value is the sign of the arrangement. It satisfies the four-term
relations, and so tells apart the two orders of stacking two such chords.
-/

namespace Canon.FiniteType.ThreeStrands

/-- The sign of three words of chord ends: on the strand `σ 0` the chord to `σ 1` lies below the
chord to `σ 2`. -/
def signOf (v : Fin 3 → List (Fin 2)) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 3), ∑ x : Fin 2,
    if v (σ 0) = [x, x.rev] ∧ v (σ 1) = [x] ∧ v (σ 2) = [x.rev] then
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) else 0

theorem signOf_map (e : Equiv.Perm (Fin 2)) (v : Fin 3 → List (Fin 2)) :
    signOf (fun i => (v i).map e) = signOf v := by
  have hrev : ∀ (e : Equiv.Perm (Fin 2)) (x : Fin 2), e x.rev = (e x).rev := by decide
  refine Finset.sum_congr rfl fun σ _ => (Fintype.sum_equiv e _ _ fun x => ?_).symm
  have hinj : Function.Injective (List.map e) := List.map_injective_iff.2 e.injective
  refine if_congr ?_ rfl rfl
  rw [← hrev, ← hinj.eq_iff (a := v (σ 0)), ← hinj.eq_iff (a := v (σ 1)),
    ← hinj.eq_iff (a := v (σ 2))]
  simp

/-- The weight of order 2 on three strands. -/
noncomputable def weight : ChordDiagram (Skeleton.strands 3) 2 → ℤ :=
  Quotient.lift (fun w => signOf fun i => w.word (.inr i)) fun v w h => by
    obtain ⟨e, he⟩ := h
    exact (signOf_map e _).symm.trans (congrArg signOf (funext fun i => he (.inr i)))

theorem weight_mk (w : ChordWord (Skeleton.strands 3) (Fin 2)) :
    weight (.mk w) = signOf fun i => w.word (.inr i) := rfl

/-- The lists of at most three ends of two chords. -/
def shortLists : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

theorem mem_shortLists : ∀ l : List (Fin 2), l.length ≤ 3 → l ∈ shortLists
  | [], _ => by decide
  | [a], _ => by revert a; decide
  | [a, b], _ => by revert a b; decide
  | [a, b, c], _ => by revert a b c; decide
  | _ :: _ :: _ :: _ :: _, h => by simp at h

theorem travel_signOf : ∀ u ∈ shortLists, ∀ v ∈ shortLists, ∀ w ∈ shortLists,
    ∀ x m : Fin 2, x ≠ m →
      (∀ y, u.count y + v.count y + w.count y = if y = m then 1 else 2) →
        travel x m u (fun r => signOf ![r, v, w]) + travel x m v (fun r => signOf ![u, r, w]) +
          travel x m w (fun r => signOf ![u, v, r]) = 0 := by
  decide

theorem satisfiesFourTerm_weight : SatisfiesFourTerm weight := by
  intro T
  let g : Fin 3 → List (Fin 2) := fun i => T.word (.inr i)
  have hcount : ∀ y, (g 0).count y + (g 1).count y + (g 2).count y =
      if y = T.movingChord then 1 else 2 := fun y => by
    simpa [g, Fin.sum_univ_three] using T.count_eq y
  have hlen : (g 0).length + (g 1).length + (g 2).length = 3 := by
    have hl : ∀ l : List (Fin 2), l.length = l.count 0 + l.count 1 := fun l => by
      simpa [Fin.sum_univ_two] using (Multiset.sum_count_eq_card (s := Finset.univ)
        (m := (l : Multiset (Fin 2))) (by simp)).symm
    have h0 := hcount 0
    have h1 := hcount 1
    have h01 : ∀ m : Fin 2, (if (0 : Fin 2) = m then 1 else 2) +
        (if (1 : Fin 2) = m then 1 else 2) = 3 := by decide
    have := h01 T.movingChord
    rw [hl, hl, hl]
    omega
  refine (T.sum_fixedEnds weight (fun v => signOf fun i => v (.inr i)) fun w => rfl).trans ?_
  refine Eq.trans ?_ (travel_signOf (g 0) (mem_shortLists _ (by omega)) (g 1)
    (mem_shortLists _ (by omega)) (g 2) (mem_shortLists _ (by omega)) T.fixedChord
    T.movingChord T.fixedChord_ne_movingChord hcount)
  rw [Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_three]
  rfl

end Canon.FiniteType.ThreeStrands
