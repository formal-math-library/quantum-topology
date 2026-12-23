import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.CubeEdge
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ChiRows

/-!
# The maps between neighbouring resolutions and the number of rows

A map at a pair of rows whose even matrix has no entry from both rows to none sends no set of rows
to a smaller one, and at the empty set it is multiplication by the first entry of that matrix.
The maps `χ₀`, `χ₁` are of this kind, with `x₁ - x₃` and `1` as the entry.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

namespace PairMap

variable {N K : ℕ} {R : Type*} [CommRing R] {U : Fin 2 → Matrix (Fin 2) (Fin 2) R}

/-- A map at a pair whose even matrix has no entry from both rows to none sends no set of rows to
a smaller one. -/
lemma exists_card_le_of_map_ne_zero (c : Fin N) (hU : U 0 0 1 = 0)
    (f : Finset (Fin (N * 2 + K)) → R) {S : Finset (Fin (N * 2 + K))} (h : map c U f S ≠ 0) :
    ∃ S', f S' ≠ 0 ∧ S'.card ≤ S.card := by
  rw [map_apply] at h
  obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨replaceSet c S T, fun h0 => hT (by rw [h0, mul_zero]), ?_⟩
  have hle : T.card ≤ (localSet c S).card := by
    by_contra hlt
    refine hT (mul_eq_zero_of_left ?_ _)
    revert hlt
    generalize localSet c S = A
    have cases4 : ∀ X : Finset (Fin 2), X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = Finset.univ := by decide
    rcases cases4 A with rfl | rfl | rfl | rfl <;> rcases cases4 T with rfl | rfl | rfl | rfl <;>
      simp [localEntry, localIndex, hU]
  have h₁ := card_replaceSet c S T
  have h₂ := card_replaceSet c S (localSet c S)
  rw [replaceSet_localSet] at h₂
  omega

/-- At the empty set a map at a pair is multiplication by the first entry of its even matrix. -/
lemma map_empty (c : Fin N) (hU : U 0 0 1 = 0) (f : Finset (Fin (N * 2 + K)) → R) :
    map c U f ∅ = U 0 0 0 * f ∅ := by
  exact map_apply_of_localSet_eq_empty c hU f (by simp [localSet])

end PairMap

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n : ℕ)
  (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)

/-- `χ₀` and `χ₁` send no set of rows to a smaller one. -/
lemma exists_card_le_of_neighbourMap_ne_zero (f : Finset (Fin μ.numRows) → μ.Ring)
    {S : Finset (Fin μ.numRows)} (h : μ.neighbourMap n s c f S ≠ 0) :
    ∃ S', f S' ≠ 0 ∧ S'.card ≤ S.card := by
  refine PairMap.exists_card_le_of_map_ne_zero c ?_ f h
  split_ifs <;> simp [chiZero, chiOne]

/-- At the empty set `χ₀` is multiplication by `x₁ - x₃` and `χ₁` by `1`. -/
lemma neighbourMap_empty (f : Finset (Fin μ.numRows) → μ.Ring) :
    μ.neighbourMap n s c f ∅ =
      (if c ∈ s then μ.cornerVariable c 0 - μ.cornerVariable c 2 else 1) * f ∅ := by
  refine (PairMap.map_empty c ?_ f).trans ?_ <;> split_ifs <;> simp [chiZero, chiOne]

end Marking

end Canon.LinkHomology.KhovanovRozansky
