import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxMoves
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.MatchingBracket

/-!
# Renumbering and flipping the vertices of a matching

Slots renumbered vertex by vertex and turned cyclically at each vertex keep the value of a slot
configuration, and exchanging two slots of one vertex changes its sign.

## Main results

* `Canon.BraidGroup.slotValue_submatrix_turn`
* `Canon.BraidGroup.slotValue_submatrix_swap`
* `Canon.BraidGroup.matchingBracket_relabel`, `Canon.BraidGroup.matchingBracket_flip`: the two
  relations for the configurations of matchings.
-/

noncomputable section

namespace Canon

namespace BraidGroup

open Matrix

variable {n : ℕ}

section Slot

variable {m : Type} [Fintype m] [DecidableEq m]
  {Λ : Matrix (m ⊕ (Fin n × Fin 3)) (m ⊕ (Fin n × Fin 3)) ℤ}

/-- A realisation read through a permutation of the slots realises the permuted matrix. -/
theorem slotValue_submatrix_eq (hF : RespectsWeight) (hΛ : Λ.IsSymm)
    (φ : Equiv.Perm (Fin n × Fin 3)) :
    slotValue (Λ.submatrix (Sum.map id φ) (Sum.map id φ)) =
      boxValue (fun p => slotExtension Λ ((Fintype.equivFin _).symm p)
        ((Fintype.equivFin _).symm p)) (slotBraid Λ : BraidGroup _)
        (fun i k => Fintype.equivFin (SlotLabel n m) (Sum.inr (φ (i, k)))) := by
  let E : SlotLabel n m ≃ SlotLabel n m :=
    ((Equiv.refl m).sumCongr φ).sumCongr φ
  set Λ' := Λ.submatrix (Sum.map id φ) (Sum.map id φ) with hΛ'
  have hext : ∀ j k, slotExtension Λ' j k = slotExtension Λ (E j) (E k) := by
    rintro ((j | j) | j) ((k | k) | k) <;>
      simp [hΛ', E, slotExtension, Matrix.one_apply]
  have h := isSlotRealisation_slotBraid hΛ
  have h' : IsSlotRealisation Λ' (slotBraid Λ : BraidGroup _)
      (E.symm ∘ (Fintype.equivFin _).symm)
      (fun s => Fintype.equivFin (SlotLabel n m) (Sum.inr (φ s))) := by
    refine ⟨isComponentLabelling_of_injective _ (E.symm.injective.comp (Equiv.injective _)),
      E.symm.surjective.comp (Equiv.surjective _), fun s => by simp [E],
      fun s a ha => h.eq_pos (φ s) a ?_, fun j k hjk => ?_⟩
    · simp only [Function.comp_apply, Equiv.symm_apply_eq] at ha
      rw [Equiv.symm_apply_eq]
      simpa [E] using ha
    obtain ⟨j, rfl⟩ := E.symm.surjective j
    obtain ⟨k, rfl⟩ := E.symm.surjective k
    rw [← Sym2.map_mk, crossingCount_comp _ _ E.symm.injective,
      h.count j k (by simpa using hjk), hext, E.apply_symm_apply, E.apply_symm_apply]
  rw [← h'.boxValue_eq hF (hΛ.submatrix _)]
  simp only [← hΛ', hext, Function.comp_apply, Equiv.apply_symm_apply]

/-- Renumbering the boxes and turning their slots keeps the value. -/
theorem slotValue_submatrix_turn (hF : RespectsWeight) (hΛ : Λ.IsSymm)
    (φ : Equiv.Perm (Fin n × Fin 3)) (σ : Equiv.Perm (Fin n)) (r : Fin n → Fin 3)
    (hφ : ∀ i k, φ (i, k) = (σ i, k + r i)) :
    slotValue (Λ.submatrix (Sum.map id φ) (Sum.map id φ)) = slotValue Λ := by
  rw [slotValue_submatrix_eq hF hΛ, ← (isSlotRealisation_slotBraid hΛ).boxValue_eq hF hΛ]
  simp only [hφ]
  exact boxValue_turn hF _ _ (fun i k => Fintype.equivFin (SlotLabel n m) (Sum.inr (i, k)))
    (fun i a b h => by simpa using h) σ r

/-- Exchanging two slots of one box changes the sign. -/
theorem slotValue_submatrix_swap (hF : RespectsWeight) (hΛ : Λ.IsSymm) (w : Fin n) :
    slotValue (Λ.submatrix (Sum.map id (Equiv.swap (w, (1 : Fin 3)) (w, 2)))
      (Sum.map id (Equiv.swap (w, (1 : Fin 3)) (w, 2)))) = -slotValue Λ := by
  rw [slotValue_submatrix_eq hF hΛ, ← (isSlotRealisation_slotBraid hΛ).boxValue_eq hF hΛ,
    ← boxValue_swap hF _ _ (fun i k => Fintype.equivFin (SlotLabel n m) (Sum.inr (i, k)))
      (fun i a b h => by simpa using h) w]
  congr 1
  funext i k
  rcases eq_or_ne i w with rfl | hi
  · rw [Function.update_self]
    fin_cases k <;> simp [Equiv.swap_apply_def]
  · simp [Equiv.swap_apply_def, hi]

end Slot

/-- Renamed matchings have renamed configurations. -/
theorem matchingValue_eq_submatrix {τ τ' φ : Equiv.Perm (Fin n × Fin 3)}
    (h : ∀ a, τ (φ a) = φ (τ' a)) :
    matchingValue τ' = slotValue
      ((Matrix.fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (matchingMatrix τ)).submatrix
        (Sum.map id φ) (Sum.map id φ)) := by
  rw [matchingValue_eq_slotValue]
  congr 1
  ext (a | a) (b | b) <;> simp [matchingMatrix, h]

/-- Renumbered vertices with turned slots keep the configuration of a matching modulo the next
step. -/
theorem matchingBracket_relabel (hF : RespectsWeight) {τ τ' : Equiv.Perm (Fin n × Fin 3)}
    (hτ : Function.Involutive τ) {σ : Equiv.Perm (Fin n)} {r : Fin n → Fin 3}
    (h : ∀ a, τ' (σ a.1, a.2 + r a.1) = (σ (τ a).1, (τ a).2 + r (τ a).1)) :
    matchingBracket τ' - matchingBracket τ ∈ yGraphFiltration ℚ (n + 1) := by
  let φ : Equiv.Perm (Fin n × Fin 3) :=
    (Equiv.prodShear (Equiv.refl (Fin n)) fun i => Equiv.addRight (r i)).trans
      (σ.prodCongr (Equiv.refl (Fin 3)))
  have hφ : ∀ i k, φ (i, k) = (σ i, k + r i) := fun i k => rfl
  have hsymm : (Matrix.fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0
      (matchingMatrix τ')).IsSymm := by
    refine Matrix.IsSymm.fromBlocks Matrix.isSymm_zero (by simp) (isSymm_matchingMatrix fun a => ?_)
    obtain ⟨⟨i, k⟩, rfl⟩ := φ.surjective a
    rw [hφ, h (i, k), h, hτ]
  rw [← Submodule.Quotient.eq]
  show matchingValue τ' = matchingValue τ
  rw [matchingValue_eq_submatrix (τ := τ') (φ := φ) (τ' := τ) fun a => h a,
    slotValue_submatrix_turn hF hsymm φ σ r hφ, matchingValue_eq_slotValue]

/-- A flipped vertex changes the sign of the configuration of a matching modulo the next step. -/
theorem matchingBracket_flip (hF : RespectsWeight) {τ : Equiv.Perm (Fin n × Fin 3)}
    (hτ : Function.Involutive τ) (w : Fin n) :
    matchingBracket τ + matchingBracket ((Equiv.swap (w, 1) (w, 2)).permCongr τ) ∈
      yGraphFiltration ℚ (n + 1) := by
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_add]
  show matchingValue τ + matchingValue _ = 0
  rw [matchingValue_eq_submatrix (τ := τ) (φ := Equiv.swap (w, 1) (w, 2))
      (τ' := (Equiv.swap (w, 1) (w, 2)).permCongr τ) fun a => by simp,
    slotValue_submatrix_swap hF
      (Matrix.IsSymm.fromBlocks Matrix.isSymm_zero (by simp) (isSymm_matchingMatrix hτ)) w,
    matchingValue_eq_slotValue, add_neg_cancel]

end BraidGroup

end Canon
