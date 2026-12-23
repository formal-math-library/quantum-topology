/-
Twisting characters of admissible pairs.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.LongestWord

/-!
# Twisting characters

Every admissible pair has a twisting character with values `±1` in any field, and the subalgebra
`B_{c,s}` depends on the character and on `c` only through the products `-σ (τ i) c_i`.

## Main results

* `QuantumGroup.CartanDatum.exists_isWordTwistingCharacter`,
  `QuantumGroup.CartanDatum.IsAdmissiblePair.exists_isTwistingCharacter`.
* `QuantumGroup.CartanDatum.IsTwistingCharacter.map`: twisting characters are carried by
  homomorphisms of fields.
* `QuantumGroup.Uq.symmetricPairSubalgebra_neg_inv_mul`: the subalgebra with the generators
  `F_i + c_i T_(w_X) (E_(τ i)) K_i⁻¹ + s_i K_i⁻¹`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I} {X : Set I} {τ : Equiv.Perm I} {w : List I}
  {k : Type*} [Field k]

/-- The relations of a twisting character have a solution with values `±1`, for every longest word
of an admissible pair. -/
theorem exists_isWordTwistingCharacter_sign (hadm : C.IsAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) :
    ∃ σ : I → k, C.IsWordTwistingCharacter X τ w σ ∧ ∀ i, σ i = 1 ∨ σ i = -1 := by
  classical
  refine ⟨fun i => if i ∈ X ∨ τ i = i ∨ Fintype.equivFin I i < Fintype.equivFin I (τ i) then 1
    else (-1) ^ C.corootSum w i, ⟨fun i => ?_, fun i hi => ?_, fun i hiX hiτ => ?_⟩, fun i => ?_⟩
  · dsimp only
    split_ifs
    · exact one_ne_zero
    · exact zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  · rcases hi with hi | hi
    · exact if_pos (Or.inl hi)
    · exact if_pos (Or.inr (Or.inl hi))
  · have hτX : τ i ∉ X := fun h => hiX ((hadm.apply_mem_iff i).1 h)
    dsimp only
    rw [hadm.involutive i, hadm.corootSum_apply hw i]
    simp only [hiX, hiτ, hτX, Ne.symm hiτ, false_or]
    rcases lt_or_gt_of_ne ((Fintype.equivFin I).injective.ne (Ne.symm hiτ)) with h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), ← mul_zpow]
      simp
    · rw [if_neg (not_lt.2 h.le), if_pos h, mul_one]
  · dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact (Int.even_or_odd (C.corootSum w i)).imp Even.neg_one_zpow Odd.neg_one_zpow

/-- The relations of a twisting character have a solution, for every longest word of an
admissible pair. -/
theorem exists_isWordTwistingCharacter (hadm : C.IsAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) : ∃ σ : I → k, C.IsWordTwistingCharacter X τ w σ :=
  (exists_isWordTwistingCharacter_sign hadm hw).imp fun _ h => h.1

/-- **Every admissible pair has a twisting character**, over every field. -/
theorem IsAdmissiblePair.exists_isTwistingCharacter (hadm : C.IsAdmissiblePair X τ) :
    ∃ σ : I → k, C.IsTwistingCharacter X τ σ :=
  (exists_isWordTwistingCharacter hadm
    (C.isLongestWordIn_longestWordOf hadm.exists_isLongestWordIn)).imp fun _ h => ⟨hadm, h⟩

/-- A homomorphism of fields carries twisting characters to twisting characters. -/
theorem IsTwistingCharacter.map {L : Type*} [Field L] (f : k →+* L) {σ : I → k}
    (hσ : C.IsTwistingCharacter X τ σ) : C.IsTwistingCharacter X τ (f ∘ σ) :=
  ⟨hσ.1, fun i => by simpa using hσ.2.1 i, fun i hi => by simp [hσ.2.2.1 i hi],
    fun i hiX hiτ => by simp [hσ.2.2.2 i hiX hiτ]⟩

end CartanDatum

namespace Uq

variable {I : Type*} [DecidableEq I] [Fintype I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {X : Set I} {τ : Equiv.Perm I}

/-- `B_{c,s}` is the subalgebra of the word used for `w_X`. -/
theorem symmetricPairSubalgebra_eq (σ : {σ : I → k // C.IsTwistingCharacter X τ σ})
    (c s : {i // i ∉ X} → k) :
    symmetricPairSubalgebra k q C X τ σ c s =
      wordSubalgebra k q C X τ (C.longestWordOf X) (fun i => -σ.1 (τ i) * c i) s :=
  rfl

/-- With the parameters `-σ (τ i)⁻¹ c_i` the generators are
`F_i + c_i T_(w_X) (E_(τ i)) K_i⁻¹ + s_i K_i⁻¹`. -/
theorem symmetricPairSubalgebra_neg_inv_mul (σ : {σ : I → k // C.IsTwistingCharacter X τ σ})
    (c s : {i // i ∉ X} → k) :
    symmetricPairSubalgebra k q C X τ σ (fun i => -(σ.1 (τ i))⁻¹ * c i) s =
      wordSubalgebra k q C X τ (C.longestWordOf X) c s := by
  simp [symmetricPairSubalgebra_eq, ← mul_assoc, σ.2.2.1]

/-- With the parameters `σ (τ i)⁻¹ c_i` the generators are
`F_i - c_i T_(w_X) (E_(τ i)) K_i⁻¹ + s_i K_i⁻¹`. -/
theorem symmetricPairSubalgebra_inv_mul (σ : {σ : I → k // C.IsTwistingCharacter X τ σ})
    (c s : {i // i ∉ X} → k) :
    symmetricPairSubalgebra k q C X τ σ (fun i => (σ.1 (τ i))⁻¹ * c i) s =
      wordSubalgebra k q C X τ (C.longestWordOf X) (fun i => -c i) s := by
  simp [symmetricPairSubalgebra_eq, ← mul_assoc, σ.2.2.1]

end Uq

end QuantumGroup
