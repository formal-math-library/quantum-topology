import Canon.Lemmas.Links3.TemperleyLieb.BracketRepresentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Strands

/-!
# The operator of a crossing

The proofs resolve a crossing of neighbouring strands as in the Kauffman bracket and write its
operator as a matrix on words in the letters `true` and `false`. With the letters read as `0` and
`1` this is the matrix of a generator of the braid group, or of its inverse, in the official bracket
representation.

* `Published3.Links.CrossingOperator.toLin'_crossingAt`: a crossing of `n` strands.
* `Published3.Links.CrossingOperator.toLin'_crossingLetters`: the crossing of two strands.
-/

namespace Published3.Links.CrossingOperator

open Canon.LoopOperator Published3.TemperleyLieb

/-- The letters `true` and `false` are the letters `0` and `1`. -/
def letter : Bool ≃ Fin 2 :=
  ⟨fun a => if a then 0 else 1, ![true, false], by decide, by decide⟩

/-- Words in the letters `true` and `false` are words in the letters `0` and `1`. -/
def word (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Fin 2) :=
  Equiv.piCongrRight fun _ => letter

variable {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ}

/-- When a word with two letters replaced is a given word. -/
theorem setLetters_eq_iff {a b : Fin n} (hab : a ≠ b) (s t : Fin n → Bool) (x y : Bool) :
    Export.setLetters (word n s) a b (letter x) (letter y) = word n t ↔
      (∀ r, r ≠ a → r ≠ b → s r = t r) ∧ x = t a ∧ y = t b := by
  constructor
  · intro h
    refine ⟨fun r ha hb => letter.injective ?_, letter.injective ?_, letter.injective ?_⟩
    · exact (Export.setLetters_of_ne ha hb _ _ _).symm.trans (congrFun h r)
    · exact (Export.setLetters_left hab _ _ _).symm.trans (congrFun h a)
    · exact (Export.setLetters_right _ _ _ _ _).symm.trans (congrFun h b)
  · rintro ⟨h, rfl, rfl⟩
    funext r
    by_cases ha : r = a
    · rw [ha]
      exact Export.setLetters_left hab _ _ _
    by_cases hb : r = b
    · rw [hb]
      exact Export.setLetters_right _ _ _ _ _
    · exact (Export.setLetters_of_ne ha hb _ _ _).trans (congrArg letter (h r ha hb))

/-- The entries of the cup after the cap. -/
theorem cupCapOp_single {a b : Fin n} (hab : a ≠ b) (s t : Fin n → Bool) :
    Export.cupCapOp (A ^ 2) a b (Pi.single (word n t) 1) (word n s) =
      if ∀ r, r ≠ a → r ≠ b → s r = t r then
        -(cupVector A (s a) (s b) * cupVector A (t a) (t b)) else 0 := by
  have h0 := setLetters_eq_iff hab s t true false
  have h1 := setLetters_eq_iff hab s t false true
  have hw (r : Fin n) : word n s r = letter (s r) := rfl
  rw [Export.cupCapOp_apply, Pi.single_apply, Pi.single_apply]
  change _ * ((if Export.setLetters (word n s) a b (letter true) (letter false) = word n t
    then _ else _) - _ * (if Export.setLetters (word n s) a b (letter false) (letter true) =
    word n t then _ else _)) = _
  rw [hw, hw]
  simp only [h0, h1]
  by_cases h : ∀ r, r ≠ a → r ≠ b → s r = t r
  · simp only [eq_true h, true_and, if_true]
    cases s a <;> cases s b <;> cases t a <;> cases t b <;>
      simp [letter, Export.cupWeight, cupVector, sq, mul_assoc]
  · simp [h]

/-- The entries of the operator of a crossing. -/
theorem twoSlot_crossingLetters {a b : Fin n} (hab : a ≠ b) (o : Bool) (s t : Fin n → Bool) :
    twoSlot R a b (crossingLetters A o) s t =
      ((if o then A else A⁻¹ : Rˣ) : R) * Pi.single (M := fun _ => R) (word n t) 1 (word n s) +
        ((if o then A⁻¹ else A : Rˣ) : R) *
          Export.cupCapOp (A ^ 2) a b (Pi.single (word n t) 1) (word n s) := by
  have hst : word n s = word n t ↔
      (∀ r, r ≠ a → r ≠ b → s r = t r) ∧ s a = t a ∧ s b = t b := by
    refine (word n).injective.eq_iff.trans
      ⟨by rintro rfl; simp, fun ⟨h, ha, hb⟩ => funext fun r => ?_⟩
    by_cases hra : r = a
    · rw [hra, ha]
    by_cases hrb : r = b
    · rw [hrb, hb]
    · exact h r hra hrb
  rw [twoSlot_apply hab, cupCapOp_single A hab, Pi.single_apply]
  by_cases h : ∀ r, r ≠ a → r ≠ b → s r = t r
  · rw [if_pos h, if_pos h]
    simp [hst, eq_true h, crossingLetters, Matrix.one_apply, sub_eq_add_neg]
  · rw [if_neg h, if_neg h, if_neg fun h' => h (hst.1 h').1, mul_zero, mul_zero, add_zero]

/-- **The operator of a crossing.**  The crossing of the positions `i` and `i + 1` is the generator
`σ_i` of the braid group in the bracket representation, or its inverse. -/
theorem toLin'_crossingAt (i : Fin (n - 1)) (o : Bool) :
    Matrix.toLin' (Matrix.reindex (word n) (word n) (crossingAt A n i o)) =
      bracketRep A n (if o then BraidGroup.sigma i else (BraidGroup.sigma i)⁻¹) := by
  have hab : Export.leftPos i ≠ Export.rightPos i := by simp [Export.leftPos, Export.rightPos]
  refine (Pi.basisFun R (Fin n → Fin 2)).ext fun t => funext fun s => ?_
  obtain ⟨t, rfl⟩ := (word n).surjective t
  obtain ⟨s, rfl⟩ := (word n).surjective s
  rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h : crossingAt A n i o =
      twoSlot R (Export.leftPos i) (Export.rightPos i) (crossingLetters A o) :=
    dif_pos (by omega)
  rw [h, twoSlot_crossingLetters A hab]
  cases o
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
      bracketRep_sigma_inv]
    rfl
  · rw [if_pos rfl, if_pos rfl, if_pos rfl, bracketRep_sigma]
    rfl

/-- **The crossing of two letters** is the generator of the braid group on two strands in the
bracket representation, or its inverse. -/
theorem toLin'_crossingLetters (o : Bool) :
    Matrix.toLin' (Matrix.reindex ((finTwoArrowEquiv Bool).symm.trans (word 2))
        ((finTwoArrowEquiv Bool).symm.trans (word 2)) (crossingLetters A o)) =
      bracketRep A 2 (if o then BraidGroup.sigma 0 else (BraidGroup.sigma 0)⁻¹) := by
  have h : crossingAt A 2 0 o = Matrix.reindex (finTwoArrowEquiv Bool).symm
      (finTwoArrowEquiv Bool).symm (crossingLetters A o) := by
    ext s t
    refine (twoSlot_apply (x := (0 : Fin 2)) (y := 1) (by decide) _ s t).trans (if_pos ?_)
    intro r h0 h1
    omega
  exact (congrArg (fun M => Matrix.toLin' (Matrix.reindex (word 2) (word 2) M)) h.symm).trans
    (toLin'_crossingAt A 0 o)

end Published3.Links.CrossingOperator
