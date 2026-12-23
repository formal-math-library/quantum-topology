import Canon.Lemmas.Links3.Proofs.QuantumInvariant.ADOMatrix
import Canon.Lemmas.Links3.QuantumInvariant.ADO
import Canon.Lemmas.LinkPoly.MortonCromwell.Contraction

/-!
# The action of coloured braids

The proofs about the invariants of Akutsu, Deguchi and Ohtsuki let a braid word act on coloured
strands with its first letter lowest, the official action has the last letter lowest.  So the matrix
of a word in the proofs is the official matrix of the reversed word, and the same holds for the
endomorphism that is left when all strands but the first are closed.

## Main results

* `Published3.Links.ADOBraid.crossingMatrix_eq`, `letterMatrix_eq`: the letters.
* `Published3.Links.ADOBraid.braidMatrix_eq`: the braid words.
* `Published3.Links.ADOBraid.openTrace_eq`: the endomorphism of the open strand.
-/

open Canon.BraidWord (coloursAbove)

namespace Published3.Links.ADOBraid

variable (r : ℕ) {n : ℕ} (c : Fin (n + 1) → ℂ)

/-- **A positive crossing**, for all colours of the strands below it. -/
theorem crossingMatrix_eq (p : Fin n) :
    Canon.ADO.crossingMatrix r c p = Published3.ADO.letterMatrix r c (p, true) := by
  ext g f
  rw [Canon.ADO.crossingMatrix_apply]
  refine if_congr (forall_congr' fun s => ?_)
    (ADO.rMatrix_apply_eq_pairEntry r _ _ _ _ _ _).symm rfl
  simp [Fin.ext_iff]

/-- The R-matrix is invertible. -/
theorem isUnit_rMatrix [NeZero r] (α β : ℂ) : IsUnit (Published3.ADO.rMatrix r α β) :=
  (LinearMap.isUnit_toMatrix_iff _).2 (((Module.End.isUnit_iff _).2
    (TensorProduct.comm ℂ (Fin r → ℂ) (Fin r → ℂ)).bijective).mul
      (QuantumGroup.UnrolledSl2.WeightModuleB.isUnit_rMatrix _ _))

/-- A letter that acts by the identity. -/
theorem letterMatrix_one {K : Type*} [Semiring K] {N m : ℕ} (x : Fin (m - 1) × Bool) :
    _root_.YangBaxter.letterMatrix (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) 1 m x = 1 := by
  ext b a
  rw [_root_.YangBaxter.letterMatrix, Bool.cond_self, Matrix.one_apply, Matrix.one_apply, ← ite_and]
  refine if_congr ⟨fun ⟨h, h'⟩ => funext fun j => ?_, fun h => h ▸ ⟨fun _ _ _ => rfl, rfl⟩⟩ rfl rfl
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  by_cases hj : (j : ℕ) = x.1
  · rwa [show j = ⟨x.1, by omega⟩ from Fin.ext hj]
  · by_cases hj' : (j : ℕ) = x.1 + 1
    · rwa [show j = ⟨x.1 + 1, by omega⟩ from Fin.ext hj']
    · exact h j hj hj'

/-- **The letters**, for all colours of the strands below them. -/
theorem letterMatrix_eq (x : Fin n × Bool) :
    Canon.ADO.letterMatrix r c x = Published3.ADO.letterMatrix r c x := by
  obtain ⟨p, _ | _⟩ := x
  · rcases r.eq_zero_or_pos with rfl | hr
    · exact Matrix.ext fun g _ => (g 0).elim0
    have : NeZero r := ⟨hr.ne'⟩
    refine Matrix.inv_eq_left_inv ?_
    rw [crossingMatrix_eq]
    refine (LinkPoly.MortonCromwell.letterMatrix_mul_letterMatrix (m := n + 1) _ _ _ _ 1 1 p false
      true true ?_).trans (letterMatrix_one _)
    have h1 : coloursAbove c p p.castSucc = c p.succ := by simp [coloursAbove]
    have h2 : coloursAbove c p p.succ = c p.castSucc := by simp [coloursAbove]
    simp only [cond_false, cond_true, h1, h2]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_rMatrix r _ _))
  · exact crossingMatrix_eq r c p

/-- The colours above a word whose last letter is `x`. -/
theorem topColours_append (x : Fin n × Bool) (w : List (Fin n × Bool)) :
    Published3.ADO.topColours c (w ++ [x]) = Published3.ADO.topColours (coloursAbove c x.1) w := by
  induction w with
  | nil => rfl
  | cons y w ih => exact congrArg (· ∘ Equiv.swap y.1.castSucc y.1.succ) ih

/-- The letter that acts first is the right factor. -/
theorem braidMatrix_append (x : Fin n × Bool) (w : List (Fin n × Bool)) :
    Published3.ADO.braidMatrix r c (w ++ [x]) =
      Published3.ADO.braidMatrix r (coloursAbove c x.1) w * Published3.ADO.letterMatrix r c x := by
  induction w with
  | nil => exact (mul_one _).trans (one_mul _).symm
  | cons y w ih =>
    rw [List.cons_append, Published3.ADO.braidMatrix, ih, topColours_append, ← mul_assoc]
    rfl

/-- **Braid words**: the matrix of a word is the official matrix of the reversed word, for all
colours of its lower ends. -/
theorem braidMatrix_eq (w : List (Fin n × Bool)) :
    Canon.ADO.braidMatrix r c w = Published3.ADO.braidMatrix r c w.reverse := by
  induction w generalizing c with
  | nil => rfl
  | cons x w ih =>
    rw [List.reverse_cons, braidMatrix_append, ← ih, ← letterMatrix_eq]
    rfl

/-- **The open strand**: the endomorphism that is left of a braid word when all strands but the
first are closed. -/
theorem openTrace_eq (w : List (Fin n × Bool)) :
    Canon.ADO.openTrace r c w = Published3.ADO.openTrace r c w.reverse := by
  ext i j
  rw [Published3.ADO.openTrace_apply, ← braidMatrix_eq]
  refine Finset.sum_congr rfl fun s _ => congrArg _ (Finset.prod_congr rfl fun t _ => ?_)
  refine congrArg (CGP.qPow r) ?_
  rw [Canon.UnrolledQuantumGroup.hwWeight, Nat.cast_pred (s t).pos]
  ring

end Published3.Links.ADOBraid
