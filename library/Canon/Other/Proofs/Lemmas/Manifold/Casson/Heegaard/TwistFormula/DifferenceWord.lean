import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change.WordAutomorphism
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.FrameChange
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.MeetingSystem

/-!
# The exponent sums of the difference of two families of words

The matrix of exponent sums of the words of the difference is, up to the signs of the columns of
the second handlebody, the transpose of the homology matrix with the second handlebody blind to
the first handle.

## Main results

* `Canon.CassonHeegaard.det_exponentMatrix_differenceWord`
-/

noncomputable section

open Matrix

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- The exponent sums of words in renamed generators, at a renamed generator. -/
theorem exponentMatrix_map_apply {ι κ : Type*} [DecidableEq κ] {e : Fin g → κ}
    (he : Function.Injective e) (w : ι → FreeGroup (Fin g)) (i : ι) (k : Fin g) :
    exponentMatrix (fun i => FreeGroup.map e (w i)) i (e k) = exponentSum k (w i) := by
  simp only [exponentMatrix, Matrix.of_apply]
  induction w i using FreeGroup.induction_on with
  | C1 => simp [exponentSum]
  | of j => simp [exponentSum, he.eq_iff]
  | inv_of j h => simpa [exponentSum] using h
  | mul a b ha hb => simp_all [exponentSum]

/-- The exponent sums of words in renamed generators, at another generator. -/
theorem exponentMatrix_map_of_notMem {ι κ : Type*} [DecidableEq κ] {e : Fin g → κ} {c : κ}
    (hc : ∀ j, e j ≠ c) (w : ι → FreeGroup (Fin g)) (i : ι) :
    exponentMatrix (fun i => FreeGroup.map e (w i)) i c = 0 := by
  simp only [exponentMatrix, Matrix.of_apply]
  induction w i using FreeGroup.induction_on with
  | C1 => simp
  | of j => simp [hc]
  | inv_of j h => simp [hc]
  | mul a b ha hb => simp [ha, hb]

/-- The exponent sums of the words of the difference have the homology determinant with the second
handlebody blind to the first handle, up to the sign `(-1) ^ g`. -/
theorem det_exponentMatrix_differenceWord (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) :
    (exponentMatrix (differenceWord wU wV)).det =
      (-1) ^ g * (homologyMatrix wU fun j => if (j.1 : ℕ) = 0 then 1 else wV j).det := by
  set H := homologyMatrix wU fun j => if (j.1 : ℕ) = 0 then 1 else wV j with hH
  let d : Fin g × Fin 2 → ℤ := fun c => if 2 * (c.1 : ℕ) + c.2 < g then 1 else -1
  let eU : Fin g → Fin g × Fin 2 := fun i => slot (i : ℕ) (by omega)
  let eV : Fin g → Fin g × Fin 2 := fun i => slot (g + (i : ℕ)) (by omega)
  have hpos : ∀ (m : ℕ) (h : m < 2 * g),
      2 * ((slot (g := g) m h).1 : ℕ) + (slot (g := g) m h).2 = m := fun m h => by
    simpa [position] using position_slot m h 0
  have hU : Function.Injective eU := fun a b h => Fin.ext <| by
    rw [← hpos a (by omega), ← hpos b (by omega)]
    exact congrArg (fun c : Fin g × Fin 2 => 2 * (c.1 : ℕ) + c.2) h
  have hV : Function.Injective eV := fun a b h => Fin.ext <| by
    have := hpos (g + a) (by omega)
    have := hpos (g + b) (by omega)
    have := congrArg (fun c : Fin g × Fin 2 => 2 * (c.1 : ℕ) + c.2) h
    simp only [eV] at this
    omega
  have hUV : ∀ a b, eU a ≠ eV b := fun a b h => by
    have := hpos a (by omega)
    have := hpos (g + b) (by omega)
    have := congrArg (fun c : Fin g × Fin 2 => 2 * (c.1 : ℕ) + c.2) h
    simp only [eU, eV] at this
    omega
  have key : exponentMatrix (differenceWord wU wV) = Hᵀ * Matrix.diagonal d := by
    ext j c
    obtain ⟨x, rfl⟩ := (sumSlot (g := g)).surjective c
    rw [Matrix.mul_diagonal, transpose_apply]
    have hsplit : exponentMatrix (differenceWord wU wV) j (sumSlot x) =
        exponentMatrix (fun j => FreeGroup.map eU (wU j)) j (sumSlot x) -
          if (j.1 : ℕ) = 0 then 0
          else exponentMatrix (fun j => FreeGroup.map eV (wV j)) j (sumSlot x) := by
      simp only [exponentMatrix, Matrix.of_apply, differenceWord]
      split_ifs <;> simp [eU, eV, neg_add_eq_sub]
    rw [hsplit]
    rcases x with k | k
    · have h := hpos k (by omega)
      simp only [sumSlot_inl, hH, homologyMatrix, Matrix.of_apply, d, h]
      rw [if_pos k.isLt, dif_pos k.isLt, exponentMatrix_map_apply hU,
        exponentMatrix_map_of_notMem fun i => (hUV k i).symm]
      simp
    · have h := hpos (g + k) (by omega)
      simp only [sumSlot_inr, hH, homologyMatrix, Matrix.of_apply, d, h]
      have hk : ¬g + (k : ℕ) < g := by omega
      have hk' : (⟨g + (k : ℕ) - g, by omega⟩ : Fin g) = k := Fin.ext (by simp)
      rw [if_neg hk, dif_neg hk, hk', exponentMatrix_map_apply hV,
        exponentMatrix_map_of_notMem fun i => hUV i k]
      split_ifs <;> simp [exponentSum]
  rw [key, det_mul, det_transpose, det_diagonal, mul_comm]
  congr 1
  rw [← (sumSlot (g := g)).prod_comp, Fintype.prod_sum_type]
  simp [d, sumSlot_inl, sumSlot_inr, hpos]

end Canon.CassonHeegaard

end
