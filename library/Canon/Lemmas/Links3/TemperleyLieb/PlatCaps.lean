/-
The action on tensor powers of the caps and cups that close strands in pairs.
-/
import Canon.Lemmas.Links3.TemperleyLieb.TensorMatrix
import Canon.Published3.TemperleyLieb.PlatCaps

/-!
# Caps and cups of a plat closure on tensor powers

* `Published3.TemperleyLieb.tensorMatrix_platCaps`: `n` caps evaluate the form at every pair of
  neighbouring letters.
* `Published3.TemperleyLieb.tensorMatrix_flip_platCaps`: `n` cups have the entries of the inverse
  matrix as coefficients.
-/

namespace Published3.TemperleyLieb

open TemperleyLiebB Sum

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {E : GL ι R} {n : ℕ}

/-- A product over `2 * n` places, taken by pairs of neighbours. -/
theorem prod_pairs {M : Type*} [CommMonoid M] (F : Fin (2 * n) → M) :
    ∏ k, F k = ∏ i : Fin n, F ⟨2 * i, by omega⟩ * F ⟨2 * i + 1, by omega⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih fun k => F (Fin.castAdd 2 k)
    have e : ∏ k, F k = (∏ k : Fin (2 * n), F (Fin.castAdd 2 k)) * F ⟨2 * n, by omega⟩ *
        F ⟨2 * n + 1, by omega⟩ :=
      (Fin.prod_univ_castSucc (n := 2 * n + 1) F).trans (by rw [Fin.prod_univ_castSucc]; rfl)
    rw [e, h, Fin.prod_univ_castSucc, mul_assoc]
    rfl

/-- The value of `n` caps: the product of the values of the form at the pairs of neighbours. -/
theorem tensorMatrix_platCaps (t : Fin 0 → ι) (s : Fin (2 * n) → ι) :
    tensorMatrix E (platCaps n) t s =
      ∏ i : Fin n, E (s ⟨2 * i, by omega⟩) (s ⟨2 * i + 1, by omega⟩) := by
  have h1 : ∀ i : Fin n, (platCaps n).1 (inl ⟨2 * i, by omega⟩) = inl ⟨2 * i + 1, by omega⟩ :=
    fun i => congrArg inl (Fin.ext (by simp))
  have h2 : ∀ i : Fin n, (platCaps n).1 (inl ⟨2 * i + 1, by omega⟩) = inl ⟨2 * i, by omega⟩ :=
    fun i => congrArg inl (Fin.ext (by simp [Nat.add_mod]))
  have h3 : ∏ k : Fin 0, arcFactor E s t (inr k) ((platCaps n).1 (inr k)) = 1 := rfl
  rw [tensorMatrix, Fintype.prod_sum_type, h3, mul_one, prod_pairs]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h1, h2]
  simp [arcFactor, Fin.lt_def]

/-- The coefficients of `n` cups: the product of the entries of the inverse matrix at the pairs of
neighbours. -/
theorem tensorMatrix_flip_platCaps (t : Fin (2 * n) → ι) (s : Fin 0 → ι) :
    tensorMatrix E (platCaps n).flip t s =
      ∏ i : Fin n, E⁻¹ (t ⟨2 * i, by omega⟩) (t ⟨2 * i + 1, by omega⟩) := by
  rw [tensorMatrix_flip, Matrix.transpose_apply, tensorMatrix_platCaps]

end Published3.TemperleyLieb
