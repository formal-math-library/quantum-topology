import Canon.Lemmas.QuadraticForm.SignedCountDeterminant

/-!
# The form modulo `2` of a bordered integer matrix

A square integer matrix `S` is bordered by a column `u`, a row `v` and a corner entry `c`. This
file compares the signed counts of the forms modulo `2` of the bordered matrices with corner
entries `c` and `c + 1`:

* `signedCount_toQuadraticForm'_bordered_add`: the two signed counts add up to twice the signed
  count of the form of `S`;
* `signedCount_toQuadraticForm'_reindex_bordered_add`: the same for the matrices indexed by
  `Fin (r + 1)`, with `S` replaced by `Qᵀ S Q` inside the border, for `Q` with determinant `± 1`.

On the vectors whose last coordinate is `0` the two forms are the form of `S`, and on the vectors
whose last coordinate is `1` they differ by `1`.
-/

open Matrix

namespace QuadraticForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The form modulo `2` of the matrix `S` bordered by the column `u`, the row `v` and the corner
entry `c`, on the vector with first coordinates `x` and last coordinate `t`. -/
theorem toQuadraticForm'_bordered_apply (S : Matrix ι ι ℤ) (u v : ι → ℤ) (c : ℤ)
    (x : ι → ZMod 2) (t : ZMod 2) :
    Matrix.toQuadraticForm'
        ((Matrix.fromBlocks S (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => c)).map
            (Int.cast : ℤ → ZMod 2)) (Sum.elim x fun _ => t) =
      Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) x +
        t * ∑ i, ((u i : ZMod 2) + (v i : ZMod 2)) * x i + (c : ZMod 2) * (t * t) := by
  rw [toQuadraticForm'_map_intCast_apply, toQuadraticForm'_map_intCast_apply]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, Finset.sum_add_distrib,
    Finset.mul_sum]
  have h : ∀ i, t * (((u i : ZMod 2) + (v i : ZMod 2)) * x i) =
      x i * (u i : ZMod 2) * t + t * (v i : ZMod 2) * x i := fun i => by ring
  simp only [h, Finset.sum_add_distrib]
  ring

/-- The signed counts of the forms modulo `2` of the two matrices obtained by bordering `S` with
the column `u`, the row `v` and the corner entries `c` and `c + 1` add up to twice the signed
count of the form of `S`. -/
theorem signedCount_toQuadraticForm'_bordered_add (S : Matrix ι ι ℤ) (u v : ι → ℤ) (c : ℤ) :
    signedCount (Matrix.toQuadraticForm'
        ((Matrix.fromBlocks S (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => c)).map
            (Int.cast : ℤ → ZMod 2))) +
      signedCount (Matrix.toQuadraticForm'
        ((Matrix.fromBlocks S (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => c + 1)).map
            (Int.cast : ℤ → ZMod 2))) =
      2 * signedCount (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) := by
  let e : (ι → ZMod 2) × ZMod 2 ≃ (ι ⊕ Fin 1 → ZMod 2) :=
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (ZMod 2)).symm).trans
      (Equiv.sumArrowEquivProdArrow ι (Fin 1) (ZMod 2)).symm)
  have he : ∀ (x : ι → ZMod 2) (t : ZMod 2), e (x, t) = Sum.elim x fun _ => t :=
    fun x t => rfl
  have h2 : ∀ f : ZMod 2 → ℤ, ∑ t, f t = f 0 + f 1 := fun f => Fin.sum_univ_two f
  rw [signedCount, signedCount, signedCount, ← Finset.sum_add_distrib, ← e.sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h2, he, he, toQuadraticForm'_bordered_apply, toQuadraticForm'_bordered_apply,
    toQuadraticForm'_bordered_apply, toQuadraticForm'_bordered_apply]
  have hc : ((c + 1 : ℤ) : ZMod 2) = (c : ZMod 2) + 1 := by push_cast; rfl
  have h3 : ∀ a b : ZMod 2, zmodTwoSign (a + (b + 1)) = -zmodTwoSign (a + b) := fun a b => by
    rw [← add_assoc, zmodTwoSign_add _ 1, zmodTwoSign_one, mul_neg_one]
  rw [hc]
  simp only [zero_mul, mul_zero, add_zero, one_mul, mul_one]
  rw [h3]
  ring

/-- For integer matrices `S` and `Q` with `r` rows, `det Q = ± 1`, the signed counts of the forms
modulo `2` of the two matrices with `r + 1` rows obtained by bordering `Qᵀ S Q` with the column
`u`, the row `v` and the corner entries `c` and `c + 1` add up to twice the signed count of the
form of `S`. -/
theorem signedCount_toQuadraticForm'_reindex_bordered_add {r : ℕ}
    (S Q : Matrix (Fin r) (Fin r) ℤ) (hQ : IsUnit Q.det) (u v : Fin r → ℤ) (c : ℤ) :
    signedCount (Matrix.toQuadraticForm'
        ((Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (Qᵀ * S * Q) (Matrix.of fun i (_ : Fin 1) => u i)
            (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => c))).map
              (Int.cast : ℤ → ZMod 2))) +
      signedCount (Matrix.toQuadraticForm'
        ((Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (Qᵀ * S * Q) (Matrix.of fun i (_ : Fin 1) => u i)
            (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => c + 1))).map
              (Int.cast : ℤ → ZMod 2))) =
      2 * signedCount (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) := by
  have hodd : Odd Q.det := by
    rcases Int.isUnit_iff.1 hQ with h | h <;> rw [h] <;> decide
  rw [signedCount_toQuadraticForm'_reindex, signedCount_toQuadraticForm'_reindex,
    signedCount_toQuadraticForm'_bordered_add, signedCount_toQuadraticForm'_transpose_mul_mul S Q
      hodd]

end QuadraticForm
