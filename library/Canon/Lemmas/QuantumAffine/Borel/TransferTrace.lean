/-
Transfer matrices are partial traces of the universal R-matrix.
-/
import Canon.Lemmas.QuantumAffine.Borel.RMatrixFamily

/-!
# Transfer matrices as partial traces

The coefficient of `z^m u^λ` of a transfer matrix of a module `V` over the Borel algebra is the
trace of the universal R-matrix over the weight space `V_λ`, in the degree `m δ`.

## Main statements

* `QuantumGroup.QuantumAffine.transferCoefficient_eq_sum` and
  `QuantumGroup.QuantumAffine.transferMatrix_eq_sum`.
-/

open TensorProduct
open scoped ModuleCat

namespace QuantumGroup.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **The coefficients of a transfer matrix are partial traces of the universal R-matrix.**  Let `R`
be the universal R-matrix at `q = exp h` and let `b` be a basis of the weight space `V_λ`.  The
coefficient of `z^m u^λ` takes `w` to the sum over `b` of the components at `b_i` of `R (b_i ⊗ w)` in
the degree `m δ`. -/
theorem transferCoefficient_eq_sum (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
    {R : ∀ V : ModuleCat.{0} (borel C q),
      (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤ →
        ∀ W : TypeOneModule C q, (Option I → ℕ) → Module.End ℂ (V ⊗[ℂ] W)}
    (hR : IsRMatrixFamily C q h R) (V : ModuleCat.{0} (borel C q))
    (hV : (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤)
    (W : TypeOneModule C q) (m : ℕ) (y : I → ℤ) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ (Borel.weightSpace C q V (Borel.weightCharacter C q y))) (w : W) :
    transferCoefficient C q hh V W m y w =
      ∑ i, TensorProduct.lid ℂ W
        ((b.coord i ∘ₗ componentProjection (Borel.weightSpace C q V)
          (Borel.weightCharacter C q y)).rTensor W
            (R V hV W (imaginaryDegree C m) ((b i : V) ⊗ₜ w))) := by
  classical
  obtain ⟨-, Θ, hΘ, hR⟩ := hR
  have hex := existsUnique_quasiRMatrix hC hind hq
  have hQ : quasiRMatrix C q = Θ := by
    refine hex.unique ?_ hΘ
    rw [quasiRMatrix, dif_pos hex.exists]
    exact hex.exists.choose_spec
  have key (t : borel C q ⊗[ℂ] QuantumLoop C q) (u : W) :
      TensorProduct.lift ((LinearMap.lsmul ℂ (Module.End ℂ W)).compl₁₂ (weightTrace C q V y)
        W.loopEnd.toLinearMap) t u = ∑ i, TensorProduct.lid ℂ W
          ((b.coord i ∘ₗ componentProjection (Borel.weightSpace C q V)
            (Borel.weightCharacter C q y)).rTensor W
              (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := V) (N := W)
                (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ V) W.loopEnd t)
                  ((b i : V) ⊗ₜ u))) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, Finset.sum_add_distrib]
    | tmul a x =>
      have htr : weightTrace C q V y a = ∑ i, b.coord i (componentProjection
          (Borel.weightSpace C q V) (Borel.weightCharacter C q y) (a • (b i : V))) := by
        refine (LinearMap.trace_eq_matrix_trace ℂ b _).trans ?_
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
        rfl
      have h1 (i) : Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := V) (N := W)
          (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ V) W.loopEnd (a ⊗ₜ x)) ((b i : V) ⊗ₜ u) =
            (a • (b i : V)) ⊗ₜ W.loopEnd x u := rfl
      simp only [h1, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← Finset.sum_smul]
      show weightTrace C q V y a • W.loopEnd x u = _
      rw [htr]
      rfl
  show twistedTrace C q (quasiRMatrix C q) h V W m y w = _
  rw [hQ]
  refine (key _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [hR V hV W _ y (b i) (b i).2 w]

/-- **A transfer matrix is a partial trace of the universal R-matrix.**  Let `R` be the universal
R-matrix at `q = exp h` and let `b` be a basis of the weight space `V_λ`.  The coefficient of
`z^m u^λ` of the transfer matrix of `V` takes `w` to the sum over `b` of the components at `b_i` of
`R (b_i ⊗ w)` in the degree `m δ`. -/
theorem transferMatrix_eq_sum (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
    {R : ∀ V : ModuleCat.{0} (borel C q),
      (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤ →
        ∀ W : TypeOneModule C q, (Option I → ℕ) → Module.End ℂ (V ⊗[ℂ] W)}
    (hR : IsRMatrixFamily C q h R) (V : ModuleCat.{0} (borel C q))
    (hV : (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤)
    (W : TypeOneModule C q) (m : ℕ) (y : I → ℤ) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ (Borel.weightSpace C q V (Borel.weightCharacter C q y))) (w : W) :
    ((transferMatrix C q hh V).coeff m y).1 W w =
      ∑ i, TensorProduct.lid ℂ W
        ((b.coord i ∘ₗ componentProjection (Borel.weightSpace C q V)
          (Borel.weightCharacter C q y)).rTensor W
            (R V hV W (imaginaryDegree C m) ((b i : V) ⊗ₜ w))) :=
  transferCoefficient_eq_sum hC hind hq hh hR V hV W m y b w

end QuantumGroup.QuantumAffine
