/-
The matrices of the braid representation of an enhanced Yang–Baxter operator.
-/
import Canon.Lemmas.QuantumInvariant.EnhancedOperator
import Canon.Lemmas.YangBaxter.MatrixOperator

/-!
# The braid representation of an enhanced Yang–Baxter operator in a basis

An enhanced Yang–Baxter operator on `V` gives a representation of every braid group on a tensor
power of `V`, and an invertible solution `c` of the braid relation in matrices gives one by
matrices, in which a generator acts by `c⁻¹`. In the basis of pure tensors of basis vectors the
first is the second, for the inverse `c` of the matrix of `R`.

* `SharedLemmasB.toMatrix_braidRep`: the representations agree.
* `SharedLemmasB.exists_toMatrix_braidRep`: the inverse of the matrix of `R` is such a solution.
-/

open TensorProduct YangBaxter QuantumInvariant QuantumInvariant.IsLinkValue

noncomputable section

namespace SharedLemmasB

variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (E : EnhancedYangBaxterOperator V) (b : Module.Basis (Fin N) ℂ V)

/-- When `R` has the matrix `c⁻¹`, the matrix of every braid in the representation of the enhanced
Yang–Baxter operator is its matrix in the representation of `c`. -/
theorem toMatrix_braidRep {c : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ} (hc : IsUnit c.det)
    (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
      siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)
    (hR : LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) E.R.toLinearMap = c⁻¹)
    (n : ℕ) (γ : Braid.BraidGroup n) :
    LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n => b) (E.braidRep n γ).val =
      (braidUnit c hc hybe n γ).val := by
  have h : (Units.map (LinearMap.toMatrixAlgEquiv
      (Basis.piTensorProduct fun _ : Fin n => b)).toRingEquiv.toMonoidHom).comp (E.braidRep n) =
      braidUnit c hc hybe n := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    rw [braidUnit, Braid.BraidGroup.lift_σ, MonoidHom.comp_apply,
      EnhancedYangBaxterOperator.braidRep, Braid.BraidGroup.lift_σ]
    change LinearMap.toMatrix _ _ (adjacentSite ℂ V n i E.R.toLinearMap) = siteOp i c⁻¹
    rw [← op₂_toMatrix b E.R.toLinearMap, hR, toMatrix_adjacentSite b n i c⁻¹ c⁻¹,
      letterMatrix_eq_siteOp]
    rfl
  exact congrArg Units.val (DFunLike.congr_fun h γ)

/-- The inverse of the matrix of `R` satisfies the braid relation, so the matrices of the braids in
the representation of an enhanced Yang–Baxter operator are those of a solution of that relation. -/
theorem exists_toMatrix_braidRep :
    ∃ (c : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (hc : IsUnit c.det)
      (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
        siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c),
      LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) E.R.toLinearMap = c⁻¹ ∧
        ∀ (n : ℕ) (γ : Braid.BraidGroup n),
          LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n => b)
            (E.braidRep n γ).val = (braidUnit c hc hybe n γ).val := by
  set M := LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) E.R.toLinearMap with hM
  have hM' : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).1 (IsUnit.of_mul_eq_one _ (E.toMatrix_R_mul_toMatrix_R_symm b))
  have hc : IsUnit M⁻¹.det := by rwa [Matrix.isUnit_nonsing_inv_det_iff]
  have hw : Braid.BraidGroup.mk 3 (FreeGroup.mk [(0, false), (1, false), (0, false)]) =
      Braid.BraidGroup.mk 3 (FreeGroup.mk [(1, false), (0, false), (1, false)]) := by
    have h := congrArg Inv.inv (Braid.BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl)
    simpa [Braid.BraidGroup.mk_eq_lift, mul_assoc] using h
  have hybe := E.wordMatrix_toMatrix_R_congr b hw
  simp only [wordMatrix_cons, wordMatrix_nil, mul_one, letterMatrix_eq_siteOp, ← mul_assoc] at hybe
  exact ⟨M⁻¹, hc, hybe, (Matrix.nonsing_inv_nonsing_inv M hM').symm,
    toMatrix_braidRep E b hc hybe (Matrix.nonsing_inv_nonsing_inv M hM').symm⟩

end SharedLemmasB

end
