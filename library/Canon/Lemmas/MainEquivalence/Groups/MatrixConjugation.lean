import Canon.Lemmas.MainEquivalence.Groups.SpecialLinearLie
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism
import Canon.Lemmas.StatementNotions.HopfHomomorphism

/-!
# Conjugation of tangent vectors of the special linear groups

Conjugation by a point of the special linear group is conjugation of matrices, for the group and for
its Lie algebra. It is compatible with homomorphisms to other groups.

## Main results

* `MainEquivalence.adjoint_lift`: conjugation by a matrix.
* `MainEquivalence.adjoint_comp_map`: conjugation by the image of a point.
-/

noncomputable section

open Coalgebra HopfAlgebra HopfAlgebra.SpecialLinearFunctions WithConv

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] {n : ℕ}

/-- The adjoint action of the image of a point. -/
theorem adjoint_comp_map {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
    [HopfAlgebra k H'] (π : H' →ₐc[k] H) (g : H →ₐ[k] k) (ξ : PointDerivation k H) :
    PointDerivation.adjoint (g.comp (π : H' →ₐ[k] H)) (PointDerivation.map π ξ) =
      PointDerivation.map π (PointDerivation.adjoint g ξ) :=
  PointDerivation.ext fun a ↦ by
    rw [PointDerivation.adjoint_apply, PointDerivation.toForm_map, PointDerivation.toForm_map,
      PointDerivation.adjoint_apply, StatementNotions.apply_pointConjugation]

/-- Products of matrices as points. -/
theorem lift_mul_lift {G G' G'' : Matrix (Fin n) (Fin n) k} (hG : G.det = 1) (hG' : G'.det = 1)
    (hG'' : G''.det = 1) (h : G * G' = G'') :
    toConv (lift (k := k) G hG) * toConv (lift (k := k) G' hG') =
      toConv (lift (k := k) G'' hG'') := by
  refine ofConv_injective (algHom_ext fun i j ↦ ?_)
  rw [AlgHom.convMul_apply, show comul (R := k) (entry k n i j) = _ from comulAlg_entry k n i j]
  simp [lift_entry, ← h, Matrix.mul_apply]

/-- The values of a product of forms at the entries. -/
theorem convMul_entry (φ ψ : WithConv (SpecialLinearFunctions k n →ₗ[k] k)) (i j : Fin n) :
    (φ * ψ).ofConv (entry k n i j) =
      ∑ l, φ.ofConv (entry k n i l) * ψ.ofConv (entry k n l j) := by
  rw [LinearMap.convMul_apply, show comul (R := k) (entry k n i j) = _ from comulAlg_entry k n i j]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- **Conjugation of tangent vectors by a matrix.** -/
theorem adjoint_lift {G : Matrix (Fin n) (Fin n) k} (hG : G.det = 1)
    {ξ η : PointDerivation k (SpecialLinearFunctions k n)}
    (h : G * tangentMatrix ξ = tangentMatrix η * G) :
    PointDerivation.adjoint (lift G hG) ξ = η := by
  have hconj : toConv (PointDerivation.toForm k _ (PointDerivation.adjoint (lift G hG) ξ)) *
      toConv (lift G hG).toLinearMap =
        toConv (lift G hG).toLinearMap * toConv (PointDerivation.toForm k _ ξ) := by
    rw [show toConv (PointDerivation.toForm k _ (PointDerivation.adjoint (lift G hG) ξ)) =
      toConv (lift G hG).toLinearMap * toConv (PointDerivation.toForm k _ ξ) *
        toConv (pointInv (lift G hG)).toLinearMap from ofConv_injective (LinearMap.ext fun f ↦
          apply_pointConjugation (lift G hG) (toConv (PointDerivation.toForm k _ ξ)) f),
      mul_assoc, toConv_pointInv_mul_toLinearMap, mul_one]
  have key : tangentMatrix (PointDerivation.adjoint (lift G hG) ξ) * G = tangentMatrix η * G := by
    rw [← h]
    ext i j
    have := congrArg (fun φ ↦ φ.ofConv (entry k n i j)) hconj
    simp only [convMul_entry] at this
    simpa [Matrix.mul_apply, tangentMatrix_apply, lift_entry] using this
  have hG' : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).2 (hG ▸ isUnit_one)
  exact tangentMatrix_injective (hG'.mul_right_cancel key)

end MainEquivalence

end
