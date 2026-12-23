import Canon.Lemmas.FurtherTheory.EllipticDouble.Action
import Canon.Lemmas.QuantumGroup.QuantumDModule.RestrictedOperators

/-!
# Homomorphisms of the elliptic double are determined by the canonical matrices

## Main results

* `Hopf.RibbonCompletion.EllipticDouble.algHom_ext`: homomorphisms with the same values on the
  canonical matrices are equal.
* `Hopf.RibbonCompletion.DiffOp.eq_ofEllipticDouble_iff`: **Rosso's map on the elliptic double** is
  the only homomorphism with its values on these matrices.
-/

open FurtherTheory.EllipticAction TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}

/-- Homomorphisms of the elliptic double that agree on the canonical matrices are equal. -/
theorem EllipticDouble.algHom_ext {X : Type*} [Ring X] [Algebra k X]
    {φ ψ : 𝓡.EllipticDouble →ₐ[k] X} (h : ∀ (W : FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (matA 𝓡 W hW) =
          Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) ψ (matA 𝓡 W hW) ∧
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (matB 𝓡 W hW) =
          Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) ψ (matB 𝓡 W hW)) :
    φ = ψ := by
  have e {W : FDRep k U} (ω : Module.Dual k (Module.End k W.V))
      {t : Module.End k W.V ⊗[k] 𝓡.EllipticDouble}
      (ht : Algebra.TensorProduct.map (AlgHom.id k _) φ t =
        Algebra.TensorProduct.map (AlgHom.id k _) ψ t) : φ (entry _ ω t) = ψ (entry _ ω t) := by
    rw [map_id_eq_lTensor, map_id_eq_lTensor] at ht
    exact (lid_rTensor_lTensor ω φ.toLinearMap t).symm.trans
      ((congrArg (entry X ω) ht).trans (lid_rTensor_lTensor ω ψ.toLinearMap t))
  exact AlgHom.ext (double_induction 𝓡 (fun W hW ω => e ω (h W hW).1)
    (fun W hW ω => e ω (h W hW).2) (fun c => (φ.commutes c).trans (ψ.commutes c).symm)
    (fun c d hc hd => by rw [map_add, map_add, hc, hd])
    (fun c d hc hd => by rw [map_mul, map_mul, hc, hd]))

/-- **Rosso's map on the elliptic double** is the only homomorphism to the differential operators
that takes the canonical matrix `A_W` to `A_W` and `B_W` to the image of `(ρ_W ⊗ id)(R₂₁ R)`. -/
theorem DiffOp.eq_ofEllipticDouble_iff [𝓡.LOperators] {φ : 𝓡.EllipticDouble →ₐ[k] 𝓡.DiffOp} :
    φ = ofEllipticDouble 𝓡 ↔ ∀ (W : FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (EllipticDouble.matA 𝓡 W hW) =
          matA 𝓡 W hW ∧
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (EllipticDouble.matB 𝓡 W hW) =
          matB 𝓡 W hW := by
  refine ⟨?_, fun h => EllipticDouble.algHom_ext fun W hW => ?_⟩
  · rintro rfl
    exact map_ofEllipticDouble
  · exact ⟨(h W hW).1.trans (map_ofEllipticDouble W hW).1.symm,
      (h W hW).2.trans (map_ofEllipticDouble W hW).2.symm⟩

end Hopf.RibbonCompletion
