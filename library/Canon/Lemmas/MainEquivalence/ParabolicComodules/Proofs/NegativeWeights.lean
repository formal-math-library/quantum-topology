import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeGrading
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Proofs.GraphVectors

/-!
# Vectors of negative weight

The graph of the character of a cone of highest weight vectors fixes no vector of an exterior
product `V ⊠ χⁿ` with `n < 0`: its matrix coefficients would be functions of negative degree on the
cone.

## Main result

* `MainEquivalence.IsCellFunction.eq_zero_of_graphHom`
-/

noncomputable section

universe u

open HopfAlgebra SatakeTheory SatakeTheory.Parabolic FDComod
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {l : X →+ ℤ} (hH : IsReductive k H) (B : BorelTorus k H X)
  (hl : B.IsDominant l)

include hH hl

/-- The graph of the character of the cone fixes no vector of negative weight. -/
theorem IsCellFunction.eq_zero_of_graphHom {d : H} {g : GroupLike k (ParabolicFunctions B.torus l)}
    (hd : IsCellFunction B.torus l d g) {μ : X} (hμ : B.torus d = AddMonoidAlgebra.single μ 1)
    (hlμ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c μ = 0))
    (hl₀ : ∃ α ∈ B.roots, l α ≠ 0) {V : FDComod.{u, u} k H} {n : ℤ} (hn : n < 0)
    (h1 : IsGroupLikeElem k (AddMonoidAlgebra.single n (1 : k)))
    {v : externalTensor V (characterComodule _ h1)}
    (hv : (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction B.torus) l)) g : H ⊗[k] AddMonoidAlgebra k ℤ →ₐ[k]
      ParabolicFunctions B.torus l).toLinearMap.lTensor _ ((externalTensor V _).coact v) = v ⊗ₜ 1) :
    v = 0 := by
  let π := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction B.torus) l)
  obtain ⟨v, rfl⟩ : ∃ v' : V, v' ⊗ₜ[k] (1 : k) = v := (TensorProduct.rid k V).symm.surjective v
  have hv' := lTensor_coact_of_graphHom (π := π) h1 hv
  suffices h : v = 0 by rw [h, TensorProduct.zero_tmul]
  refine (Module.forall_dual_apply_eq_zero_iff k v).1 fun ξ => ?_
  have hf : (π : H →ₐ[k] _).toLinearMap.lTensor H (Coalgebra.comul (coeffMap V ξ v)) =
      coeffMap V ξ v ⊗ₜ ((g ^ n : GroupLike k _) : ParabolicFunctions B.torus l) := by
    rw [comul_coeffMap, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hv', LinearMap.rTensor_tmul]
  have hF : coeffMap V ξ v ⊗ₜ AddMonoidAlgebra.single n (1 : k) ∈
      rightInvariants (graphHom π g) := by
    refine mem_rightInvariants_graphHom.2 fun m => ?_
    rw [monoidAlgebraCoeffs_tmul_single]
    obtain rfl | hm := eq_or_ne m n
    · simpa using hf
    · simp [Finsupp.single_eq_of_ne hm]
  have h₀ := (hd.coeff_eq hH B hl hμ hlμ hl₀ hF).1 n hn
  rw [monoidAlgebraCoeffs_tmul_single, Finsupp.single_eq_same] at h₀
  rw [← counit_coeffMap, h₀, map_zero]

end MainEquivalence

end
