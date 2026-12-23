import Canon.Lemmas.QuantumInvariant.TorusKnot.Decomposition
import Canon.Published3.QuantumGroup.HighestWeightSpace

/-!
# Singular vectors of a matrix module of a quantum group

An algebra homomorphism `ρ` from `U_q(𝔤)` to matrices makes the column vectors a module over
`U_q(𝔤)`. The singular vectors of weight `μ` of `ρ`, together with zero, are the highest weight
space of this module for the weight with coordinates `μ` in the fundamental weights.

## Main results

* `Published3.Links.SingularVectors.comap_highestWeightSpace`
-/

open QuantumGroup

namespace Published3.Links.SingularVectors

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- **Singular vectors.** A column vector is a singular vector of weight `μ` of a matrix module, or
zero, exactly when it lies in the highest weight space of weight `μ` of the module of column
vectors. -/
theorem comap_highestWeightSpace (μ : I → ℤ) :
    (Published3.QuantumGroup.highestWeightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (RepModule (columnRep ρ)) (C.weight μ)).comap (RepModule.of (columnRep ρ)).toLinearMap =
      singularVectors C s ρ μ := by
  refine Submodule.ext fun x => ?_
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, Published3.QuantumGroup.highestWeightSpace,
    Submodule.mem_inf, Submodule.mem_iInf, of_mem_weightSpace_iff, mem_singularVectors]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [LinearMap.mem_ker, Algebra.lsmul_coe]
  beta_reduce
  rw [RepModule.smul_of, columnRep_apply, map_eq_zero_iff _ (RepModule.of (columnRep ρ)).injective]

end Published3.Links.SingularVectors
