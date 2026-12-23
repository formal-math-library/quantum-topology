/-
The evaluation and the coevaluation of a representation of the restricted quantum group and its
contragredient are intertwiners.
-/
import Canon.Lemmas.Hopf.SubalgebraDual
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorRep
import Canon.Lemmas.QuantumGroup.RestrictedAntipodeHom

/-!
# Evaluation and coevaluation for the restricted quantum group

Let `ρ` be a representation of the restricted quantum group `RestrictedUq R k q` on a
`k`-module `V`, and let `RestrictedUq.contragredient ρ` be the contragredient representation on
the dual module.  For a Cartan datum of finite type:

* `RestrictedUq.isRepHom_contractLeft_tensorRep`: the evaluation `V* ⊗ V → k` intertwines the
  tensor product of the contragredient with `ρ` and the trivial representation;
* `RestrictedUq.isRepHom_projectiveCoevaluation_tensorRep`: for `V` finitely generated and
  projective, the coevaluation `k → V ⊗ V*` intertwines the trivial representation and the
  tensor product of `ρ` with its contragredient.
-/

open TensorProduct Hopf

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {k : Type*} [CommRing k] {q : kˣ}
variable {V : Type*} [AddCommGroup V] [Module k V]

variable (R) in
/-- The antipode of the generic quantum group, as a linear endomorphism, preserves Lusztig's
integral form over `ℤ[X, X⁻¹]`. -/
theorem antiHomLinear_antipode_mem_lusztigForm (x : Uq.lusztigForm ℤ ℚ R) :
    Hopf.antiHomLinear (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) R)
      (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) ∈ Uq.lusztigForm ℤ ℚ R :=
  Uq.antipode_mem_lusztigForm (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
    (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ) x

/-- In the contragredient representation the image of an element `x` of the integral form acts
as the transpose of the action of the image of `S x`. -/
theorem contragredient_ofLusztigForm (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)
    (x : Uq.lusztigForm ℤ ℚ R) :
    haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
    contragredient ρ (ofLusztigForm R k q x) =
      Module.Dual.transpose (R := k) (ρ (ofLusztigForm R k q
        ((Uq.lusztigForm ℤ ℚ R).antipodeRestrict
          (Hopf.antiHomLinear (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) R))
          (antiHomLinear_antipode_mem_lusztigForm R) x))) := by
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
  rw [contragredient_apply_apply]
  have h := antipodeHom_tmul R k q 1 x ((Uq.lusztigForm ℤ ℚ R).antipodeRestrict
      (Hopf.antiHomLinear (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) R))
      (antiHomLinear_antipode_mem_lusztigForm R) x) rfl
  exact congrArg (fun z => φ (ρ z.unop v)) h

/-- The evaluation `V* ⊗ V → k` intertwines the tensor product of the contragredient of a
representation `ρ` of the restricted quantum group with `ρ` and the trivial representation. -/
theorem isRepHom_contractLeft_tensorRep [Fintype I] (hC : C.IsFiniteType)
    (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) :
    IsRepHom (tensorRep hC (contragredient ρ) ρ) (trivialRep R k q) (contractLeft k V) :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).isRepHom_contractLeft_tensorRep _ _ _ _
    (Hopf.antiHomLinear (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) R))
    (antiHomLinear_antipode_mem_lusztigForm R) ρ (contragredient ρ)
    (fun h => Uq.antipode_left h) (contragredient_ofLusztigForm ρ)

/-- The coevaluation `k → V ⊗ V*` of a finitely generated projective module intertwines the
trivial representation and the tensor product of a representation `ρ` of the restricted quantum
group with its contragredient. -/
theorem isRepHom_projectiveCoevaluation_tensorRep [Fintype I] (hC : C.IsFiniteType)
    [Module.Finite k V] [Module.Projective k V] (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) :
    IsRepHom (trivialRep R k q) (tensorRep hC ρ (contragredient ρ))
      (Module.projectiveCoevaluation k V) :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).isRepHom_projectiveCoevaluation_tensorRep _ _ _ _
    (Hopf.antiHomLinear (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) R))
    (antiHomLinear_antipode_mem_lusztigForm R) ρ (contragredient ρ)
    (fun h => Uq.antipode_right h) (contragredient_ofLusztigForm ρ)

end RestrictedUq

end QuantumGroup
