import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalClassicalLimit
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalCompletedPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.SymbolBound
import Canon.Published3.QuantumGroup.ClassicalReduction

/-!
# The classical limit of the completed tensor powers of the quantum group

The proofs take the constant term of an element of a completed tensor power of the quantum group in
the tensor power of the classical limit. Read in the tensor power of the enveloping algebra, it is
the official reduction modulo `ℏ`.

## Main results

* `Published3.Links.FormalTensorReduction.tensorToEnveloping_power`: the reductions modulo `ℏ`.
-/

noncomputable section

namespace Published3.Links.FormalTensorReduction

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)
open Published3.DrinfeldJimbo (toEnveloping tensorPowerToEnveloping tensorToEnveloping)
open Published3.Links.CompletedPower (leg power power_tensorLeg)
open Published3.Links.FormalQuantumGroup (equiv toEnveloping_equiv algHom_ext_legs)

open scoped TensorProduct

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I}
  {n : ℕ}

/-- The reduction of an element in a leg. -/
theorem tensorToEnveloping_leg {t : k⟦X⟧} (i : Fin n) (x : UhB k C t) :
    tensorToEnveloping k C t n (leg k _ i x) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ => _) i (toEnveloping k C t x) := by
  let : Algebra k⟦X⟧
      (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan)) :=
    Algebra.compHom _ constantCoeff
  change tensorPowerToEnveloping k C t n (PiTensorProduct.singleAlgHom i x) = _
  rw [tensorPowerToEnveloping, AlgHom.coe_restrictScalars', PiTensorProduct.liftAlgHom_apply,
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.lift.tprod,
    PiTensorProduct.singleAlgHom_apply]
  exact congrArg (PiTensorProduct.tprod k) (funext fun j => Pi.apply_mulSingle
    (fun _ => toEnveloping k C t) (fun _ => map_one _) i x j)

variable {d : I → kˣ}

omit [DecidableEq I] in
/-- The constant term of an element in a leg. -/
theorem tensorClassicalHom_tensorLeg {a : I → I → ℤ} (i : Fin n)
    (x : Canon.FormalQuantumGroup a d) : tensorClassicalHom a d n (tensorLeg a d i x) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ => Classical a k) i
        (classicalHom a d x) := by
  obtain ⟨u, rfl⟩ := mk_surjective x
  rw [tensorLeg_mk, tensorClassicalHom_tensorMk, classicalHom_mk]
  have h : constantCoeff (Canon.legSeries (k := k) i u) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ => Free I k) i (constantCoeff u) := by
    rw [Canon.legSeries, mapAlgHom_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply]
    rfl
  rw [h]
  exact Canon.tensorPowerLift_single _ _ _ _

variable (hd : ∀ i, (d i : k) = C.d i)

/-- **The reduction modulo `ℏ`** of a completed tensor power is the constant term, read in the
tensor power of the enveloping algebra. -/
theorem tensorToEnveloping_power (x : TensorPower C.toOther.a d n) :
    tensorToEnveloping k C (halfParameter k) n (power n (equiv C d hd) x) =
      PiTensorProduct.congr (fun _ => (Classical.envelopingEquiv C.toOther k).toLinearEquiv)
        (tensorClassicalHom C.toOther.a d n x) := by
  let : Algebra k⟦X⟧
      (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan)) :=
    Algebra.compHom _ constantCoeff
  let E : Classical C.toOther.a k ≃ₐ[k]
      UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) :=
    Classical.envelopingEquiv C.toOther k
  let e : (⨂[k] _ : Fin n, Classical C.toOther.a k) →ₐ[k]
      ⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) :=
    PiTensorProduct.liftAlgHom ((PiTensorProduct.tprod k).compLinearMap fun _ => E.toLinearMap)
      (congrArg (PiTensorProduct.tprod k) (funext fun _ => map_one E))
      fun x y => (congrArg (PiTensorProduct.tprod k) (funext fun i => map_mul E (x i) (y i))).trans
        (PiTensorProduct.tprod_mul_tprod _ _).symm
  have : IsHausdorff (Ideal.span {(X : k⟦X⟧)})
      (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan)) := by
    refine ⟨fun x hx => ?_⟩
    have h := hx 1
    rw [SModEq.zero, pow_one, Submodule.ideal_span_singleton_smul] at h
    obtain ⟨y, -, rfl⟩ := h
    change constantCoeff (X : k⟦X⟧) • y = 0
    rw [constantCoeff_X, zero_smul]
  refine DFunLike.congr_fun (algHom_ext_legs
    (f := { toRingHom := (tensorToEnveloping k C (halfParameter k) n).toRingHom.comp
              (power n (equiv C d hd)).toRingEquiv.toRingHom
            commutes' := fun r => ?_ })
    (g := { toRingHom := e.toRingHom.comp (tensorClassicalHom C.toOther.a d n).toRingHom
            commutes' := fun r => ?_ }) fun i y => ?_) x
  · refine (congrArg (tensorToEnveloping k C (halfParameter k) n)
      ((power n (equiv C d hd)).commutes r)).trans ?_
    change tensorPowerToEnveloping k C (halfParameter k) n (algebraMap k⟦X⟧ _ r) = _
    rw [Algebra.algebraMap_eq_smul_one, DrinfeldJimbo.tensorPowerToEnveloping_smul, map_one]
    exact (Algebra.algebraMap_eq_smul_one _).symm
  · change e (tensorClassicalHom C.toOther.a d n (algebraMap k⟦X⟧ _ r)) = _
    rw [Algebra.algebraMap_eq_smul_one, tensorClassicalHom_smul, map_one, map_smul, map_one]
    exact (Algebra.algebraMap_eq_smul_one _).symm
  · change tensorToEnveloping k C (halfParameter k) n (power n (equiv C d hd)
      (tensorLeg C.toOther.a d i y)) = e (tensorClassicalHom C.toOther.a d n
        (tensorLeg C.toOther.a d i y))
    rw [power_tensorLeg, tensorToEnveloping_leg, toEnveloping_equiv, tensorClassicalHom_tensorLeg]
    exact (congrArg (PiTensorProduct.tprod k) (funext fun j => Pi.apply_mulSingle (fun _ => E)
      (fun _ => map_one E) i (classicalHom C.toOther.a d y) j)).symm.trans
        (PiTensorProduct.lift.tprod _).symm

end Published3.Links.FormalTensorReduction
