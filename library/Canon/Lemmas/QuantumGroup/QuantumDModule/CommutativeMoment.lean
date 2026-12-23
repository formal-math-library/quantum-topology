/-
Quantum moment maps for a commutative ribbon Hopf algebra.
-/
import Canon.FurtherTheory.QuantumDModule.MomentMap
import Canon.QuantumGroup.QuantumDModule.EllipticDouble
import Canon.QuantumGroup.QuantumDModule.LocallyFinitePart

/-!
# Quantum moment maps for a commutative Hopf algebra

A commutative ribbon Hopf algebra `U` acts on `D_q(U)` by the counit (`act_of_commutative`), so
every character of `U'` is a quantum moment map (`isQuantumMomentMap_character`).
-/

open TensorProduct FurtherTheory
open scoped Coalgebra

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  (hU : ∀ x y : U, x * y = y * x)

include hU

/-- A commutative `U` acts on `D_q(U)` by the counit. -/
theorem act_of_commutative (x : U) (d : 𝓡.EllipticDouble) :
    𝓡.EllipticDouble.2.1.act x d = (Coalgebra.counit x : k) • d := by
  have hc : ∀ (x : U) (c : 𝓡.coefficientSpace),
      coefficientRep 𝓡 x c = (Coalgebra.counit x : k) • c := fun x c =>
    Subtype.ext (LinearMap.ext fun u => by
      have e : ∑ i ∈ (ℛ k x).index, HopfAlgebra.antipode k ((ℛ k x).left i) * u * (ℛ k x).right i =
          (Coalgebra.counit x : k) • u := by
        refine (Finset.sum_congr rfl fun i _ => ?_).trans ((Finset.sum_mul _ _ u).symm.trans
          ((congrArg (· * u) (HopfAlgebra.sum_antipode_mul_eq_smul (R := k) (ℛ k x))).trans
            (by rw [smul_mul_assoc, one_mul])))
        rw [mul_assoc, hU u, mul_assoc]
      refine (coefficientAction_apply x _ u).trans ?_
      rw [← map_sum, e, map_smul]
      rfl)
  obtain ⟨t, rfl⟩ : ∃ t, EllipticDouble.proj 𝓡 t = d := RingQuot.mkAlgHom_surjective k _ d
  induction t using TensorAlgebra.induction generalizing x with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      𝓡.EllipticDouble.2.1.act_one, smul_comm]
  | ι p =>
    refine (presentedAction_act _ (EllipticDouble.orbitHom_rel 𝓡) x _).trans
      ((orbitHom_ι _ _ p x).trans ?_)
    rw [show prodRep (coefficientRep 𝓡) (coefficientRep 𝓡) x p =
      (Coalgebra.counit x : k) • p from Prod.ext (hc x p.1) (hc x p.2), map_smul, map_smul]
    rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add]
  | mul a b ha hb =>
    rw [map_mul, 𝓡.EllipticDouble.2.1.act_mul, ← (ℛ k x).eq]
    simp only [TensorProduct.sum_tmul, map_sum, tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
      TensorProduct.lift.tmul, AlgHom.toLinearMap_apply, LinearMap.mul'_apply, ha, hb,
      smul_mul_smul_comm, ← Finset.sum_smul]
    refine congrArg (· • _) ?_
    have h := congrArg (Coalgebra.counit (R := k)) (Coalgebra.sum_counit_smul (ℛ k x))
    simpa using h

/-- So every character of `U'` is a quantum moment map. -/
theorem isQuantumMomentMap_character (χ : (locallyFinitePart k U).1 →ₐ[k] k) :
    IsQuantumMomentMap (locallyFinitePart k U).2.1 (locallyFinitePart k U).2.2
      𝓡.EllipticDouble.2.1 ((Algebra.ofId k 𝓡.EllipticDouble).comp χ) where
  map_act x y := by
    have h : (locallyFinitePart k U).2.2.act x y = (Coalgebra.counit x : k) • y :=
      Subtype.ext ((HopfAlgebra.adjointAction_eq_hopfAdjoint x (y : U)).trans
        ((Hopf.adjoint_eq_counit_smul_iff_central (R := k) (y : U)).2 (fun z => hU z y) x))
    rw [act_of_commutative 𝓡 hU, h, map_smul]
  mul_eq x a := by
    have h : ∀ t : U ⊗[k] (locallyFinitePart k U).1, LinearMap.mul' k 𝓡.EllipticDouble
        (TensorProduct.map (𝓡.EllipticDouble.2.1.act.toLinearMap.flip a)
          ((Algebra.ofId k 𝓡.EllipticDouble).comp χ).toLinearMap t) =
        χ (TensorProduct.lid k _ ((Coalgebra.counit (R := k)).rTensor _ t)) • a := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, add_smul, hp, hq]
      | tmul u y =>
        have h' : algebraMap k 𝓡.EllipticDouble (χ y) * a = χ y • a := (Algebra.smul_def _ a).symm
        simp [act_of_commutative 𝓡 hU, Algebra.ofId_apply, mul_smul, ← h', Algebra.commutes]
    refine Eq.trans ?_ (h _).symm
    rw [show TensorProduct.lid k _ ((Coalgebra.counit (R := k)).rTensor _
      ((locallyFinitePart k U).2.1.coact x)) = x from
        LinearMap.congr_fun (locallyFinitePart k U).2.1.counit_coact x, Algebra.smul_def]
    rfl

end Hopf.RibbonCompletion
