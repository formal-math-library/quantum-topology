import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Spectrum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorPower

/-!
# Tensor powers of a module as weight representations at parameter one

At parameter one Serre's Lie algebra acts on a tensor product of weight representations by
primitive elements. So the comparison of the tensor power of a weight representation with the
tensor power of modules carries the action to the sum of the actions at all places.

## Main results

* `Canon.WeightRepresentation.serreAction_tensor`
* `Canon.WeightRepresentation.modulePowerEquiv_serreAction`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

open SerreAlgebra FiniteType.KZ

section Field

universe u

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {k : Type u} [Field k]

/-- The unit carries the zero action. -/
theorem serreAction_unit (x : D.lieAlgebra k) :
    serreAction (unit D.weightLattice (1 : kˣ)) x = 0 :=
  LieHom.congr_fun (lieHom_ext (ψ := 0) (fun i => (serreAction_gen _ i).2.1)
    fun i => (serreAction_gen _ i).2.2) x

/-- The action on a tensor product is primitive. -/
theorem serreAction_tensor (V W : WeightRepresentation D.weightLattice (1 : kˣ))
    (x : D.lieAlgebra k) :
    serreAction (tensor V W) x =
      (serreAction V x).rTensor W.space + (serreAction W x).lTensor V.space := by
  let r := Module.End.rTensorAlgHom k V.space W.space
  let l := Module.End.lTensorAlgHom k W.space V.space
  have hc : ∀ f g, Commute (r f) (l g) := fun _ _ => TensorProduct.ext' fun _ _ => rfl
  let ψ : D.lieAlgebra k →ₗ⁅k⁆ Module.End k (V.space ⊗[k] W.space) :=
    { (r.toLinearMap ∘ₗ (serreAction V).toLinearMap) +
        (l.toLinearMap ∘ₗ (serreAction W).toLinearMap) with
      map_lie' := fun {y z} => by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.add_apply,
          LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
          LieHom.coe_toLinearMap, LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub,
          map_mul, mul_add, add_mul, (hc (serreAction V z) (serreAction W y)).eq,
          (hc (serreAction V y) (serreAction W z)).eq]
        abel }
  have hK : ∀ (U : WeightRepresentation D.weightLattice (1 : kˣ)) i, U.K i = 1 ∧ U.Kinv i = 1 :=
    fun U i => ⟨U.ext_weight fun μ v hv => by simp [U.K_apply i hv, KValue],
      U.ext_weight fun μ v hv => by simp [U.Kinv_apply i hv, KValue]⟩
  refine LieHom.congr_fun (lieHom_ext (φ := serreAction (tensor V W)) (ψ := ψ) (fun i => ?_)
    fun i => ?_) x
  · refine (serreAction_gen (tensor V W) i).2.1.trans ?_
    change V.tensorE W i = (serreAction V _).rTensor W.space + (serreAction W _).lTensor V.space
    rw [(serreAction_gen V i).2.1, (serreAction_gen W i).2.1]
    exact TensorProduct.ext' fun v w => by simp [tensorE_tmul, (hK W i).1]
  · refine (serreAction_gen (tensor V W) i).2.2.trans ?_
    change V.tensorF W i = (serreAction V _).rTensor W.space + (serreAction W _).lTensor V.space
    rw [(serreAction_gen V i).2.2, (serreAction_gen W i).2.2]
    exact TensorProduct.ext' fun v w => by simp [tensorF_tmul, (hK V i).2]

end Field

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V] [FiniteDimensional ℂ V]

variable (V) in
/-- The tensor power of a module as a weight representation is the tensor power of the module. -/
def modulePowerEquiv (hD : D.IsFiniteType) (n : ℕ) :
    ((ofLieModule V hD).tensorPower n).space ≃ₗ[ℂ] ⨂[ℂ] _ : Fin n, V :=
  (ofLieModule V hD).tensorPowerEquiv n

/-- The tensor power of a module carries the sum of the actions at all places. -/
theorem modulePowerEquiv_serreAction (hD : D.IsFiniteType) (x : D.lieAlgebra ℂ) : ∀ n w,
    modulePowerEquiv V hD n (serreAction ((ofLieModule V hD).tensorPower n) x w) =
      blockLie D V Finset.univ x (modulePowerEquiv V hD n w)
  | 0, w => by
    rw [show serreAction ((ofLieModule V hD).tensorPower 0) x = 0 from serreAction_unit x,
      blockLie_apply, Finset.univ_eq_empty, Finset.sum_empty, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply]
  | n + 1, w => by
    refine LinearMap.congr_fun (f := (modulePowerEquiv V hD (n + 1)).toLinearMap ∘ₗ
        serreAction ((ofLieModule V hD).tensorPower (n + 1)) x)
      (g := blockLie D V Finset.univ x ∘ₗ (modulePowerEquiv V hD (n + 1)).toLinearMap)
      (TensorProduct.ext' fun w (v : V) => ?_) w
    have h := LinearMap.congr_fun
      (serreAction_tensor ((ofLieModule V hD).tensorPower n) (ofLieModule V hD) x) (w ⊗ₜ v)
    refine (congrArg (modulePowerEquiv V hD (n + 1)) h).trans ?_
    simp only [LinearMap.add_apply, serreAction_ofLieModule]
    refine (map_add (modulePowerEquiv V hD (n + 1)) _ _).trans ?_
    change tensorSnoc ℂ V n (modulePowerEquiv V hD n
          (serreAction ((ofLieModule V hD).tensorPower n) x w) ⊗ₜ v) +
        tensorSnoc ℂ V n (modulePowerEquiv V hD n w ⊗ₜ LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x v) =
      blockLie D V Finset.univ x (tensorSnoc ℂ V n (modulePowerEquiv V hD n w ⊗ₜ v))
    rw [modulePowerEquiv_serreAction hD x n w, blockLie_apply, blockLie_apply,
      Fin.sum_univ_castSucc, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      TensorProduct.sum_tmul, map_sum]
    simp only [placeLie_apply]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => LinearMap.congr_fun
        (map_mulSingle_tensorSnoc (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x) a)
        (modulePowerEquiv V hD n w ⊗ₜ v)
    · exact LinearMap.congr_fun
        (map_mulSingle_tensorSnoc_last (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x))
        (modulePowerEquiv V hD n w ⊗ₜ v)

end Canon.WeightRepresentation

end
