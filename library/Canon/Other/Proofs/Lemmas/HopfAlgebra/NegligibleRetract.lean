import Canon.Other.Proofs.HopfAlgebra.ModuleCategory
import Canon.Other.Proofs.HopfAlgebra.NegligibleModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.PartialQuantumTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PartialTraceCyclic

/-!
# Negligible modules and retracts

A retract of a negligible module, or of its tensor product with any module on the right, is
negligible.

## Main statements

* `Canon.IsNegligibleModule.of_retract`
* `Canon.IsNegligibleModule.of_retract_tensor`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon.IsNegligibleModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] {g : H}
  {hg : IsPivotalElement k g}

/-- A retract of a negligible module is negligible. -/
theorem of_retract {X Z : Type*} [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
    [FiniteDimensional k X] [AddCommGroup Z] [Module k Z] [Module H Z] [IsScalarTower k H Z]
    [FiniteDimensional k Z] (hX : IsNegligibleModule hg X) {i : Z →ₗ[H] X} {r : X →ₗ[H] Z}
    (h : r ∘ₗ i = LinearMap.id) : IsNegligibleModule hg Z := fun f => by
  have h0 := hX (i ∘ₗ f ∘ₗ r)
  rw [quantumTrace,
    show Algebra.lsmul k k X g ∘ₗ (i ∘ₗ f ∘ₗ r).restrictScalars k =
      i.restrictScalars k ∘ₗ Algebra.lsmul k k Z g ∘ₗ (f ∘ₗ r).restrictScalars k from
      LinearMap.ext fun x => (i.map_smul g _).symm,
    LinearMap.trace_comp_comm'] at h0
  rw [quantumTrace, ← h0]
  congr 1
  refine LinearMap.ext fun z => ?_
  show g • f z = g • f (r (i z))
  rw [show r (i z) = z from LinearMap.congr_fun h z]

/-- A retract of the tensor product of a negligible module with any module is negligible. -/
theorem of_retract_tensor {X W : FinDimModule k H} {Z : Type*} [AddCommGroup Z] [Module k Z]
    [Module H Z] [IsScalarTower k H Z] [FiniteDimensional k Z] (hX : IsNegligibleModule hg X)
    {i : Z →ₗ[H] (X ⊗ W : FinDimModule k H)} {r : (X ⊗ W : FinDimModule k H) →ₗ[H] Z}
    (h : r ∘ₗ i = LinearMap.id) : IsNegligibleModule hg Z := by
  refine of_retract (X := (X ⊗ W : FinDimModule k H)) (fun e => ?_) h
  let M : Module.End k (X ⊗[k] W) := e.restrictScalars k
  have hact : ∀ (a : H) (t : X ⊗[k] W),
      tensorPairAction X W (Coalgebra.comul (R := k) a) t = FinDimModule.tensorAction X W a t :=
    fun a t => rfl
  have hM : ∀ a : H, Commute M (tensorPairAction X W (Coalgebra.comul (R := k) a)) := fun a =>
    LinearMap.ext fun t => by
      show M (tensorPairAction X W (Coalgebra.comul (R := k) a) t) =
        tensorPairAction X W (Coalgebra.comul (R := k) a) (M t)
      rw [hact, hact]
      exact e.map_smul a t
  set z := partialTraceRight (M * LinearMap.lTensor X (Algebra.lsmul k k W g))
  let z' : Module.End H X :=
    { toFun := z
      map_add' := map_add z
      map_smul' := fun a x =>
        (LinearMap.congr_fun (commute_partialTraceRight_pivotal hg hM a).eq x).symm }
  have hz : LinearMap.trace k X (Algebra.lsmul k k X g * z) = 0 := hX z'
  have hg' : (tensorPairAction X W (Coalgebra.comul (R := k) g) : Module.End k (X ⊗[k] W)) =
      LinearMap.rTensor W (Algebra.lsmul k k X g) * LinearMap.lTensor X
          (Algebra.lsmul k k W g) := by
    rw [hg.isGroupLikeElem.comul_eq_tmul_self, tensorPairAction_tmul]
    exact TensorProduct.ext' fun x y => by simp
  show LinearMap.trace k (X ⊗[k] W) (tensorPairAction X W (Coalgebra.comul (R := k) g) * M) = 0
  rw [hg', mul_assoc, trace_rTensor_mul, partialTraceRight_lTensor_comm]
  exact hz

end Canon.IsNegligibleModule

end
