import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.LieAction
import Canon.Lemmas.Comodule.CoeffSpan
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Functions

/-!
# Weighted representations as comodules

A weighted representation of a based root datum is a comodule over its Hopf algebra of matrix
coefficients, and the free Lie algebra on the operators acts on it through the point derivations
that it gives.

## Main definitions and results

* `RootPairing.Base.FunctionRing.toComod`: the comodule of a weighted representation.
* `RootPairing.Base.FunctionRing.lieAction_toComod`: the action of the Lie algebra on it.
* `RootPairing.Base.FunctionRing.coefficient_map`: naturality of the coefficients.
-/

noncomputable section

open Function CategoryTheory
open scoped TensorProduct

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base.FunctionRing

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type u} [Field k] [CharZero k] {b : P.Base}

/-- The matrix coefficient as a linear map in the vector. -/
def coefficientMap {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (φ : Module.Dual k M.V) : M.V →ₗ[k] b.FunctionRing k where
  toFun v := coefficient hM v φ
  map_add' v w := ext fun u => by
    simp only [map_add, LinearMap.add_apply, toForm_coefficient]
  map_smul' c v := ext fun u => by
    simp only [map_smul, LinearMap.smul_apply, toForm_coefficient, RingHom.id_apply]

omit [CharZero k] in
/-- Matrix coefficients are natural in the representation. -/
theorem coefficient_map {M N : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (hN : b.IsWeighted N) {g : M.V →ₗ[k] N.V} (hg : ∀ u v, g (M.ρ u v) = N.ρ u (g v)) (v : M.V)
    (φ : Module.Dual k N.V) : coefficient hN (g v) φ = coefficient hM v (φ ∘ₗ g) :=
  ext fun u => by simp only [toForm_coefficient, LinearMap.comp_apply, hg]

omit [CharZero k] in
/-- The forms of tensors determine them. -/
theorem tensorForm_injective : Injective (tensorForm (k := k) (b := b)) :=
  TensorProduct.dualDistrib_map_injective (toForm_injective k b) (toForm_injective k b)

/-- The coproduct of a matrix coefficient. -/
theorem comul_coefficient {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M) (v : M.V)
    (φ : Module.Dual k M.V) :
    Coalgebra.comul (R := k) (coefficient hM v φ) =
      ∑ i, coefficient hM (Module.finBasis k M.V i) φ ⊗ₜ[k]
        coefficient hM v ((Module.finBasis k M.V).coord i) := by
  refine tensorForm_injective (TensorProduct.ext' fun x y => ?_)
  rw [tensor_comul, map_sum, LinearMap.sum_apply]
  refine (Hopf.FDRep.coeff_mul_eq_sum M v φ x y).trans (Finset.sum_congr rfl fun i _ => ?_)
  rfl

/-- The coaction of a weighted representation. -/
def coaction {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M) :
    M.V →ₗ[k] M.V ⊗[k] b.FunctionRing k :=
  ∑ i, TensorProduct.mk k M.V (b.FunctionRing k) (Module.finBasis k M.V i) ∘ₗ
    coefficientMap hM ((Module.finBasis k M.V).coord i)

omit [CharZero k] in
/-- The values of the coaction. -/
theorem coaction_apply {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M) (v : M.V) :
    coaction hM v = ∑ i, Module.finBasis k M.V i ⊗ₜ[k]
      coefficient hM v ((Module.finBasis k M.V).coord i) := by
  simp only [coaction, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply]
  rfl

/-- The comodule of a weighted representation. -/
@[reducible]
def toComod {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M) :
    FDComod k (b.FunctionRing k) where
  carrier := M.V
  coact := coaction hM
  coassoc := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coaction_apply, map_sum,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, comul_coefficient, TensorProduct.tmul_sum,
      TensorProduct.sum_tmul, TensorProduct.assoc_tmul]
    exact Finset.sum_comm
  counit := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, coaction_apply, map_sum, LinearMap.lTensor_tmul,
      LinearMap.flip_apply, TensorProduct.mk_apply, counit_apply, toForm_coefficient, map_one,
      Module.End.one_apply]
    conv_rhs => rw [← (Module.finBasis k M.V).sum_repr v, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.coord_apply, TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- A coefficient map of the comodule is the matrix coefficient. -/
theorem coeffMap_toComod {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (φ : Module.Dual k M.V) (v : M.V) :
    FDComod.coeffMap (toComod hM) φ v = coefficient hM v φ := by
  refine ext fun u => ?_
  rw [FDComod.coeffMap_apply]
  show toForm k b (TensorProduct.lid k _ (φ.rTensor _ (coaction hM v))) u = _
  simp only [coaction_apply, map_sum, LinearMap.sum_apply, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply, toForm_coefficient]
  conv_rhs => rw [← (Module.finBasis k M.V).sum_repr (M.ρ u v), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Module.Basis.coord_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The value at an element of the generating algebra acts as the element. -/
theorem act_toComod {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (u : b.genAlgebra k) : FDComod.act ((toForm k b).flip u) (toComod hM) = M.ρ u := by
  refine LinearMap.ext fun v => ?_
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  refine (FDComod.apply_act (toComod hM) φ _ v).trans ?_
  rw [coeffMap_toComod hM φ v, LinearMap.flip_apply, toForm_coefficient]

/-- The point derivation of an element of the free Lie algebra acts as the element. -/
theorem lieAction_toComod {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (x : FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y)) :
    (toComod hM).lieAction (lieMap k b x) = M.ρ (UniversalEnvelopingAlgebra.ι k x) :=
  act_toComod hM (UniversalEnvelopingAlgebra.ι k x)

end RootPairing.Base.FunctionRing
