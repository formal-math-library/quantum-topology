/-
The functionals on a bialgebra as a representation, by right translation.
-/
import Canon.Lemmas.Hopf.FRT.DualPairing
import Canon.Lemmas.Hopf.Representation

/-!
# Right translation of functionals

A bialgebra `U` acts on its functionals by `(u • f) x = f (x * u)`.  The convolution product is a
homomorphism of representations from the tensor square, the value at `1` of `u • f` is `f u`, and
the coefficients of a matrix representation span copies of it.

## Main results

* `Bialgebra.translateRight`: the representation.
* `Bialgebra.isRepHom_mul'_translateRight`: the convolution product is a homomorphism.
* `Bialgebra.translateRight_coordFun`: the action on the coefficients of a matrix representation.
-/

open scoped TensorProduct

open WithConv

universe u v

noncomputable section

namespace Bialgebra

variable (k : Type u) [CommRing k] (U : Type v) [Ring U] [Bialgebra k U]

/-- The action on functionals by right translation. -/
def translateRight : U →ₐ[k] Module.End k (WithConv (U →ₗ[k] k)) :=
  AlgHom.ofLinearMap
    { toFun := fun u =>
        { toFun := fun f => toConv (f.ofConv ∘ₗ LinearMap.mulRight k u)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun u v => LinearMap.ext fun f => WithConv.ext (LinearMap.ext fun x =>
        (congrArg f.ofConv (mul_add x u v)).trans (map_add f.ofConv _ _))
      map_smul' := fun c u => LinearMap.ext fun f => WithConv.ext (LinearMap.ext fun x =>
        (congrArg f.ofConv (mul_smul_comm c x u)).trans (map_smul f.ofConv _ _)) }
    (LinearMap.ext fun f => WithConv.ext (LinearMap.ext fun x => congrArg f.ofConv (mul_one x)))
    (fun u v => LinearMap.ext fun f => WithConv.ext (LinearMap.ext fun x =>
      congrArg f.ofConv (mul_assoc x u v).symm))

variable {k U}

/-- The values of a translated functional. -/
@[simp]
theorem translateRight_apply (u : U) (f : WithConv (U →ₗ[k] k)) (x : U) :
    translateRight k U u f x = f (x * u) := rfl

/-- The convolution product is a homomorphism of representations. -/
theorem isRepHom_mul'_translateRight :
    Hopf.IsRepHom (Hopf.tensorRep (translateRight k U) (translateRight k U)) (translateRight k U)
      (LinearMap.mul' k (WithConv (U →ₗ[k] k))) := by
  intro u
  refine TensorProduct.ext' fun f g => WithConv.ext (LinearMap.ext fun x => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mul'_apply, translateRight_apply,
    LinearMap.convMul_apply, Bialgebra.comul_mul, Hopf.tensorRep_apply]
  induction Coalgebra.comul (R := k) u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, mul_add, LinearMap.add_apply, ← ha, ← hb]; rfl
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.mul'_apply, LinearMap.convMul_apply]
    induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, add_mul, hy, hz]
    | tmul y z => simp

/-- Translation of the unit functional. -/
theorem translateRight_one (u : U) :
    translateRight k U u 1 = Coalgebra.counit (R := k) u • (1 : WithConv (U →ₗ[k] k)) := by
  ext x
  simp [mul_comm]

/-- The value at `1` of a convolution product. -/
theorem convMul_one_apply (f g : WithConv (U →ₗ[k] k)) : (f * g) 1 = f 1 * g 1 := by
  rw [LinearMap.convMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : U →ₐ[k] Matrix ι ι k)

/-- Translation of the coefficients of a matrix representation. -/
theorem translateRight_coordFun (u : U) (i j : ι) :
    translateRight k U u (FRT.coordFun ρ i j) = ∑ l, ρ u l j • FRT.coordFun ρ i l := by
  ext x
  change ρ (x * u) i j = _
  simp [Matrix.mul_apply, mul_comm]

end Bialgebra

end
