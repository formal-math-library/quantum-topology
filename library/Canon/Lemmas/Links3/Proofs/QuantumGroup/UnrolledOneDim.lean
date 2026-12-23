import Canon.Bridge.Proofs.CGP.WeightModuleTensor
import Canon.Lemmas.Links3.Proofs.QuantumGroup.UnrolledModules
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Line
import Canon.Published3.QuantumGroup.UnrolledOneDim

/-!
# The one-dimensional weight modules as a monoidal functor

The one-dimensional modules `ℂ^H_(n r)` of the unrolled quantum group of `sl(2)` multiply as the
integers `n` add.  Some proofs have them as modules over the quotient of the algebra by `E ^ r` and
`F ^ r`; the functor `CGP.Bridge.toOtherModule` takes the official ones to these.

## Main results

* `Published3.Links.UnrolledOneDim.lineModuleTensorIso_hom`,
  `Published3.Links.UnrolledOneDim.lineModuleZeroIso_inv`: the isomorphisms that show how the
  modules multiply are the official ones.
* `Published3.Links.UnrolledOneDim.exists_isMonoidal`: the two monoidal functors on the integers are
  isomorphic as monoidal functors.
-/

noncomputable section

open CategoryTheory MonoidalCategory CGP.Bridge
open QuantumGroup QuantumGroup.UnrolledSl2
open Canon.UnrolledWeightModule (lineModule lineModuleTensorIso lineModuleZeroIso
  lineFunctorMonoidal)
open scoped TensorProduct

namespace Published3.Links.UnrolledOneDim

variable {r : ℕ} [r.AtLeastTwo]

/-- The image of the official one-dimensional module is that of the proofs: a vector with one entry
goes to this entry. -/
def lineIso (k : ℤ) : toOtherObj (oneDimModule r k) ≅ lineModule r k :=
  ObjectProperty.isoMk _ <| Canon.FinDimModule.isoMk
    (LinearEquiv.funUnique (Fin 1) ℂ ℂ).toFGModuleCatIso fun u => LinearMap.ext fun x => by
      obtain ⟨b, rfl⟩ := restrictedMap_surjective u
      exact congrArg (fun v : Fin 1 → ℂ => v 0)
        ((LinearMap.congr_fun (restrictedAction_restrictedMap (oneDimModule r k) b) x).trans
          (UnrolledModules.oneDimModule_action r k b x))

/-- **Products.** The isomorphism of the proofs between the product of two one-dimensional modules
and the third is the official one. -/
theorem lineModuleTensorIso_hom (j k : ℤ) :
    (tensorComparison _ _).hom ≫ (toOtherModule r).map
        (Functor.LaxMonoidal.μ (UnrolledSl2.oneDimFunctor r) ⟨j⟩ ⟨k⟩) ≫ (lineIso (j + k)).hom =
      ((lineIso j).hom ⊗ₘ (lineIso k).hom) ≫ (lineModuleTensorIso j k).hom := by
  refine otherHom_ext (TensorProduct.ext' fun x y => ?_)
  refine (congrFun (UnrolledSl2.oneDimTensorIso_hom_apply (r := r) j k x y) 0).trans ?_
  exact mul_comm (G := ℂ) (y 0) (x 0)

/-- **The unit.** The isomorphism of the proofs between the unit object and the module of weight
zero is the official one. -/
theorem lineModuleZeroIso_inv :
    unitComparison.hom ≫ (toOtherModule r).map
      (Functor.LaxMonoidal.ε (UnrolledSl2.oneDimFunctor r)) ≫ (lineIso 0).hom =
        lineModuleZeroIso.inv :=
  otherHom_ext (LinearMap.ext fun _ => rfl)

variable (r) in
/-- **The monoidal functor.** The official monoidal functor from the integers to the weight modules,
followed by the passage to the quotient algebra, is isomorphic to that of the proofs as a monoidal
functor. -/
theorem exists_isMonoidal :
    letI := lineFunctorMonoidal r
    ∃ e : UnrolledSl2.oneDimFunctor r ⋙ toOtherModule r ≅ Discrete.functor (lineModule r),
      NatTrans.IsMonoidal e.hom := by
  let := lineFunctorMonoidal r
  refine ⟨Discrete.natIso fun k => lineIso k.as, ?_, fun j k => ?_⟩
  · exact (Category.assoc _ _ _).trans lineModuleZeroIso_inv
  · exact (Category.assoc _ _ _).trans (lineModuleTensorIso_hom j.as k.as)

end Published3.Links.UnrolledOneDim
