/-
The tensor product of bimodules and balanced maps.
-/
import Canon.Subfactor.BimodCat

/-!
# The tensor product of bimodules represents the balanced maps

## Main result

* `Subfactor.BimodCatB.existsUnique_tensor_iff`
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra MonoidalCategory

universe w u

namespace Subfactor.BimodCatB

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- **The tensor product of bimodules is the tensor product over the algebra:** a bilinear map on
`X × Y` is a linear map out of `X ⊗ Y`, which is then unique, if and only if it is balanced over
`A`. -/
theorem existsUnique_tensor_iff (X Y : BimodCatB k A) {P : Type u} [AddCommGroup P] [Module k P]
    (f : X →ₗ[k] Y →ₗ[k] P) :
    (∃! g : (X ⊗ Y : BimodCatB k A) →ₗ[k] P, ∀ x y, g (bimodTensor.tmul x y) = f x y) ↔
      ∀ (x : X) (a : A) (y : Y),
        f (((1 : A) ⊗ₜ[k] op a) • x) y = f x ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • y) := by
  let X' := X.toModuleCat
  let Y' := Y.toModuleCat
  refine ⟨fun ⟨g, hg, _⟩ x a y => ?_, fun h => ⟨bimodTensor.liftK (X := X') (Y := Y') f h,
    bimodTensor.liftK_tmul (X := X') (Y := Y') f h, fun g hg => ?_⟩⟩
  · exact (hg _ y).symm.trans ((congrArg g (bimodTensor.tmul_balanced (X := X') (Y := Y') x a
      y)).trans (hg x _))
  · exact bimodTensor.ext_k (X := X') (Y := Y') fun x y =>
      (hg x y).trans (bimodTensor.liftK_tmul (X := X') (Y := Y') f h x y).symm

end Subfactor.BimodCatB
