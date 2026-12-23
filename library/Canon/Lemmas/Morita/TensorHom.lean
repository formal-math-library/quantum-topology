/-
Maps of bimodules out of a relative tensor product.
-/
import Canon.Morita.RelativeTensor

/-!
# Maps of bimodules out of a relative tensor product

A `k`-linear map out of `X ⊗_B Y` is a map of bimodules as soon as it commutes with the two
actions on the pure tensors.
-/

universe u

open MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {A B C : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] {X Y P : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
  [Module k Y] [AddCommGroup P] [Module k P]

/-- A `k`-linear map out of `X ⊗_B Y` that commutes with the two actions on the pure tensors is
a map of bimodules. -/
theorem Tensor.isHom_of_tmul {s : Bimodule k A B X} {t : Bimodule k B C Y} {u : Bimodule k A C P}
    {f : Tensor s t →ₗ[k] P}
    (hl : ∀ a x y, f (tmul s t (s.lsmul a x) y) = u.lsmul a (f (tmul s t x y)))
    (hr : ∀ c x y, f (tmul s t x (t.rsmul c y)) = u.rsmul c (f (tmul s t x y))) :
    IsHom (s.tensor t) u f := by
  refine ⟨fun a z => ?_, fun c z => ?_⟩
  · induction z using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => exact hl a x y
    | add z w hz hw => simp only [map_add, hz, hw]
  · induction z using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => exact hr c x y
    | add z w hz hw => simp only [map_add, hz, hw]

end Bimodule

end Morita
