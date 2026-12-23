/-
Pure tensors in composite 1-cells of the Morita bicategory.
-/
import Canon.Morita.Bicategory

/-!
# Pure tensors in composite 1-cells

`Morita.Alg2.pure x y`: the pure tensor `x ⊗ y` as an element of the composite 1-cell
`M ≫ N = M ⊗_B N` of the Morita bicategory, with the two 1-cells `M` and `N` read off from the
expected type.
-/

universe u

open CategoryTheory Bicategory

namespace Morita

namespace Alg2

variable {k : Type u} [CommRing k] {A B C : Alg2.{u} k}

/-- The pure tensor `x ⊗ y` in the composite 1-cell `M ≫ N = M ⊗_B N`. -/
def pure {M : A ⟶ B} {N : B ⟶ C} (x : M.carrier) (y : N.carrier) : (M ≫ N).carrier :=
  Bimodule.tmul M.str N.str x y

theorem pure_eq_tmul {M : A ⟶ B} {N : B ⟶ C} (x : M.carrier) (y : N.carrier) :
    pure x y = Bimodule.tmul M.str N.str x y :=
  rfl

end Alg2

end Morita
