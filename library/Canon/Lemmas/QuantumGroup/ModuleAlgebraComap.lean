/-
Module algebras pulled back along homomorphisms of bialgebras.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Pulling back module algebras

* `Bialgebra.ModuleAlgebra.comap M f`: the module algebra `M` over `K`, as one over `H` through a
  homomorphism `f : H → K` of bialgebras.
-/

open TensorProduct

namespace Bialgebra.ModuleAlgebra

variable {R H K A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring K]
  [Bialgebra R K] [Semiring A] [Algebra R A]

/-- A module algebra over `K` is one over `H`, through a homomorphism `f : H → K` of bialgebras. -/
def comap (M : ModuleAlgebra R K A) (f : H →ₐc[R] K) : ModuleAlgebra R H A where
  act := M.act.comp (f : H →ₐ[R] K)
  act_mul h a b := by
    refine (M.act_mul (f h) a b).trans ?_
    rw [← CoalgHomClass.map_comp_comul_apply]
    generalize Coalgebra.comul (R := R) h = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  act_one h := by
    refine (M.act_one (f h)).trans ?_
    rw [CoalgHomClass.counit_comp_apply]

@[simp]
theorem comap_act (M : ModuleAlgebra R K A) (f : H →ₐc[R] K) (h : H) :
    (M.comap f).act h = M.act (f h) :=
  rfl

end Bialgebra.ModuleAlgebra
