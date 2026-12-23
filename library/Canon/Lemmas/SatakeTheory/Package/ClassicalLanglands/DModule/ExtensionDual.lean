import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Tactic.Module
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Quotients of `j_! L` on the boundary

Assume duality concentrated in degree zero and faithful on holonomic modules. If the dual of a
holonomic module `A` has sections determined on an open `W`, as for `A = j_! L = D j_* D L`, then
every quotient of `A` vanishing on `W` is zero.

## Main results

* `DerivedCategory.singleFunctor_map_eq_zero_of_natTrans`
-/

noncomputable section

universe w v u

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

namespace SatakePackage.DerivedCategory

open _root_.DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- If a functor on the derived category comes with a natural map from the identity to its square
that is invertible on a module, it kills no non-zero map out of that module. -/
theorem singleFunctor_map_eq_zero_of_natTrans {S : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C}
    [S.PreservesZeroMorphisms] (ε : 𝟭 _ ⟶ S.rightOp ⋙ S) {M N : C} (g : M ⟶ N)
    [IsIso (ε.app ((singleFunctor C 0).obj N))]
    (h : S.map ((singleFunctor C 0).map g).op = 0) : g = 0 := by
  refine (singleFunctor C 0).map_injective ?_
  have hn := ε.naturality ((singleFunctor C 0).map g)
  rw [Functor.comp_map, Functor.rightOp_map, h, op_zero, S.map_zero, comp_zero, Functor.id_map]
    at hn
  rw [Functor.map_zero, ← cancel_mono (ε.app ((singleFunctor C 0).obj N)), hn, zero_comp]

end SatakePackage.DerivedCategory

end
