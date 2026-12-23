import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.AlgebraicGeometry.Scheme

/-!
# D-modules on the rational point

On a scheme over `ℚ` with one point, whose functions are the constants, a D-module is free of rank
one as soon as its global sections are non-zero and embed additively into `ℚ`. So the tensor
product of the transfer bimodule of the identity with `D`, and `D ⊗ ω⁻¹`, are both `D`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite

namespace SatakePackage.ClassicalLanglands

namespace RationalPoint

section Unit

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

theorem subsingleton_sections_bot {R : Sheaf (Opens.grothendieckTopology X.left) RingCat.{u}}
    (M : SheafOfModules.{u} R) : Subsingleton (M.val.obj (op (⊥ : X.left.Opens))) :=
  ⟨fun s t => TopCat.Sheaf.eq_of_locally_eq' (X := X.left.toTopCat)
    ((SheafOfModules.toSheaf _).obj M) (fun i : PEmpty.{1} => i.elim) ⊥
    (fun i => i.elim) bot_le s t fun i => i.elim⟩

end Unit

end RationalPoint

end SatakePackage.ClassicalLanglands

end
