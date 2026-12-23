import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.LocalFrame.ModuleLocalization

/-!
# Direct images of holonomic D-modules in charts

Let `U` be an affine open with coordinates and `V ≤ U` a quasi-compact open. If each point of `V`
lies in a basic open of `U` inside `V` on which the sections of a `D_X`-module have characteristic
variety of dimension at most `n`, then so have its sections on `V` as a module over `D_X(U)`.
Applied to `V = U ⊓ W` for a
quasi-compact open immersion `j : W → X` these are the sections of the direct image over the chart
`U`, which is hence holonomic.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace SatakeTheory.RankOne.ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Constants act on sections through the functions. -/
theorem mulOn_algebraMap (V : X.left.Opens) (a : k) :
    mulOn X V (algebraMap k Γ(X.left, V) a) = algebraMap k (differentialOperatorsOn X V) a := by
  refine Subtype.ext (funext fun W => LinearMap.ext fun s => ?_)
  change restrictSections X W.2 (algebraMap k Γ(X.left, V) a) * s = a • s
  rw [AlgHom.commutes, Algebra.smul_def]

end SatakeTheory.RankOne.ClassicalLanglands
