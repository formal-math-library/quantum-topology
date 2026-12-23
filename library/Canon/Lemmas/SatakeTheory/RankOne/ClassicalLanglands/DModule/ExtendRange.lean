import Canon.Lemmas.ClassicalLanglands.DModule.OpenRestriction
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Extending a submodule on an open subset

For sheaves of modules `K`, `M` on a space and a monomorphism `s` from `K` to `M` over an open
subset `W`, the sections of `M` whose restriction to `W` lies in the range of `s` form a subsheaf
of modules: the largest one that agrees with `s` on `W`.
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace SatakeTheory.RankOne.SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {K M : SheafOfModules.{u} R} {W : Opens X} (s : K.over W ⟶ M.over W)

/-- The component on an open inside `W` of a map over `W`. -/
def overApp {V : Opens X} (hV : V ≤ W) (x : K.val.obj (op V)) : M.val.obj (op V) :=
  s.val.app (op (Over.mk (homOfLE hV))) x

theorem overApp_add {V : Opens X} (hV : V ≤ W) (x y : K.val.obj (op V)) :
    overApp s hV (x + y) = overApp s hV x + overApp s hV y :=
  map_add (s.val.app (op (Over.mk (homOfLE hV)))).hom x y

theorem overApp_smul {V : Opens X} (hV : V ≤ W) (r : R.obj.obj (op V)) (x : K.val.obj (op V)) :
    overApp s hV (r • x) = r • overApp s hV x := by
  exact (s.val.app (op (Over.mk (homOfLE hV)))).hom.map_smul r x

/-- The components of a map over `W` commute with restriction. -/
theorem overApp_map {V V' : Opens X} (hV : V ≤ W) (hV' : V' ≤ W) (h : V' ≤ V)
    (x : K.val.obj (op V)) :
    M.val.map (homOfLE h).op (overApp s hV x) = overApp s hV' (K.val.map (homOfLE h).op x) :=
  (PresheafOfModules.naturality_apply s.val
    (Over.homMk (U := Over.mk (homOfLE hV')) (V := Over.mk (homOfLE hV)) (homOfLE h)).op x).symm

/-- The sheaf of abelian groups underlying a sheaf of modules. -/
def abSheaf (N : SheafOfModules.{u} R) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨N.val.presheaf, N.isSheaf⟩

end SatakeTheory.RankOne.SheafOfModules
