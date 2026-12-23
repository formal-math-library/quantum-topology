import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.Stalks

/-!
# Constant sheaves of modules on a topological space

The constant sheaf with value `V` restricts to a constant sheaf on every open set, and its stalk
at every point is `V`. These are the two facts needed to exhibit the constant sheaf as a locally
constant sheaf with known stalks.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace TopCat

variable {k : Type u} [Ring k]

/-- The restriction of the constant sheaf with value `V` to an open set `U` is constant:
restriction along an open embedding commutes with sheafification. -/
theorem isConstant_sheafRestrict_constantSheaf {X : TopCat.{u}} (U : Opens X)
    (V : ModuleCat.{u} k) :
    (U.sheafRestrict.obj ((constantSheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} k)).obj V)).IsConstant (Opens.grothendieckTopology U) := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := H.functor_isContinuous
  have : H.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology X) := by
    rw [H.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := X)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((H.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} k)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology X)).app
        ((Functor.const _).obj V)).symm

attribute [local instance] IsFiltered.isConnected in
/-- The stalk of the constant sheaf with value `V` at any point is `V`: sheafification does not
change stalks, and the colimit of a constant diagram over the connected category of open
neighbourhoods is its value. -/
def constantSheafStalkIso (Y : TopCat.{u}) (V : ModuleCat.{u} k) (y : Y) :
    Presheaf.stalk (X := Y)
      ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k)).obj V).obj y ≅ V := by
  let P : Y.Presheaf (ModuleCat.{u} k) := (Functor.const _).obj V
  have := Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{u} k) P
  exact (asIso ((Presheaf.stalkFunctor (ModuleCat.{u} k) y).map
    (toSheafify (Opens.grothendieckTopology Y) P))).symm ≪≫
      colimit.isoColimitCocone ⟨constCocone _ V, isColimitConstCocone _ V⟩

/-- The stalk at any point of the constant sheaf with a non-zero value has a non-zero element. -/
theorem exists_ne_zero_constantSheaf_stalk (Y : TopCat.{u}) (V : ModuleCat.{u} k) [Nontrivial V]
    (y : Y) :
    ∃ x : (Presheaf.stalk (X := Y)
      ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k)).obj V).obj y :
        ModuleCat.{u} k), x ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let e := (constantSheafStalkIso Y V y).toLinearEquiv
  exact ⟨e.symm v, fun h => hv (by simpa using congrArg e h)⟩

end TopCat
