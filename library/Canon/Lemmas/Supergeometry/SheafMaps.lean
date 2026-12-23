/-
Composites of smooth maps from supermanifolds to manifolds.
-/
import Canon.Supergeometry.EuclideanFieldTheory.SheafMap

/-!
# Composites of smooth maps from supermanifolds to manifolds

The maps from supermanifolds to manifolds are composed with morphisms of supermanifolds on one side
and with smooth maps of manifolds on the other.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold.SheafMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [IsManifold I ∞ X] [IsManifold J ∞ Y]
  {M N : Supermanifold.{u}}

/-- The composite with a morphism of supermanifolds. -/
def comp (u : SheafMap I X N) (f : Supermanifold.Hom M N) : SheafMap I X M where
  toContinuousMap := u.toContinuousMap.comp f.toContinuousMap
  pullback V := (f.pullback (Opens.comap u.toContinuousMap V)).toAlgHom.comp (u.pullback V)
  parity_pullback V g := ((f.pullback _).map_parity _).symm.trans
    (congrArg (f.pullback _).toAlgHom (u.parity_pullback V g))
  pullback_restrict h g := (congrArg (f.pullback _).toAlgHom (u.pullback_restrict h g)).trans
    (f.pullback_restrict _ _)

/-- The composite with a smooth map of manifolds. -/
def push (u : SheafMap J Y M) (g : C^∞⟮J, Y; I, X⟯) : SheafMap I X M where
  toContinuousMap := (⟨g, g.contMDiff.continuous⟩ : C(Y, X)).comp u.toContinuousMap
  pullback V := (u.pullback _).comp (precompFunction g V)
  parity_pullback V f := u.parity_pullback _ (precompFunction g V f)
  pullback_restrict h f := u.pullback_restrict (OrderHomClass.mono
    (Opens.comap (⟨g, g.contMDiff.continuous⟩ : C(Y, X))) h) (precompFunction g _ f)

end Supermanifold.SheafMap

end
