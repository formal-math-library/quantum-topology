/-
The map of stalks of cohomology sheaves given by a map from an inverse image.
-/
import Canon.TopologicalTheories.SkeinFloer.CochainSheaf
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Pullback on stalks of cohomology sheaves

A map `Φ : j⁻¹ C ⟶ C'` of complexes of sheaves carries the stalk of `Hⁿ C` at `j x` to that of
`Hⁿ C'` at `x`: pull the germ back and apply `Hⁿ Φ`.

## Main definitions

* `FarTopology.SkeinFloer.stalkHomologyMap`: this map.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [Field k] {P P' : TopCat.{0}} {j : P' ⟶ P}
  {C : CochainComplex (P.Sheaf (ModuleCat.{0} k)) ℤ}
  {C' : CochainComplex (P'.Sheaf (ModuleCat.{0} k)) ℤ}

/-- The map on stalks of `n`-th cohomology sheaves given by a map from an inverse image. -/
def stalkHomologyMap
    (Φ : ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex _).obj C ⟶ C')
    (x : P') (n : ℤ) :
    (moduleStalk k (j x)).obj (C.homology n) ⟶ (moduleStalk k x).obj (C'.homology n) :=
  pullbackStalkHom j (C.homology n) x ≫ (moduleStalk k x).map
    (((C.sc n).mapHomologyIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)).inv ≫
      HomologicalComplex.homologyMap Φ n)

end FarTopology.SkeinFloer

end
