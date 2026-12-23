import Canon.Lemmas.MainEquivalence.Kunneth.ExchangedRoots
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExchangedFactors
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.HalfTwistedCoefficients
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.AtlasMaps

/-!
# Maps from a chart of the first factor

Maps from a sheaf on a chart of roots for the first of two lines are maps from a chart of the second
line, for the exterior product in the other order.

## Main results

* `SatakeTheory.MainEquivalence.isMapsAlong_timesRoot_exchangeLine`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry LanglandsSpectral
  LanglandsStatement LanglandsTheory
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.OneLabel (mapTimes)
open _root_.MainEquivalence.VacuumUnique (IsMapsAlong isTensorWith_pullback_unit)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {X Y W Z : ClassicalPrestack k} {L : StackLine X} {M : StackLine Y} {L₀ : StackLine W}
  {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))
  (hZ : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
    (dgPoints.algebra Z.deRham)) {x ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
  (hε : IsTensorWith x (SSet.const ε : Δ[0] ⟶ QCoh Z.deRham) (SSet.const (structureSheaf Z.deRham)))
  {ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory} {V : SSet.{u + 1}}
  {Q : V ⟶ QCoh (squareRootGerbe L₀).deRham} {c : V ⟶ QCoh (squareRootGerbe M).deRham}

include hZ hε

/-- **Maps from a chart of the first factor**, for the product in the other order. -/
theorem isMapsAlong_timesRoot_exchangeLine
    (h : IsMapsAlong (deRhamMap (prodSnd Z (squareRootGerbe M)))
      ((underlyingPullback (deRhamMap (prodFst Z (squareRootGerbe M)))).app _ ε)
      (Q ≫ underlyingPullback (deRhamMap (rootTimes φ ρ))) c) :
    IsMapsAlong (deRhamMap (prodFst (squareRootGerbe M) Z))
      ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe M) Z))).app _ ε)
      (Q ≫ underlyingPullback (deRhamMap (timesRoot (exchangeLine φ) ρ))) c := by
  let G := squareRootGerbe M
  have := quasicategory_qcoh (G.prod Z).deRham
  have h₁ := isMapsAlong_mapTimes hε (hasPushforward_of_hasCompactUnits
    (isPullback_dgPointsMap_toPoint (isIso_deRhamProdComparison Z G)) hZ) h
  exact h₁.congr (hasPushforward_of_hasCompactUnits
    (isPullback_dgPointsMap_toPoint (isIso_deRhamProdComparison G Z)).flip hZ)
      (isTensorWith_pullback_unit hε _) ((areNaturallyEquivalent_underlyingPullback_deRhamMap
        (BasedCategory.whiskerLeft (mapTimes G ρ) (exchangeRoots φ))).symm.comp_left Q)

end SatakeTheory.MainEquivalence

end
