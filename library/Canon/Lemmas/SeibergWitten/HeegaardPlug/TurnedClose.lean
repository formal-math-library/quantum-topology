/-
Homotopic directions of the spinors give complexes of the same levels.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LogShift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingClose
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedComplexes

/-!
# Homotopic directions and levels

The spin-c structure of the monopole equations of an exact field is given by a field of directions.
If the directions are turned by a map to the unit quaternions which is homotopic to a constant map,
then the levels of the complexes agree, up to factors near one.

## Main result

* `SeibergWitten.HeegaardPlug.IsFieldPath.areLogClose_of_isUnitHomotopic`
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {F : ExactField o} {P P' : DataPath Y} {h : Y → ℍ[ℝ]}
  {b b' : ℝ}

/-- The complexes of one exact field have the same levels, up to factors near one. -/
private theorem IsFieldPath.areLogClose_self (hF : F.HasMildZeros) (hP : IsFieldPath P F)
    (hb : F.IsZeroEnergy P.direction b) {N : ℕ} (hN : (P.datum 0).HasDegreePeriod N)
    (hN0 : (P.datum 0).HasDegreePeriod 0 → N = 0) :
    LevelComplex.AreLogClose (reebComplexes P N b) (reebComplexes P N b) 0 0 := by
  simpa using hF.isGrowing.areLogClose hP hP rfl hb hb hN hN0

/-- **Homotopic directions** give complexes of the same levels, up to factors near one. -/
theorem IsFieldPath.areLogClose_of_isUnitHomotopic (hF : F.HasMildZeros) (hP : IsFieldPath P F)
    (hP' : IsFieldPath P' F) (hh : IsUnitHomotopic h)
    (hd : ∀ y, imQ (P'.direction y) = star (h y) * imQ (P.direction y) * h y)
    (hb : F.IsZeroEnergy P.direction b) (hb' : F.IsZeroEnergy P'.direction b') {N : ℕ}
    (hN : (P.datum 0).HasDegreePeriod N) (hN0 : (P.datum 0).HasDegreePeriod 0 → N = 0) :
    LevelComplex.AreLogClose (reebComplexes P N b) (reebComplexes P' N b') 0 0 := by
  have hd' (y : Y) :
      imQ (P.direction y) = star (star (h y)) * imQ (P'.direction y) * star (h y) := by
    have h1 : h y * star (h y) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hh.norm_eq, one_mul,
        Quaternion.coe_one]
    rw [hd, star_star, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
  exact (hP.areLogClose_self hF hb hN hN0).of_withLevel_mem
    (hP'.areLogClose_self hF hb' (hasPeriod_of_conjugate hh.contMDiff hh.norm_eq hd hN)
      fun h0 => hN0 (hasPeriod_of_conjugate hh.star.contMDiff hh.star.norm_eq hd' h0))
    (fun r => P.opposite.monotone_complexes _ _ _ _ _ r)
    (fun r => P'.opposite.monotone_complexes _ _ _ _ _ r)
    fun η hη => hP.eventually_exists_withLevel hF hP' hh hd hb hb' N hη

end SeibergWitten.HeegaardPlug
