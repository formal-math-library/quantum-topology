/-
Complexes with levels modulo two.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Coefficients
import Canon.Lemmas.MonopoleFloer.ModTwo.UniversalCoefficients

/-!
# Complexes with levels modulo two

## Main results

* `MonopoleFloer.LevelComplex.map_castRingHom`: nothing changes over the integers.
* `MonopoleFloer.LevelComplex.nonempty_totalHomology_map_castRingHom`: universal coefficients.
-/

open Finsupp

namespace MonopoleFloer.LevelComplex

variable {N : ℕ}

theorem map_id {R : Type*} [CommRing R] (K : LevelComplex N R) : K.map (RingHom.id R) = K := by
  have h (F : Module.End R (K.Generator →₀ R)) : mapEntries (RingHom.id R) F = F :=
    lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y => by simp [mapEntries_single]
  cases K
  simp only [map] at h ⊢
  congr
  · exact h _
  · exact h _

theorem map_castRingHom (K : LevelComplex N ℤ) : K.map (Int.castRingHom ℤ) = K :=
  RingHom.ext_int (Int.castRingHom ℤ) (RingHom.id ℤ) ▸ K.map_id

/-- **Universal coefficients modulo two.** -/
theorem nonempty_totalHomology_map_castRingHom (K : LevelComplex N ℤ) :
    Nonempty ((K.map (Int.castRingHom (ZMod 2))).totalHomology ≃+ ModTwo K.totalHomology) := by
  refine nonempty_addEquiv_modTwo (C := K.Generator →₀ ℤ) (D := K.Generator →₀ ZMod 2)
    (r := mapRange.addMonoidHom (Int.castRingHom (ZMod 2)).toAddMonoidHom) (fun v => ?_)
    (fun v hv => ?_) (fun v hv => ?_) K.differential_differential fun v =>
      (mapEntries_mapRange (Int.castRingHom (ZMod 2)) K.differential v).symm
  · exact mapRange_surjective _ (map_zero _) ZMod.intCast_surjective v
  · refine ⟨v.mapRange (· / 2) (Int.zero_ediv 2), Finsupp.ext fun x => ?_⟩
    have h1 : (v x : ZMod 2) = 0 := DFunLike.congr_fun hv x
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h1
    rw [Finsupp.smul_apply, mapRange_apply, nsmul_eq_mul]
    exact Int.mul_ediv_cancel' h2
  · ext x
    have h1 := DFunLike.congr_fun hv x
    simpa using h1

end MonopoleFloer.LevelComplex
