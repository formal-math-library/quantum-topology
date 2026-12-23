/-
The levels of the complexes of a turned field.
-/
import Canon.Lemmas.MonopoleFloer.Conjugate.Complex
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnShift

/-!
# The levels of a turned field

The field of the spin-c structure is turned by a map to the unit quaternions which is homotopic to a
constant map.  Then the complexes stay the same.  Their levels change by a constant, up to the small
changes of the perturbation.

## Main result

* `SeibergWitten.VortexSurface.exists_withLevel_mem_complexes`
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P P' : DataPath Y}
  {h : Y → ℍ[ℝ]}

/-- **The complexes of a turned field** are the old ones, up to a small change of the levels. -/
theorem exists_withLevel_mem_complexes (hf : P'.frame = P.frame) (hp : P'.form = P.form)
    (hh : IsUnitHomotopic h)
    (hd : ∀ y, imQ (P'.direction y) = star (h y) * imQ (P.direction y) * h y) (κ c t : ℝ) (m : ℤ)
    (N : ℕ) : ∃ C ≥ 0, ∀ δ > 0,
      ∀ K ∈ (P'.datum t).complexes κ (c - κ * turnShift P P' h t) m N ℤ δ,
        ∃ s, |s| ≤ C * δ ∧ K.withLevel (· + s) ∈ (P.datum t).complexes κ c m N ℤ δ := by
  obtain ⟨f', h1, h2, n', h3, h4, l', h5, h6⟩ := P'
  obtain rfl : f' = P.frame := hf
  obtain rfl : l' = P.form := hp
  let P' : DataPath Y := ⟨P.frame, h1, h2, n', h3, h4, P.form, h5, h6⟩
  have hc : AreConjugate (P.isLocalFrameOn t) h (P.datum t).field (P'.datum t).field
      (P.datum t).perturbation (P.datum t).perturbation :=
    { contMDiff_direction := contMDiff_direction (P.isLocalFrameOn t) (P.datum t).field
        (P.datum t).contMDiff_field (P.datum t).field_ne_zero
      field_ne_zero := (P.datum t).field_ne_zero
      contMDiff := hh.contMDiff
      normSq_eq_one := fun y => by
        rw [Quaternion.normSq_eq_norm_mul_self, hh.norm_eq, one_mul]
      imQ_direction := fun y => (congrArg imQ (P'.direction_datum t y)).trans
        ((imQ_inv_sqrt_smul (hh.norm_eq y) (hd y)).trans
          (congrArg (fun w => star (h y) * imQ w * h y) (P.direction_datum t y)).symm)
      perturbation := fun _ => Prod.ext rfl (funext fun y => (zero_mul (h y)).symm) }
  let x : MonopoleFloer.Field Y := conjugateField (P.isLocalFrameOn t) (P.datum t).field h 0
  have hT : turnShift P P' h t = (P'.datum t).value x 0 := by
    simp only [SliceDatum.value, Int.cast_zero, mul_zero, add_zero]
    rfl
  rw [show turnShift P _ h t = _ from hT]
  exact SliceDatum.exists_withLevel_mem_complexes (D := P.datum t) (P'.datum t).contMDiff_field
    (P'.datum t).field_ne_zero (P'.datum t).gaugeField_mem (P'.datum t).isTame hc hh hh.star κ c m
    N ℤ

end SeibergWitten.VortexSurface
