/-
The monopoles of a datum have spinors which do not vanish identically.
-/
import Canon.Lemmas.SeibergWitten.GaugeGroup.SmoothConjugation
import Canon.Lemmas.SeibergWitten.Generic.Orbits
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedChamber
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData

/-!
# The monopoles of a datum are irreducible

With ends a monopole differs by a square integrable configuration from the reference, whose
spinor is a constant other than zero on the ends, and the ends have infinite volume.  Without
ends the perturbations are off the wall.  So in neither case does the spinor vanish identically.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_spinor_ne_zero`: the theorem.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- **The spinor of a monopole does not vanish identically.** -/
theorem exists_spinor_ne_zero {u : P.Field} {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : IsEndField d.isFrame d.endField u)
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f) : ∃ x, (f x).1 ≠ 0 := by
  by_contra! h
  rcases eq_or_ne P.numEnds 0 with hP | hP
  · have := P.compactSpace_of_numEnds_eq_zero hP
    obtain ⟨c, hc⟩ := exists_configuration_of_contMDiff d.isFrame hf.contMDiff
    refine not_spinor_eq_zero_of_mem_restrictedPerturbations
      (d.form_mem_restrictedPerturbations hP hu 0) (c := c) ?_ ?_
    · filter_upwards [hc] with x hx
      rw [hx]
      exact hf.equation x
    · filter_upwards [hc] with x hx
      rw [hx]
      exact h x
  · -- on the ends the distance to the reference is bounded below
    have := isLocallyFiniteMeasure_frameVolume d.isFrame
    have hs : 0 < 2 * Real.sqrt d.strength := by linarith [Real.sqrt_pos.2 d.strength_pos]
    set c : ℝ≥0∞ := ENNReal.ofReal (2 * Real.sqrt d.strength)
    have hsub : {x | 0 < d.exhaustion x} ⊆ {x | c ≤ ‖f x - d.reference x‖ₑ} := fun x hx => by
      rw [mem_ofPred_eq, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (norm_fst_le _))
      rw [Prod.fst_sub, h x, d.reference_spinor x hx, zero_sub, norm_neg, Quaternion.norm_coe,
        Real.norm_eq_abs, abs_of_pos hs]
    have hfin : frameVolume d.frame {x | 0 < d.exhaustion x} ≠ ⊤ := ne_top_of_le_ne_top
      (hf.memLp_sub.meas_ge_lt_top'_enorm two_ne_zero ENNReal.ofNat_ne_top
        (ENNReal.ofReal_pos.2 hs).ne' fun h => absurd h ENNReal.ofReal_ne_top).ne (measure_mono hsub)
    have hlow : frameVolume d.frame {x | d.exhaustion x ≤ 0} ≠ ⊤ :=
      (d.isCompact_le 0).measure_lt_top.ne
    refine ENNReal.add_ne_top.2 ⟨hlow, hfin⟩ (top_le_iff.1 ?_)
    rw [← d.frameVolume_univ hP]
    exact (measure_mono fun x _ => le_or_gt (d.exhaustion x) 0).trans (measure_union_le _ _)

end SeibergWitten.TorsionSide.TorusManifold.PreData
