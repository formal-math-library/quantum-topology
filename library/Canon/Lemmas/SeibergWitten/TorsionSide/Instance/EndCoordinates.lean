/-
Coordinates of the ends of a datum from depth one on.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.End
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# The ends of a datum in coordinates

An end of a datum, read in its coordinates moved so that the half space `0 < y 2` covers where
the exhaustion exceeds one, is periodic and injective up to periods which are horizontal,
discrete, cocompact and have dense second coordinates.  So it carries the hypotheses of the decay
along an end.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.PreData.endChart`: the coordinates.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.endPeriods`: their periods.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

/-- An end in linear coordinates is smooth. -/
theorem contMDiff_endMap (P : TorusManifold) (i : Fin P.numEnds)
    (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ (P.endMap i A) :=
  ((P.isLocalDiffeomorph_torusEnd i).contMDiff.comp contMDiff_torusCover).comp A.contDiff.contMDiff

namespace PreData

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- An end in its coordinates, from depth one on. -/
def endChart (i : Fin P.numEnds) (y : Fin 3 → ℝ) : P.carrier :=
  P.endMap i (d.endCoord i) (y + Pi.single 2 1)

/-- The periods of the coordinates of an end. -/
def endPeriods (i : Fin P.numEnds) : Set (Fin 3 → ℝ) :=
  (d.endCoord i).symm '' (torusPeriods : Set (Fin 3 → ℝ))

variable (i : Fin P.numEnds)

theorem endCoord_symm_two (y : Fin 3 → ℝ) : (d.endCoord i).symm y 2 = y 2 := by
  conv_rhs => rw [← (d.endCoord i).apply_symm_apply y]
  rw [d.endCoord_two]

theorem endPeriods_two {l : Fin 3 → ℝ} (hl : l ∈ d.endPeriods i) : l 2 = 0 := by
  obtain ⟨m, hm, rfl⟩ := hl
  obtain ⟨k, rfl⟩ := mem_torusPeriods.1 hm
  rw [endCoord_symm_two]
  simp

theorem contMDiff_endChart : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ (d.endChart i) :=
  (contMDiff_endMap P i _).comp (contDiff_id.add contDiff_const).contMDiff

theorem exhaustion_endChart {y : Fin 3 → ℝ} (hy : 0 < y 2) :
    d.exhaustion (d.endChart i y) = y 2 + 1 := by
  rw [endChart, d.exhaustion_endMap i (by simp; linarith)]
  simp

theorem mapsTo_endChart :
    MapsTo (d.endChart i) {y | 0 < y 2} {x | 1 < d.exhaustion x} := fun y hy => by
  show 1 < d.exhaustion (d.endChart i y)
  rw [d.exhaustion_endChart i hy]
  linarith [show 0 < y 2 from hy]

/-- Its coordinate fields are the turned fields. -/
theorem mfderiv_endChart {y : Fin 3 → ℝ} (hy : 0 < y 2) (k : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (d.endChart i) y (Pi.single k 1) =
      flatField d.isFrame d.endField k (d.endChart i y) := by
  have ht : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun z : Fin 3 → ℝ => z + Pi.single 2 1) y
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id y).add_const _)
  rw [show d.endChart i = P.endMap i (d.endCoord i) ∘ fun z => z + Pi.single 2 1 from rfl,
    mfderiv_comp y ((contMDiff_endMap P i _).mdifferentiableAt (by simp)) ht.mdifferentiableAt,
    ht.mfderiv]
  exact d.mfderiv_endMap i _ (by simp; linarith) k

theorem endChart_add {l : Fin 3 → ℝ} (hl : l ∈ d.endPeriods i) (y : Fin 3 → ℝ) :
    d.endChart i (y + l) = d.endChart i y := by
  obtain ⟨m, hm, rfl⟩ := hl
  simp only [endChart, endMap, add_right_comm y, map_add, ContinuousLinearEquiv.apply_symm_apply]
  exact (P.isTorusCollar_endCollar i (|(d.endCoord i y + d.endCoord i (Pi.single 2 1)) 2| + 1))
    |>.apply_add hm (mem_slab.2 (lt_add_one _))

/-- The coordinates of a point are unique up to periods. -/
theorem sub_mem_endPeriods {y z : Fin 3 → ℝ} (h : d.endChart i y = d.endChart i z) :
    z - y ∈ d.endPeriods i := by
  set p := d.endCoord i (y + Pi.single 2 1)
  set q := d.endCoord i (z + Pi.single 2 1)
  refine ⟨q - p, ((P.isTorusCollar_endCollar i (|p 2| + |q 2| + 1)).eq_iff p
    (mem_slab.2 (by linarith [abs_nonneg (q 2)])) q
    (mem_slab.2 (by linarith [abs_nonneg (p 2)]))).1 h, ?_⟩
  simp [p, q]

/-- The coordinates cover where the exhaustion exceeds one. -/
theorem exists_endChart_eq {x : P.carrier} (hx : 1 < d.exhaustion x) :
    ∃ i y, 0 < y 2 ∧ d.endChart i y = x := by
  obtain ⟨j, y, hy, rfl⟩ := d.exists_endMap_eq (zero_lt_one.trans hx)
  rw [d.exhaustion_endMap j hy] at hx
  exact ⟨j, y - Pi.single 2 1, by simp; linarith, by simp [endChart]⟩

theorem single_mem_endPeriods {k : Fin 3} (hk : k ≠ 2) :
    (d.endCoord i).symm (Pi.single k 1) ∈ d.endPeriods i := by
  refine ⟨_, mem_torusPeriods.2 ⟨![if k = 0 then 1 else 0, if k = 1 then 1 else 0], ?_⟩, rfl⟩
  funext j
  fin_cases k <;> fin_cases j <;> simp at hk ⊢

theorem add_int_mem_endPeriods (k : ℤ × ℤ) :
    (d.endCoord i).symm ![(k.1 : ℝ), k.2, 0] ∈ d.endPeriods i := by
  refine ⟨_, mem_torusPeriods.2 ⟨![k.1, k.2], ?_⟩, rfl⟩
  funext j
  fin_cases j <;> simp

theorem dense_endPeriods : Dense ((fun l : Fin 3 → ℝ => l 1) '' d.endPeriods i) := by
  refine (d.dense_periods i).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨_, d.add_int_mem_endPeriods i k, rfl⟩

/-- The periods have a bounded fundamental domain. -/
theorem exists_box_endPeriods : ∃ R : ℝ, ∀ x : Fin 3 → ℝ, ∃ l ∈ d.endPeriods i,
    |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R := by
  obtain ⟨R, hR⟩ := (P.isTorusCollar_endCollar i 1).exists_box
  set S : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := ((d.endCoord i).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)
  refine ⟨‖S‖ * max R 0, fun x => ?_⟩
  set z := d.endCoord i (x - x 2 • Pi.single 2 1)
  obtain ⟨m, hm, h0, h1⟩ := hR z
  have hz : (z + m) 2 = 0 := by
    obtain ⟨k, rfl⟩ := mem_torusPeriods.1 hm
    simp [z, d.endCoord_two]
  have hn : ‖z + m‖ ≤ max R 0 := (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun j => by
    rw [Real.norm_eq_abs]
    fin_cases j
    · exact h0.trans (le_max_left _ _)
    · exact h1.trans (le_max_left _ _)
    · simp [hz]
  have hS : ∀ j : Fin 3, j ≠ 2 →
      |(x + (d.endCoord i).symm m) j| ≤ ‖S‖ * max R 0 := fun j hj => by
    have hj' : (x + (d.endCoord i).symm m) j = S (z + m) j := by
      simp [S, z, hj]
    rw [hj', ← Real.norm_eq_abs]
    exact ((norm_le_pi_norm _ j).trans (S.le_opNorm _)).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  exact ⟨_, ⟨m, hm, rfl⟩, hS 0 (by decide), hS 1 (by decide)⟩

/-- Points of the coordinates with one image are equal or not close. -/
theorem exists_nat_endChart : ∃ N : ℕ, ∀ y z : Fin 3 → ℝ, d.endChart i y = d.endChart i z →
    |(z - y) 0| * N ≤ 1 → |(z - y) 1| * N ≤ 1 → z = y := by
  set S : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := (d.endCoord i : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)
  obtain ⟨N, hN⟩ := exists_nat_horizontal (fun l => d.endPeriods_two i) (ρ := 1 / (‖S‖ + 1))
    (by positivity) fun l hl hlt => by
      obtain ⟨m, hm, rfl⟩ := hl
      obtain ⟨k, rfl⟩ := mem_torusPeriods.1 hm
      set v : Fin 3 → ℝ := (k 0 : ℝ) • Pi.single 0 1 + (k 1 : ℝ) • Pi.single 1 1
      have hv : ‖v‖ < 1 := by
        have h := S.le_opNorm ((d.endCoord i).symm v)
        simp only [S, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h
        rw [lt_div_iff₀ (by positivity)] at hlt
        linarith [norm_nonneg ((d.endCoord i).symm v)]
      have hk : ∀ j : Fin 2, k j = 0 := fun j => Int.abs_lt_one_iff.1 <| by
        refine (Int.cast_lt (R := ℝ)).1 (lt_of_le_of_lt ?_ ((Int.cast_one (R := ℝ)).symm ▸ hv))
        fin_cases j
        · simpa [v] using norm_le_pi_norm v 0
        · simpa [v] using norm_le_pi_norm v 1
      simp [v, hk]
  exact ⟨N, fun y z h h0 h1 => sub_eq_zero.1 (hN _ (d.sub_mem_endPeriods i h) h0 h1)⟩

end PreData

end SeibergWitten.TorsionSide.TorusManifold
