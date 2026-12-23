/-
The two corner arcs of the half-plane without the origin, one at each of its two punctures.
-/
import Canon.Lemmas.Skein.BigonCornerCharts
import Canon.Lemmas.Skein.CornerDiagram

/-!
# The two corners of the bigon

The half-plane without the origin is a bigon: its boundary punctures are the origin and the point
at infinity.  The coordinatewise arctangent is a chart at the origin and the inversion one at
infinity, and the sectors they cut off are disjoint, one lying inside and the other outside the
unit circle.

## Main definitions and statements

* `Skein.BigonCorners.disjoint_chart`, `Skein.BigonCorners.injective_leavingEdge`,
  `Skein.BigonCorners.leavingEdge_eq`, `Skein.BigonCorners.iUnion_leavingEdge`.
* `Skein.BigonCorners.tangle ε`: the two arcs with the state `ε` at the four ends;
  `Skein.BigonCorners.edgeWeight_tangle`, `Skein.BigonCorners.stateSum_tangle`: its value under
  the linear form that kills the bad arcs, and its total state sum.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.BigonCorners

open PuncturedHalfPlane

/-- The two sectors are disjoint. -/
theorem disjoint_chart : Pairwise fun i j : Fin 2 =>
    Disjoint (chart i '' cornerSector) (chart j '' cornerSector) :=
  disjoint_chart_sector

/-- The edge leaving one of the two punctures arrives at the other. -/
theorem leavingEdge_eq (j : Fin 2) :
    leavingEdge (𝓡∂ 2) (chart j) = arrivingEdge (𝓡∂ 2) (chart (finRotate 2 j)) :=
  edgeAfter_eq j

/-- The two edges that leave the two punctures are different. -/
theorem injective_leavingEdge : Function.Injective fun j => leavingEdge (𝓡∂ 2) (chart j) :=
  injective_edgeAfter

/-- The two edges make up the whole boundary. -/
theorem iUnion_leavingEdge :
    ⋃ j, leavingEdge (𝓡∂ 2) (chart j) = (𝓡∂ 2).boundary puncturedHalfPlane :=
  iUnion_edgeAfter

/-- The two corner arcs at the standard heights, with the state `ε` at the four ends. -/
def tangle (ε : ℤˣ) : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) ℤˣ :=
  diagramTangle (isTangleParam_diagramBand (f := fun _ => id) isOrientedCorner_chart
    disjoint_chart injective_leavingEdge leavingEdge_eq
    (fun _ => ⟨contDiff_id, fun h => by simp⟩) (fun _ => by norm_num)) ε

/-- The middle of an end of one of the two bands. -/
theorem diagramBand_zero (j : Fin 2) :
    diagramBand chart (fun _ => id) j (0, 0) = (chart j ⟨!₂[0, -1], by simp⟩, 0) ∧
      diagramBand chart (fun _ => id) j (1, 0) = (chart j ⟨!₂[0, 1], by simp⟩, 1) := by
  simp [diagramBand, verticalBand, arch_zero_eq_start, arch_one_eq_stop]

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The linear form that kills the bad arcs has the value `1` on the two corner arcs.**  Both
arcs join ends with different gauged labels, and one encloses the other in the gauged order. -/
theorem edgeWeight_tangle (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (ε : ℤˣ) :
    edgeWeight (-1) h3 hr (StatedSkein.mk _ R r (tangle ε)) = 1 := by
  obtain ⟨h1, h2, h4, h5⟩ := chart_val_one
  have ha := Real.arctan_pos.2 one_pos
  have hb := Real.arctan_lt_pi_div_two 1
  have hπ := Real.pi_le_four
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := And.intro (diagramBand_zero 0) (diagramBand_zero 1)
  let G := PuncturedHalfPlane.gauge (-1)
  have s00 : G.sign (chart 0 ⟨!₂[0, -1], by simp⟩) = -1 :=
    gauge_sign_of_pos _ (by rw [h1]; exact one_pos)
  have s01 : G.sign (chart 0 ⟨!₂[0, 1], by simp⟩) = 1 :=
    gauge_sign_of_neg _ (by rw [h2]; norm_num)
  have s10 : G.sign (chart 1 ⟨!₂[0, -1], by simp⟩) = 1 :=
    gauge_sign_of_neg _ (by rw [h4]; linarith)
  have s11 : G.sign (chart 1 ⟨!₂[0, 1], by simp⟩) = -1 :=
    gauge_sign_of_pos _ (by rw [h5]; exact ha)
  have g00 : G.height (chart 0 ⟨!₂[0, -1], by simp⟩, 0) = 2 := by
    simp [G, PuncturedHalfPlane.gauge, -Real.arctan_one, h1]
  have g01 : G.height (chart 0 ⟨!₂[0, 1], by simp⟩, 1) = -2 + Real.arctan 1 := by
    simp [G, PuncturedHalfPlane.gauge, -Real.arctan_one, h2]
  have g10 : G.height (chart 1 ⟨!₂[0, -1], by simp⟩, 0) = -2 := by
    simp [G, PuncturedHalfPlane.gauge, -Real.arctan_one, h4, abs_of_pos ha]
  have g11 : G.height (chart 1 ⟨!₂[0, 1], by simp⟩, 1) = 2 + Real.arctan 1 := by
    simp [G, PuncturedHalfPlane.gauge, -Real.arctan_one, h5, abs_of_pos ha]
  rw [edgeWeight, StatedSkein.gaugedEndWeightFunctional_mk,
    (tangle ε).gaugedEndWeight_eq G (signRoot r) _
      (isTangleParam_diagramBand (f := fun _ => id) isOrientedCorner_chart disjoint_chart
        injective_leavingEdge leavingEdge_eq (fun _ => ⟨contDiff_id, fun h => by simp⟩)
        (fun _ => by norm_num)) rfl (σ := fun _ _ => ε) rfl,
    EndGauge.paramWeight, EndGauge.endFactor, Fintype.prod_prod_type, Fin.prod_univ_two,
    Fintype.prod_bool, Fintype.prod_bool,
    EndWeight.weight_succ _ _ _ (by
      rintro ⟨i, b⟩
      fin_cases i
      cases b <;>
        simp only [EndGauge.endHeight, endParam, cond_true, cond_false, Fin.succ_zero_eq_one,
          Fin.zero_eta, a0, a1, b0, b1, g00, g01, g10, g11] <;>
        rw [uIcc_of_ge (by linarith), mem_Icc] <;> intro h <;> linarith [h.1, h.2]),
    EndWeight.weight_succ _ _ _ (fun e => e.1.elim0), EndWeight.weight_zero]
  simp only [EndGauge.endHeight, EndGauge.endLabel, endParam, cond_true, cond_false,
    Fin.succ_zero_eq_one, a0, a1, b0, b1, s00, s01, s10, s11, g00, g01, g10, g11]
  rw [sign_neg (by linarith : -2 + Real.arctan 1 - 2 < 0),
    sign_pos (by linarith : 0 < 2 + Real.arctan 1 - -2)]
  have hu : (r : R) * ((r⁻¹ : Rˣ) : R) = 1 := Units.mul_inv r
  have he : ((ε : ℤ) : R) * ((ε : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  simp only [signRoot_one, signRoot_neg_one, SignType.coe_one, SignType.coe_neg_one,
    Int.cast_one, Int.cast_neg, Units.val_neg, one_mul, mul_one,
    neg_mul]
  linear_combination (4 * (r : R) * ((r⁻¹ : Rˣ) : R) + 4) * ((ε : ℤ) : R) * ((ε : ℤ) : R) * hu +
    4 * he + h3

/-- **The total state sum of the two corner arcs is `4 ε`.** -/
theorem stateSum_tangle (ε : ℤˣ) :
    (tangle ε).stateSum ((𝓡∂ 2).boundary puncturedHalfPlane) = 4 * ((ε : ℤˣ) : ℤ) := by
  rw [(tangle ε).stateSum_eq (isTangleParam_diagramBand (f := fun _ => id) isOrientedCorner_chart
    disjoint_chart injective_leavingEdge leavingEdge_eq (fun _ => ⟨contDiff_id, fun h => by simp⟩)
    (fun _ => by norm_num)) (σ := fun _ _ => ε) rfl]
  unfold paramStateSum
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]
  have hmem : ∀ (j : Fin 2) (b : Bool), (diagramBand chart (fun _ => id) j (endParam b, 0)).1 ∈
      (𝓡∂ 2).boundary puncturedHalfPlane := fun j b => by
    cases b
    · exact (congrArg Prod.fst (diagramBand_zero j).1).symm ▸ (chart_mem_boundary j).1
    · exact (congrArg Prod.fst (diagramBand_zero j).2).symm ▸ (chart_mem_boundary j).2
  simp only [hmem, if_true]
  ring

end Skein.BigonCorners
