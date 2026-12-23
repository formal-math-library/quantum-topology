import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ThickSurface
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The model of a stabilisation

Space with the plane `z = 0` as surface and the unknotted handle added to the lower half. The
other half is the closure of what is left.

## Main definitions

* `Canon.CassonHeegaard.StabilisedModel.lower`, `Canon.CassonHeegaard.StabilisedModel.upper`
* `Canon.CassonHeegaard.StabilisedModel.coreDistSq`

## Main results

* `Canon.CassonHeegaard.StabilisedModel.upper_eq`
* `Canon.CassonHeegaard.StabilisedModel.mem_lower_inter_upper_iff`
-/

noncomputable section

open Set Filter Topology Metric

namespace Canon.CassonHeegaard.StabilisedModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The two halves -/

/-- The lower half space with the handle added. -/
def lower : Set E3 := {v | v 2 ≤ 0} ∪ unknottedHandle

/-- The closure of what is left of the upper half space. -/
def upper : Set E3 := closure ({v | 0 ≤ v 2} \ unknottedHandle)

/-- The square of the distance to the core circle of the handle. -/
def coreDistSq (v : E3) : ℝ := (Real.sqrt (v 0 ^ 2 + v 2 ^ 2) - 2) ^ 2 + v 1 ^ 2

theorem continuous_coreDistSq : Continuous coreDistSq := by
  unfold coreDistSq
  fun_prop

theorem mem_unknottedHandle_iff {v : E3} :
    v ∈ unknottedHandle ↔ 0 ≤ v 2 ∧ coreDistSq v ≤ 1 / 4 := Iff.rfl

theorem upper_eq : upper = {v | 0 ≤ v 2 ∧ 1 / 4 ≤ coreDistSq v} := by
  refine subset_antisymm (closure_minimal (fun v hv => ⟨hv.1, le_of_not_ge fun h =>
    hv.2 ⟨hv.1, h⟩⟩) ((isClosed_le continuous_const
      (g := fun v : E3 => v 2) (by fun_prop)).inter
      (isClosed_le continuous_const continuous_coreDistSq))) fun v ⟨h₂, hF⟩ => ?_
  set s : ℝ := if 0 ≤ v 1 then 1 else -1
  set f : ℝ → E3 := fun ε => v + (ε * s) • EuclideanSpace.single 1 1
  have hs : s ^ 2 = 1 ∧ 0 ≤ v 1 * s := by
    by_cases h : 0 ≤ v 1 <;> simp [s, h]
    linarith
  refine mem_closure_of_tendsto (f := f) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
  · have hf : Continuous f := by fun_prop
    simpa [f] using (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ⟨by simpa [f] using h₂, ?_⟩
    rintro ⟨-, hle⟩
    have h : (Real.sqrt (v 0 ^ 2 + v 2 ^ 2) - 2) ^ 2 + (v 1 + ε * s) ^ 2 ≤ 1 / 4 := by
      simpa [f] using hle
    unfold coreDistSq at hF
    nlinarith [mul_nonneg hε.le hs.2, hs.1, mul_pos hε hε]

theorem mem_lower_iff {v : E3} : v ∈ lower ↔ v 2 ≤ 0 ∨ 0 ≤ v 2 ∧ coreDistSq v ≤ 1 / 4 := Iff.rfl

theorem mem_upper_iff {v : E3} : v ∈ upper ↔ 0 ≤ v 2 ∧ 1 / 4 ≤ coreDistSq v := by
  rw [upper_eq]; rfl

/-- The common surface: the plane outside the feet of the handle and the handle's boundary. -/
theorem mem_lower_inter_upper_iff {v : E3} :
    v ∈ lower ∩ upper ↔ 0 ≤ v 2 ∧ 1 / 4 ≤ coreDistSq v ∧ (v 2 = 0 ∨ coreDistSq v = 1 / 4) := by
  rw [mem_inter_iff, mem_lower_iff, mem_upper_iff]
  constructor
  · rintro ⟨h | ⟨-, h⟩, h₂, hF⟩
    exacts [⟨h₂, hF, .inl (le_antisymm h h₂)⟩, ⟨h₂, hF, .inr (le_antisymm h hF)⟩]
  · rintro ⟨h₂, hF, h | h⟩
    exacts [⟨.inl h.le, h₂, hF⟩, ⟨.inr ⟨h₂, h.le⟩, h₂, hF⟩]

theorem norm_sq_eq (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem unknottedHandle_subset_ball : unknottedHandle ⊆ ball 0 3 := fun v hv => by
  have h : coreDistSq v ≤ 1 / 4 := hv.2
  unfold coreDistSq at h
  have hsq := Real.sq_sqrt (show 0 ≤ v 0 ^ 2 + v 2 ^ 2 by positivity)
  have h₃ : Real.sqrt (v 0 ^ 2 + v 2 ^ 2) ≤ 5 / 2 := by nlinarith [sq_nonneg (v 1)]
  rw [mem_ball_zero_iff]
  nlinarith [norm_sq_eq v, norm_nonneg v]

end Canon.CassonHeegaard.StabilisedModel

end
