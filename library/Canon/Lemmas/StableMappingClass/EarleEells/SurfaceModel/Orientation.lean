/-
Gate surfaces are oriented.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.GateData
import Canon.Manifold.Orientation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant

/-!
# The orientation of a gate surface

The transition maps `z ↦ ± z + c` have derivative `± 1`, of determinant one, so a constant
orientation of the plane read in the charts is an orientation of the surface.

## Main results

* `StableMappingClass.EarleEells.GateData.nonempty_orientation`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells.GateData

variable (D : GateData)

/-- The coordinate change between two preferred charts is a half turn or the identity. -/
theorem exists_tangentCoordChange_eq {p p₀ : D.Point} (hp : p ∈ (chartAt ℂ p₀).source) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ v : ℂ, tangentCoordChange 𝓘(ℝ, ℂ) p p₀ p v = (ε : ℝ) • v := by
  obtain ⟨i, hi⟩ := D.exists_chartAt_eq p
  obtain ⟨k, hk⟩ := D.exists_chartAt_eq p₀
  have hpi : p ∈ (D.chart i).source := hi ▸ mem_chart_source ℂ p
  have hpk : p ∈ (D.chart k).source := hk ▸ hp
  have hz : D.chart i p ∈ ((D.partialChart i).symm.trans (D.partialChart k)).source :=
    ⟨(D.chart i).map_source hpi, by
      change (D.chart i).symm (D.chart i p) ∈ (D.chart k).source
      rw [(D.chart i).left_inv hpi]
      exact hpk⟩
  obtain ⟨A, ⟨ε, c, hε, rfl⟩, hev⟩ := D.exists_flat_transition hz
  refine ⟨ε.re, by rcases hε with rfl | rfl <;> simp, fun v => ?_⟩
  have hd : HasFDerivAt (fun u : ℂ => ε * u + c) (ε • ContinuousLinearMap.id ℝ ℂ) (D.chart i p) :=
    ((hasFDerivAt_id (D.chart i p)).const_smul ε).add_const c
  have he : (fun u => D.chart k ((D.chart i).symm u)) =ᶠ[𝓝 (D.chart i p)]
      fun u : ℂ => ε * u + c := hev.mono fun u hu => hu.2
  rw [tangentCoordChange_def]
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, range_id,
    PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm, ModelWithCorners.toPartialEquiv_coe,
    ModelWithCorners.toPartialEquiv_coe_symm, OpenPartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, modelWithCornersSelf_coe_symm, hi, hk,
    fderivWithin_univ, id_comp, comp_id]
  rw [show ((D.chart k : D.Point → ℂ) ∘ (D.chart i).symm) =
    fun u => D.chart k ((D.chart i).symm u) from rfl, (hd.congr_of_eventuallyEq he).fderiv]
  rcases hε with rfl | rfl <;> simp

/-- A gate surface has an orientation. -/
theorem nonempty_orientation : Nonempty (Manifold.Orientation 𝓘(ℝ, ℂ) D.Point) := by
  refine ⟨⟨fun _ => (Module.finBasis ℝ ℂ).orientation, fun p₀ => ?_⟩⟩
  filter_upwards [(chartAt ℂ p₀).open_source.mem_nhds (mem_chart_source ℂ p₀)] with p hp
  obtain ⟨ε, hε, hv⟩ := D.exists_tangentCoordChange_eq hp
  have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let A : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.smulOfUnit ⟨ε, ε, hsq, hsq⟩
  refine ⟨A, fun v => (hv v).symm, ?_⟩
  change Orientation.map _ A (Module.finBasis ℝ ℂ).orientation = _
  rw [Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)]
  have hA : (A : ℂ →ₗ[ℝ] ℂ) = ε • LinearMap.id := LinearMap.ext fun v => rfl
  rw [hA, LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, sq, hsq]
  norm_num

end StableMappingClass.EarleEells.GateData
