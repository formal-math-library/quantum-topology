/-
Uncountably many disjoint copies of a real normed space, as an oriented smooth manifold.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Bases

/-!
# Uncountably many sheets

The disjoint union of one copy of a real normed space `E` for every real number is a smooth
Hausdorff manifold modelled on `E`, oriented by an orientation of `E`, and it has no countable
basis of open sets.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace UncountableSheets

/-- One copy of `E` for every real number. -/
def Sheets (E : Type*) : Type _ := Σ _ : ℝ, E

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : TopologicalSpace (Sheets E) := inferInstanceAs (TopologicalSpace (Σ _ : ℝ, E))

instance : T2Space (Sheets E) := inferInstanceAs (T2Space (Σ _ : ℝ, E))

/-- The inclusion of a sheet. -/
def incl (a : ℝ) (v : E) : Sheets E := ⟨a, v⟩

omit [NormedSpace ℝ E] in
theorem isOpenEmbedding_incl (a : ℝ) : Topology.IsOpenEmbedding (incl (E := E) a) :=
  Topology.IsOpenEmbedding.sigmaMk (σ := fun _ : ℝ => E) (i := a)

/-- The sheet `a`, as a chart. -/
def chartInv (a : ℝ) : OpenPartialHomeomorph (Sheets E) E :=
  ((isOpenEmbedding_incl a).toOpenPartialHomeomorph (incl a)).symm

theorem chartInv_symm_apply (a : ℝ) (v : E) : (chartInv a).symm v = incl a v := by
  simp [chartInv]

theorem chartInv_source (a : ℝ) : (chartInv (E := E) a).source = range (incl a) := by
  simp [chartInv]

theorem chartInv_incl (a : ℝ) (v : E) : chartInv a (incl a v) = v := by
  have := (chartInv (E := E) a).right_inv (x := v) (by simp [chartInv])
  rwa [chartInv_symm_apply] at this

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem eq_of_mem_range {a b : ℝ} {v : E} (h : incl b v ∈ range (incl (E := E) a)) : a = b := by
  obtain ⟨w, hw⟩ := h
  exact congr_arg Sigma.fst hw

instance : ChartedSpace E (Sheets E) where
  atlas := range chartInv
  chartAt p := chartInv p.1
  mem_chart_source p := by
    rw [chartInv_source]
    exact ⟨p.2, rfl⟩
  chart_mem_atlas p := mem_range_self _

instance : IsManifold 𝓘(ℝ, E) ∞ (Sheets E) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨b, rfl⟩ := he
  obtain ⟨a, rfl⟩ := he'
  refine contDiff_id.contDiffOn.congr fun y hy => ?_
  obtain ⟨h, -⟩ := hy
  simp only [OpenPartialHomeomorph.trans_source, mem_preimage, mem_inter_iff, chartInv_source,
    chartInv_symm_apply, modelWithCornersSelf_coe_symm, id_eq] at h
  obtain rfl := eq_of_mem_range h.2
  show chartInv a ((chartInv a).symm y) = y
  rw [chartInv_symm_apply, chartInv_incl]

/-- The orientation that is `o` on every sheet. -/
def orientation (o : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    Manifold.Orientation 𝓘(ℝ, E) (Sheets E) where
  toFun _ := o
  locally_const x₀ := by
    filter_upwards [(isOpenEmbedding_incl x₀.1).isOpen_range.mem_nhds ⟨x₀.2, rfl⟩] with x hx
    have hch : chartAt E x = chartAt E x₀ := congr_arg chartInv (eq_of_mem_range hx).symm
    refine ⟨LinearEquiv.refl ℝ E, fun v => ?_,
      DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := E)
        (Fin (Module.finrank ℝ E))) o⟩
    have h : tangentCoordChange 𝓘(ℝ, E) x x₀ x = tangentCoordChange 𝓘(ℝ, E) x x x := by
      simp only [tangentCoordChange_def, extChartAt, hch]
    exact ((DFunLike.congr_fun h v).trans
      (tangentCoordChange_self (I := 𝓘(ℝ, E)) (mem_extChartAt_source x))).symm

/-- Uncountably many sheets have no countable basis of open sets. -/
theorem not_secondCountableTopology : ¬ SecondCountableTopology (Sheets E) := fun h => by
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun a => range (incl (E := E) a)) fun a => (isOpenEmbedding_incl a).isOpen_range
  refine not_countable_univ (α := ℝ) (hTc.mono fun a _ => ?_)
  have ha : incl a (0 : E) ∈ ⋃ b ∈ T, range (incl (E := E) b) := by
    rw [hT]
    exact mem_iUnion.2 ⟨a, 0, rfl⟩
  obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 ha
  exact eq_of_mem_range hab ▸ hb

end UncountableSheets
