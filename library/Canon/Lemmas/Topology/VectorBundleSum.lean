import Mathlib.Topology.VectorBundle.Basic

/-!
# Continuity of fibrewise linear combinations in a vector bundle

For a real vector bundle `E` over `B` with model fibre `F`, a finite linear combination
`y ↦ ∑ i, c i y • v i y` of maps `v i` into the fibres over a common continuous base map
`f : Y → B`, with continuous real coefficients, is continuous as a map into the total space.
The same holds for sections and coefficients continuous on a subset of the base.
-/

open Bundle Filter

namespace Bundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {Y : Type*} [TopologicalSpace Y]

/-- In a real vector bundle, a finite linear combination with continuous coefficients of
continuous maps into the fibres over a common base map is continuous into the total space. -/
theorem continuous_totalSpace_sum_smul {ι : Type*} (s : Finset ι) {f : Y → B}
    (hf : Continuous f) {c : ι → Y → ℝ} {v : ι → ∀ y, E (f y)}
    (hc : ∀ i ∈ s, Continuous (c i))
    (hv : ∀ i ∈ s, Continuous (fun y => (⟨f y, v i y⟩ : TotalSpace F E))) :
    Continuous (fun y => (⟨f y, ∑ i ∈ s, c i y • v i y⟩ : TotalSpace F E)) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hf.continuousAt, ?_⟩
  set e := trivializationAt F E (f y₀) with he
  have hmem : ∀ᶠ y in nhds y₀, f y ∈ e.baseSet :=
    hf.continuousAt.eventually
      ((trivializationAt F E (f y₀)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E (f y₀)))
  have hsum : ContinuousAt (fun y => ∑ i ∈ s, c i y • (e ⟨f y, v i y⟩).2) y₀ := by
    refine tendsto_finsetSum s (fun i hi => ?_)
    have h2 := ((FiberBundle.continuousAt_totalSpace F
      (fun y => (⟨f y, v i y⟩ : TotalSpace F E)) (x₀ := y₀)).mp (hv i hi).continuousAt).2
    exact ((hc i hi).continuousAt).smul h2
  refine hsum.congr ?_
  filter_upwards [hmem] with y hy
  have hlin := e.linear ℝ hy
  have h := map_sum (IsLinearMap.mk' _ hlin) (fun i => c i y • v i y) s
  simp only [IsLinearMap.mk'_apply] at h
  rw [h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (hlin.map_smul _ _).symm

/-- In a real vector bundle, a finite linear combination of sections continuous on a set, with
coefficients continuous on that set, is continuous on it. -/
theorem continuousOn_totalSpace_sum_smul {ι : Type*} (s : Finset ι) {U : Set B}
    {c : ι → B → ℝ} {v : ι → ∀ x, E x} (hc : ∀ i ∈ s, ContinuousOn (c i) U)
    (hv : ∀ i ∈ s, ContinuousOn (fun x => (⟨x, v i x⟩ : TotalSpace F E)) U) :
    ContinuousOn (fun x => (⟨x, ∑ i ∈ s, c i x • v i x⟩ : TotalSpace F E)) U := by
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  exact continuous_totalSpace_sum_smul (F := F) (E := E) (Y := ↥U) s
    (f := fun y => y.1) continuous_subtype_val
    (c := fun i y => c i y.1) (v := fun i y => v i y.1)
    (fun i hi => (hc i hi).comp_continuous continuous_subtype_val (fun y => y.2))
    (fun i hi => (hv i hi).comp_continuous continuous_subtype_val (fun y => y.2))

end Bundle
