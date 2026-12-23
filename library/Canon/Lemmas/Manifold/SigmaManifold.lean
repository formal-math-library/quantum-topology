/-
A disjoint union of manifolds over isomorphic model spaces.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Disjoint unions of manifolds

Mathlib forms the disjoint union of two manifolds over one model.  A family of manifolds whose
model spaces are isomorphic to one space, wherever a member has a point, has the disjoint union as
a manifold over that space.

## Main results

* `Manifold.exists_sigma`: the inclusions are smooth, with smooth local inverses.
-/

open Set Function Filter OpenPartialHomeomorph Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- **The disjoint union of a family of manifolds.** -/
theorem exists_sigma {ι : Type*} (M : ι → Type*) [∀ i, TopologicalSpace (M i)] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, ChartedSpace (E i) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E i) ∞ (M i)] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : ∀ i, Nonempty (M i) → (E i ≃L[ℝ] F)) :
    ∃ (_ : ChartedSpace F (Σ i, M i)) (_ : IsManifold 𝓘(ℝ, F) ∞ (Σ i, M i)), ∀ i,
      ContMDiff 𝓘(ℝ, E i) 𝓘(ℝ, F) ∞ (Sigma.mk i : M i → Σ i, M i) ∧
      ∀ x : M i, ∃ g : (Σ i, M i) → M i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E i) ∞ g ⟨i, x⟩ ∧
        (∀ y, g ⟨i, y⟩ = y) := by
  classical
  let lift : ∀ i (x : M i), OpenPartialHomeomorph (M i) (E i) →
      OpenPartialHomeomorph (Σ i, M i) F := fun i x c =>
    (c.transHomeomorph (e i ⟨x⟩).toHomeomorph).lift_openEmbedding IsOpenEmbedding.sigmaMk
  let cs : ChartedSpace F (Σ i, M i) :=
    { atlas := range fun p : Σ i, M i => lift p.1 p.2 (chartAt (E p.1) p.2)
      chartAt := fun p => lift p.1 p.2 (chartAt (E p.1) p.2)
      mem_chart_source := fun p => ⟨p.2, mem_chart_source (E p.1) p.2, rfl⟩
      chart_mem_atlas := fun p => mem_range_self p }
  have happ : ∀ (i : ι) (x y : M i),
      chartAt F (⟨i, x⟩ : Σ i, M i) ⟨i, y⟩ = e i ⟨x⟩ (chartAt (E i) x y) := fun i x y =>
    lift_openEmbedding_apply _ IsOpenEmbedding.sigmaMk
  have hmf : IsManifold 𝓘(ℝ, F) ∞ (Σ i, M i) := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨⟨i, x⟩, rfl⟩ ⟨⟨j, y⟩, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id, id_comp, comp_id]
    rcases eq_or_ne i j with rfl | hij
    · rw [show (lift i x (chartAt (E i) x)).symm.trans (lift i y (chartAt (E i) y)) =
        ((chartAt (E i) x).transHomeomorph (e i ⟨x⟩).toHomeomorph).symm.trans
          ((chartAt (E i) y).transHomeomorph (e i ⟨y⟩).toHomeomorph) from
        lift_openEmbedding_trans _ _ IsOpenEmbedding.sigmaMk]
      have hT := contDiffOn_ext_coord_change (I := 𝓘(ℝ, E i)) (n := ∞) y x
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, id_comp, comp_id] at hT
      refine ((e i ⟨y⟩).contDiff.comp_contDiffOn
        (hT.comp (e i ⟨x⟩).symm.contDiff.contDiffOn fun z hz => ?_)).congr fun z hz => rfl
      obtain ⟨hz₁, hz₂⟩ := hz
      simp only [mfld_simps] at hz₁ hz₂ ⊢
      exact ⟨hz₁, hz₂⟩
    · refine (contDiffOn_empty).mono fun z hz => ?_
      obtain ⟨-, ⟨w, -, hw⟩⟩ := hz
      exact hij (congrArg Sigma.fst hw).symm
  refine ⟨cs, hmf, fun i => ⟨fun x => ?_, fun x => ⟨Function.extend (Sigma.mk i) id fun _ => x,
    ?_, fun y => sigma_mk_injective.extend_apply id _ y⟩⟩⟩
  · refine contMDiffAt_iff.2 ⟨continuous_sigmaMk.continuousAt, ?_⟩
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, id_comp, comp_id]
    refine ((e i ⟨x⟩).contDiff.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
    · rw [nhdsWithin_univ]
      filter_upwards [(chartAt (E i) x).open_target.mem_nhds (mem_chart_target (E i) x)] with z hz
      rw [comp_apply, comp_apply, happ, (chartAt (E i) x).right_inv hz]
    · rw [comp_apply, comp_apply, happ, (chartAt (E i) x).left_inv (mem_chart_source (E i) x)]
  · let g := Function.extend (Sigma.mk i) id fun _ : Σ i, M i => x
    have hg : ∀ y, g ⟨i, y⟩ = y := fun y => sigma_mk_injective.extend_apply id _ y
    refine contMDiffAt_iff.2 ⟨?_, ?_⟩
    · refine (IsOpenEmbedding.sigmaMk.continuousAt_iff (g := g)).1 ?_
      exact continuousAt_id.congr (Eventually.of_forall fun y => (hg y).symm)
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, id_comp, comp_id, sigma_mk_injective.extend_apply,
      id_eq]
    refine ((e i ⟨x⟩).symm.contDiff.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
    · rw [nhdsWithin_univ]
      filter_upwards [(chartAt F (⟨i, x⟩ : Σ i, M i)).open_target.mem_nhds
        (mem_chart_target F (⟨i, x⟩ : Σ i, M i))] with z hz
      have hz' : (e i ⟨x⟩).symm z ∈ (chartAt (E i) x).target := hz
      show chartAt (E i) x (g ⟨i, (chartAt (E i) x).symm ((e i ⟨x⟩).symm z)⟩) = _
      rw [hg, (chartAt (E i) x).right_inv hz']
    · show chartAt (E i) x (g ((chartAt F (⟨i, x⟩ : Σ i, M i)).symm
        (chartAt F (⟨i, x⟩ : Σ i, M i) ⟨i, x⟩))) = _
      rw [(chartAt F (⟨i, x⟩ : Σ i, M i)).left_inv (mem_chart_source F _), hg, happ,
        ContinuousLinearEquiv.symm_apply_apply]

end Manifold

end
