/-
The skein category of an open subset of a surface, seen as a surface of its own.
-/
import Canon.Lemmas.RibbonGraph.Surface.EmbeddingEquivalence

/-!
# An open subset as a surface

An open subset `W` of an oriented surface is an oriented surface with the restricted charts, and
its inclusion is an orientation-preserving embedding. So the skein category of the whole of `W`
is that of `W` as an open subset.

## Main statements

* `RibbonGraphB.instIsOrientedAtlasOpens`: the restricted atlas is oriented.
* `RibbonGraphB.det_mfderiv_subtypeVal_pos`: the inclusion keeps the orientation.
* `RibbonGraphB.SkeinCat.isEquivalence_induced_subtypeVal`: the equivalence of skein categories.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] (W : Opens M)

/-- An open subset of a surface with an oriented atlas has an oriented atlas. -/
instance instIsOrientedAtlasOpens [IsOrientedAtlas M] : IsOrientedAtlas W where
  det_pos := by
    intro e he e' he' x hx
    rcases isEmpty_or_nonempty W with hW | hW
    · exact hW.elim (e.symm x)
    obtain ⟨y, rfl⟩ := Opens.chart_eq hW he
    obtain ⟨y', rfl⟩ := Opens.chart_eq hW he'
    set c := chartAt (ℝ × ℝ) (y : M)
    set c' := chartAt (ℝ × ℝ) (y' : M)
    have h := c.subtypeRestr_symm_trans_subtypeRestr hW c'
    have hx' : x ∈ ((c.symm ≫ₕ c').restr (c.target ∩ c.symm ⁻¹' (W : Set M))).source := h.1 ▸ hx
    rw [(h.2.eventuallyEq_of_mem
      (((c.subtypeRestr hW).symm ≫ₕ c'.subtypeRestr hW).open_source.mem_nhds hx)).fderiv_eq]
    rw [OpenPartialHomeomorph.restr_source] at hx'
    exact IsOrientedAtlas.det_pos c (chart_mem_atlas _ _) c' (chart_mem_atlas _ _) x hx'.1

/-- The inclusion of an open subset keeps the orientation. -/
theorem det_mfderiv_subtypeVal_pos [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] (x : W) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → M) x :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  have h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → M) x =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [(contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp) |>.mfderiv]
    simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
    have hx : chartAt (ℝ × ℝ) (x : M) (x : M) = chartAt (ℝ × ℝ) x x := rfl
    refine (Filter.EventuallyEq.fderiv_eq (f := id) ?_).trans fderiv_id
    filter_upwards [(Opens.chartAt_subtype_val_symm_eventuallyEq W (x := x)).symm,
      hx ▸ (chartAt (ℝ × ℝ) (x : M)).open_target.mem_nhds
        ((chartAt (ℝ × ℝ) (x : M)).map_source (mem_chart_source _ _))] with z hz hz'
    simp only [comp_apply] at hz ⊢
    rw [hz, (chartAt (ℝ × ℝ) (x : M)).right_inv hz', id_eq]
  rw [h]
  have h1 : (ContinuousLinearMap.id ℝ (ℝ × ℝ)).det = 1 := by simp [ContinuousLinearMap.det]
  exact one_pos.trans_eq h1.symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M]

/-- The skein category of an open subset seen as a surface is that of the open subset. -/
theorem SkeinCat.isEquivalence_induced_subtypeVal (hθ : TensorCat.IsRibbon θ) :
    (induced k θ (Subtype.val : W → M) (U := ⊤) (V := W) (fun p _ => p.2)
      Subtype.val_injective.injOn (fun p _ => det_mfderiv_subtypeVal_pos W p) :
      SkeinCat k θ (⊤ : Opens W) (C := C) ⥤ SkeinCat k θ W).IsEquivalence :=
  isEquivalence_induced contMDiff_subtype_val Subtype.val_injective
    (det_mfderiv_subtypeVal_pos W) k θ hθ (fun p _ => p.2) fun q hq => ⟨⟨q, hq⟩, trivial, rfl⟩

end RibbonGraphB

end
