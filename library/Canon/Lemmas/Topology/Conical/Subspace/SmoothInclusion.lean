/-
The cone of a conically smooth map.
-/
import Canon.Lemmas.Topology.Conical.Maps
import Canon.Lemmas.Topology.Conical.Radial
import Canon.Lemmas.Topology.Conical.Subspace.Inclusion

/-!
# The cone of a conically smooth map

## Main results

* `Topology.IsConicallySmoothMap.smoothOn_inclusion`: a linear map times the cone of a conically
  smooth map of links is a conically smooth map of basics.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

variable {Y Z : ConicallySmoothStratifiedSpace} {j : Y.carrier → Z.carrier}

/-- In charts of the links off the cone-loci, the cone of a conically smooth map is conically
smooth. -/
theorem IsConicallySmoothMap.exists_smoothOn_cone (hj : IsConicallySmoothMap j)
    {η : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} (hη : η ∈ Y.charts)
    {χ : BasicChart ConicallySmoothStructure Z.toStratifiedSpace} (hχ : χ ∈ Z.charts)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ k, EqOn (χ.coneChart E ∘ k) (Prod.map id (OpenCone.map j) ∘ η.coneChart E)
        ((Prod.map id (OpenCone.map j) ∘ η.coneChart E) ⁻¹' range (χ.coneChart E)) ∧
      conicallySmoothLevel.SmoothOn η.str χ.str (E × ℝ × EuclideanSpace ℝ (Fin η.dim))
        (E × ℝ × EuclideanSpace ℝ (Fin χ.dim))
        ((Prod.map id (OpenCone.map j) ∘ η.coneChart E) ⁻¹' range (χ.coneChart E)) k := by
  have : Nonempty (EuclideanSpace ℝ (Fin χ.dim) × OpenCone χ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  let h₀ := Function.invFun χ.map ∘ j ∘ η.map
  have hh₀ : EqOn (χ.map ∘ h₀) (j ∘ η.map) ((j ∘ η.map) ⁻¹' range χ.map) :=
    fun x hx => Function.invFun_eq hx
  let ι : (E × ℝ × EuclideanSpace ℝ (Fin η.dim)) ≃L[ℝ] (E × ℝ) × EuclideanSpace ℝ (Fin η.dim) :=
    (ContinuousLinearEquiv.prodAssoc ℝ E ℝ _).symm
  let κ : (E × ℝ × EuclideanSpace ℝ (Fin χ.dim)) ≃L[ℝ] (E × ℝ) × EuclideanSpace ℝ (Fin χ.dim) :=
    (ContinuousLinearEquiv.prodAssoc ℝ E ℝ _).symm
  have hm : ∀ x, (Prod.map id (OpenCone.map j) ∘ η.coneChart E) x ∈ range (χ.coneChart E) →
      j (η.map (x.1.2.2, x.2)) ∈ range χ.map := fun x hx =>
    (mem_range_coneChart χ (Real.toNNReal_pos.2 (Real.exp_pos x.1.2.1))).1 hx
  refine ⟨ConicallyContDiffAlong.lift ι κ h₀, fun x hx => ?_,
    ((hj.smoothOn hη hχ hh₀).lift ι κ).mono fun x hx => hm x hx⟩
  refine Prod.ext rfl (congrArg (OpenCone.mk _) ?_)
  exact hh₀ (hm x hx)

/-- **A linear map times the cone of a conically smooth map of links is conically smooth.** -/
theorem IsConicallySmoothMap.smoothOn_inclusion [CompactSpace Z.carrier]
    (hj : IsConicallySmoothMap j) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (l : E →L[ℝ] F) (U : Set (E × OpenCone Y.carrier)) :
    conicallySmoothLevel.SmoothOn Y.str Z.str E F U (Prod.map l (OpenCone.map j)) := by
  suffices h : conicallySmoothLevel.SmoothOn Y.str Z.str E E U (Prod.map id (OpenCone.map j)) from
    (Conical.smoothOn_base Z.str isOpen_univ l.contDiff.contDiffOn (mapsTo_univ _ univ)).comp h
      (mapsTo_univ _ _)
  obtain ⟨J, hJ⟩ := hj.1
  have hc : Continuous j := hJ ▸ J.toContinuousMap.continuous
  have hcm : Continuous (Prod.map id (OpenCone.map j) : E × OpenCone Y.carrier → _) :=
    continuous_id.prodMap (OpenCone.continuous_map hc)
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨hcm.continuousOn, fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k =>
    .inclusion_comp hc (ContinuousLinearMap.id ℝ E) .id⟩, fun η hη => ?_, fun χ hχ h hh => ?_⟩
  · have hηc := (isOpenEmbedding_coneChart η (Y.str.isOpenEmbedding_map hη) E).continuous
    refine ConicalLevel.SmoothOn.of_target (hcm.comp hηc).continuousOn
      (fun x _ => fun h => η.snd_coneChart_ne_apex x ((OpenCone.map_eq_apex_iff j).1 h))
      fun χ hχ => ?_
    obtain ⟨k, hk, hks⟩ := hj.exists_smoothOn_cone hη hχ E
    exact ⟨k, hk.mono inter_subset_right, hks.mono inter_subset_right⟩
  · have hemb := isOpenEmbedding_coneChart χ (Z.str.isOpenEmbedding_map hχ) E
    refine ConicalLevel.SmoothOn.of_source (hemb.toIsEmbedding.continuousOn_iff.2
      (hcm.continuousOn.congr hh)) (fun p hp => χ.apex_notMem_range_coneChart _ hp.2) fun η hη => ?_
    obtain ⟨k, hk, hks⟩ := hj.exists_smoothOn_cone hη hχ E
    exact (hks.mono fun x hx => hx.2).congr fun x hx =>
      hemb.injective ((hh hx).trans (hk hx.2).symm)

end Topology
