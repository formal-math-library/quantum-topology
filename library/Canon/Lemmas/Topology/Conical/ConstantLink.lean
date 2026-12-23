/-
Maps of cones on finite sets induced by constant maps.
-/
import Canon.Lemmas.Topology.Conical.Examples
import Canon.Lemmas.Topology.Conical.Maps

/-!
# Cones of constant maps of finite sets

For finite sets `K`, `L` and `a : L` the map `(p, c) ↦ (p, [|c|, a])` of basics is conically
smooth.

## Main results

* `Topology.Conical.smoothOn_constLink`
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace Topology.Conical

open ConicalLevel

variable {K L : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]
  [TopologicalSpace L] [DiscreteTopology L] [Finite L]

omit [DiscreteTopology K] [Finite K] [DiscreteTopology L] [Finite L] in
/-- The cone of a constant map is `C^k` along the cone-locus. -/
theorem along_constLink (a : L) (k : ℕ) : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set (E × OpenCone K)),
    ConicallyContDiffAlong k E E U fun x => (x.1, OpenCone.mk (OpenCone.radius x.2) a) := by
  have hc : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
      Continuous fun x : E × OpenCone K => (x.1, OpenCone.mk (OpenCone.radius x.2) a) := fun E _ _ =>
    continuous_fst.prodMk (OpenCone.continuous_mk.comp
      ((OpenCone.continuous_radius.comp continuous_snd).prodMk continuous_const))
  induction k with
  | zero => exact fun E _ _ U => (hc E).continuousOn
  | succ k ih =>
    intro E _ _ U
    refine ⟨(hc E).continuousOn, fun p _ => OpenCone.mk_eq_apex_iff.2 OpenCone.radius_apex,
      fun x => (x.1, OpenCone.mk (OpenCone.radius x.2) a), ih (E × E) _, fun x _ => ⟨rfl, ?_⟩⟩
    refine (((continuous_snd.fst.snd.prodMk (OpenCone.continuous_mk.comp
      ((OpenCone.continuous_radius.comp continuous_snd.snd).prodMk continuous_const))).tendsto'
        (0, x) (x.1.2, OpenCone.mk (OpenCone.radius x.2) a) rfl).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun w hw => Prod.ext ?_ ?_)
    · simp only [coneQuotient, coneRay, add_sub_cancel_left]
      rw [inv_smul_smul₀ (NNReal.coe_pos.2 hw.1).ne']
    · show OpenCone.mk (OpenCone.radius w.2.2) a = OpenCone.scale w.1⁻¹
        (OpenCone.mk (OpenCone.radius (OpenCone.scale w.1 w.2.2)) a)
      rcases OpenCone.eq_apex_or_eq_mk w.2.2 with h | ⟨t, y, -, h⟩
      · simp [h]
      · simp only [h, OpenCone.scale_mk, OpenCone.radius_mk]
        congr 1
        rw [← mul_assoc, inv_mul_cancel₀ hw.1.ne', one_mul]

/-- A chart of a finite set has one value. -/
theorem map_eq_of_mem_charts {χ : BasicChart ConicallySmoothStructure (finiteStratifiedSpace K)}
    (hχ : χ ∈ (finiteSet K).charts) (z : EuclideanSpace ℝ (Fin χ.dim) × OpenCone χ.link.carrier) :
    χ.map z = χ.map (0, OpenCone.apex) := by
  have := isEmpty_link_of_mem hχ
  have : DiscreteTopology (finiteSet K).toStratifiedSpace.carrier := (inferInstance : DiscreteTopology K)
  exact PreconnectedSpace.constant inferInstance
    ((finiteSet K).str.isOpenEmbedding_map hχ).continuous

/-- The cone of a constant map of finite sets is conically smooth. -/
theorem smoothOn_constLink (a : (finiteSet L).carrier) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (E × OpenCone (finiteSet K).carrier)} (hU : IsOpen U) :
    conicallySmoothLevel.SmoothOn (finiteSet K).str (finiteSet L).str E E U
      fun x => (x.1, OpenCone.mk (OpenCone.radius x.2) a) := by
  have hc : Continuous fun x : E × OpenCone (finiteSet K).carrier => (x.1, OpenCone.mk (OpenCone.radius x.2) a) :=
    continuous_fst.prodMk (OpenCone.continuous_mk.comp
      ((OpenCone.continuous_radius.comp continuous_snd).prodMk continuous_const))
  let π : BasicChart ConicallySmoothStructure (finiteStratifiedSpace L) :=
    BasicChart.mapStr (fun _ => toStructure 1) (pointChart a)
  have hπ : π ∈ (finiteSet L).charts :=
    mem_image_of_mem _ ((exists_finiteSet L).choose_spec ⟨a, rfl⟩)
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨hc.continuousOn, fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k =>
    along_constLink (K := K) (L := L) a k E _⟩, fun ψ hψ => ?_, fun χ hχ h hh => ?_⟩
  · have : IsEmpty ψ.link.carrier := isEmpty_link_of_mem hψ
    have : IsEmpty π.link.carrier := inferInstanceAs (IsEmpty PEmpty)
    refine ((smoothOn_coneChart (finiteSet L).str hπ E univ).comp (smoothOn_of_contDiffOn ψ.str π.str
      (g := fun y => ((y.1.1, y.1.2.1, 0), OpenCone.apex))
      (hU.preimage (isOpenEmbedding_coneChart ψ ((finiteSet K).str.isOpenEmbedding_map hψ) E).continuous)
      (contDiffOn_fst.prodMk (contDiffOn_snd.fst.prodMk contDiffOn_const))) (mapsTo_univ _ _)).congr
      fun y _ => ?_
    simp [BasicChart.coneChart, π, BasicChart.mapStr, pointChart]
  · have hemb := isOpenEmbedding_coneChart χ ((finiteSet L).str.isOpenEmbedding_map hχ) E
    refine ConicalLevel.SmoothOn.of_source (hemb.toIsEmbedding.continuousOn_iff.2
      ((hc.continuousOn.mono inter_subset_left).congr hh))
      (fun p hp => ?_) fun ψ hψ => ?_
    · refine χ.apex_notMem_range_coneChart p ?_
      simpa [OpenCone.mk_eq_apex_iff.2] using hp.2
    have : IsEmpty ψ.link.carrier := isEmpty_link_of_mem hψ
    have : IsEmpty χ.link.carrier := isEmpty_link_of_mem hχ
    refine (smoothOn_of_contDiffOn ψ.str χ.str
      (g := fun y => ((y.1.1, y.1.2.1, 0), OpenCone.apex))
      ((hU.inter (hemb.isOpen_range.preimage hc)).preimage
        (isOpenEmbedding_coneChart ψ ((finiteSet K).str.isOpenEmbedding_map hψ) E).continuous)
      (contDiffOn_fst.prodMk (contDiffOn_snd.fst.prodMk contDiffOn_const))).congr fun y hy => ?_
    refine hemb.injective ((hh hy).trans ?_)
    obtain ⟨w, hw⟩ := hy.2
    have hw' := congrArg Prod.snd hw
    simp only [BasicChart.coneChart, OpenCone.radius_mk] at hw' ⊢
    rcases OpenCone.mk_eq_mk_iff.1 hw' with ⟨-, h'⟩ | ⟨h', -⟩
    · rw [map_eq_of_mem_charts hχ] at h'
      rw [h']
    · exact absurd h' (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'

end Topology.Conical
