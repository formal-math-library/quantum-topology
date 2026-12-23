/-
Forms on configurations that are smooth up to the corners of the compactification.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.CornerCharts
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.CornerCoordinates

/-!
# Forms smooth up to the corners of the compactified configurations

The forms in the terms of regular functionals of boundary fields are smooth on the compactified
configurations of points of a closed manifold.  This is defined by an embedding in a Euclidean
space, the closure of the configurations with their normalised clusters and smooth forms around it.
It means that the form is smooth up to the faces in the corner coordinates of every tree of
clusters, as on the manifold with corners that these coordinates describe.

## Main definitions

* `QuantisationTheory.BVBFV.IsSmoothUpToCorners`: smoothness in corner coordinates.

## Main results

* `QuantisationTheory.BVBFV.exists_configurationTerm_iff`: **the forms of terms** are those smooth up
  to the corners.
* `QuantisationTheory.BVBFV.isSmoothOnCompactification_iff_isSmoothUpToCorners`
* `QuantisationTheory.BVBFV.TreeChart.toCoords_mem_cornerCoords`: corner coordinates of the limits of
  configurations.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m d D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {ε : N → EuclideanSpace ℝ (Fin D)}

namespace TreeChart

variable [IsManifold (𝓡 n) ∞ N] (C : TreeChart (n := n) ε m)

/-- **The coordinates of a limit of configurations are corner coordinates.** -/
theorem toCoords_mem_cornerCoords (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {z₀ : BlowupSpace D m}
    (hz₀ : z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}))
    (hz : z₀ ∈ C.domain) (hnodes : ∀ S, S ∈ C.tree.nodes ↔ IsNodeAt z₀ S) :
    C.toCoords z₀ ∈ C.tree.cornerCoords C.centre := by
  classical
  have hlim : IsBlowupLimit z₀ := isBlowupLimit_of_mem_closure (closure_mono (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨ε ∘ y, h₂.comp hy, rfl⟩) hz₀)
  have h0 : ∀ S, C.tree.relScale (C.toCoords z₀) S = 0 := fun S =>
    C.relScale_toCoords_eq_zero h₂ hz₀ hz ((hnodes S.1).1 S.2)
  have hmem := C.position_mem _ (C.mapsTo_toCoords hz)
  refine ⟨fun S => (h0 S).ge, hmem, fun i j hij hno heq => ?_, fun U i j hij hi hj hno heq => ?_⟩
  · -- the points are the positions of the limit
    have hpoint : ∀ i, C.immersed (C.toCoords z₀) i = z₀.1 i := fun i =>
      eq_of_mem_closure_image (b := fun y : Fin m → N => blowupMap (ε ∘ y)) hz₀ C.isOpen_domain hz
        (F := fun z => C.immersed (C.toCoords z) i) (G := fun z => z.1 i)
        ((contDiffOn_pi.1 (C.contDiffOn_immersed h₁) i).continuousOn.comp
          C.contDiffOn_toCoords.continuousOn C.mapsTo_toCoords)
        ((continuous_apply i).comp continuous_fst).continuousOn
        fun y hy hyz => congrFun (C.toCoords_spec hy hyz).2.2.2.1 i
    obtain ⟨U, hU, hiU, hjU⟩ := hlim.exists_isNodeAt_of_eq hij
      (by rw [← hpoint, ← hpoint]; exact congrArg ε heq)
    exact hno ⟨U, (hnodes U).2 hU⟩ hiU hjU
  · -- relative positions in the node, whose blow-up extends to the limit
    set l := C.tree.lead U
    have hT := isOpen_extChartAt_target (I := 𝓡 n) (C.centre l)
    obtain ⟨H, W, hH, hW, hlW, hH1, hH2⟩ := exists_relativePosition
      (g := chartImmersion ε (C.centre l)) (a := C.tree.position (C.toCoords z₀) l)
      (eventually_of_mem (hT.mem_nhds (hmem l)) fun u hu =>
        (contDiffOn_chartImmersion h₁ (C.centre l)).contDiffAt (hT.mem_nhds hu))
    set u : PowerVector n m → Fin m → EuclideanSpace ℝ (Fin D) := fun q k =>
      H (C.tree.position q l, C.tree.scale q U, C.tree.offset q U k)
    have hposition : ∀ i, ContDiff ℝ ∞ fun q => C.tree.position q i := fun i =>
      contDiff_pi.1 C.tree.contDiff_position i
    have hu : Continuous u := (contDiff_pi.2 fun k => hH.comp ((hposition l).prodMk
      ((C.tree.contDiff_scale U).prodMk (C.tree.contDiff_offset U k)))).continuous
    have hscale : C.tree.scale (C.toCoords z₀) U = 0 :=
      Finset.prod_eq_zero (i := U) (by simp) (h0 U)
    have haxis : C.tree.offset (C.toCoords z₀) U (C.tree.axisPoint U) ≠
        C.tree.offset (C.toCoords z₀) U l := fun h => by
      rw [C.tree.offset_of_some (ClusterTree.parent_axisPoint U) subset_rfl, add_eq_left,
        ClusterTree.ratio, Finset.filter_eq_empty_iff.2 fun _ _ h => h.2 h.1, Finset.prod_empty,
        one_smul] at h
      have h' := C.tree.direction_axis (C.toCoords z₀) U
      have h2 := C.tree.axisSign_sq U
      simp [h, ← h'] at h2
    have hpos : 0 < clusterScale (u (C.toCoords z₀)) U.1 :=
      clusterScale_pos_of_ne (C.tree.axisPoint_mem U) (C.tree.lead_mem U) fun h => haxis <| by
        simp only [u, hscale, hH2 _ _ hlW] at h
        exact injective_fderiv_chartImmersion h₁ h₃ (C.centre l) (hmem l) h
    set V : Set (BlowupSpace D m) := C.domain ∩ C.toCoords ⁻¹'
      ((⋂ k : {k // k ∈ U.1}, (fun q => C.tree.position q k.1) ⁻¹' W) ∩
        (fun q => clusterScale (u q) U.1) ⁻¹' Ioi 0)
    have hV : IsOpen V := by
      refine C.contDiffOn_toCoords.continuousOn.isOpen_inter_preimage C.isOpen_domain
        ((isOpen_iInter_of_finite fun k : {k // k ∈ U.1} =>
          hW.preimage (hposition k.1).continuous).inter (isOpen_Ioi.preimage ?_))
      simp only [clusterScale_eq_norm]
      exact ((clusterCLM U.1).continuous.comp hu).norm
    have hzV : z₀ ∈ V := ⟨hz, mem_iInter.2 fun k => by
      rw [mem_preimage, C.tree.position_eq_add_offset _ U k.2, hscale, zero_smul, add_zero]
      exact hlW, hpos⟩
    have hcont : ∀ z ∈ V, ContinuousAt (fun z => u (C.toCoords z)) z := fun z hz =>
      ContinuousAt.comp (g := u) hu.continuousAt
        (C.contDiffOn_toCoords.continuousOn.continuousAt (C.isOpen_domain.mem_nhds hz.1))
    have key : ∀ k, z₀.2 U.1 k = (blowupMap (u (C.toCoords z₀))).2 U.1 k := fun k =>
      eq_of_mem_closure_image (b := fun y : Fin m → N => blowupMap (ε ∘ y)) hz₀ hV hzV
        (F := fun z => z.2 U.1 k) (G := fun z => (blowupMap (u (C.toCoords z))).2 U.1 k)
        (Continuous.continuousOn (by fun_prop))
        (fun z hz => ((continuous_apply k).continuousAt.comp (ContinuousAt.comp
          (g := fun x : Fin m → EuclideanSpace ℝ (Fin D) => (blowupMap x).2 U.1)
          (f := fun z => u (C.toCoords z))
          (contDiffAt_blowupMap_snd fun _ => hz.2.2).continuousAt (hcont z hz))).continuousWithinAt)
        fun y hy hyz => by
          obtain ⟨-, hp, -, him, -⟩ := C.toCoords_spec hy hyz.1
          refine normalisedCluster_affine (c := chartImmersion ε (C.centre l)
            (C.tree.position (C.toCoords (blowupMap (ε ∘ y))) l)) (ClusterTree.scale_pos hp U)
            (fun i hi => ?_) k
          refine (congrFun him i).symm.trans ?_
          rw [immersed, C.centre_eq U i hi, C.tree.position_eq_add_offset _ U hi]
          refine hH1 _ _ _ (mem_iInter.1 hyz.2.1 ⟨l, C.tree.lead_mem U⟩) ?_
          rw [← C.tree.position_eq_add_offset _ U hi]
          exact mem_iInter.1 hyz.2.1 ⟨i, hi⟩
    obtain ⟨S, hS, hSU, hiS, hjS⟩ := hlim.exists_isNodeAt_ssubset ((hnodes U.1).1 U.2) hi hj hij
      (by simp only [key, blowupMap, centredPositions, hi, hj, if_true, u, heq])
    exact hno ⟨S, (hnodes S).2 hS⟩ hSU hiS hjS

end TreeChart

variable [IsManifold (𝓡 n) ∞ N]

/-- The form `κ` on configurations of distinct points **is smooth up to the corners**: in the
coordinates of every tree, in charts that the points of a node share, it is smooth up to the faces
where scales vanish. -/
def IsSmoothUpToCorners (κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) : Prop :=
  ∀ (T : ClusterTree n m) (c : Fin m → N), (∀ S : T.Node, ∀ i ∈ S.1, c i = c (T.lead S)) →
    ∃ φ : PowerVector n m → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ, ContDiffOn ℝ ∞ φ (T.cornerCoords c) ∧
      ∀ q ∈ T.cornerCoords c, q ∈ T.posCoords → T.cornerReading c κ q = φ q

variable [T2Space N] [CompactSpace N] {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}

/-- **Smooth forms on compactified configurations** are those smooth up to the corners. -/
theorem isSmoothOnCompactification_iff_isSmoothUpToCorners :
    IsSmoothOnCompactification κ ↔ IsSmoothUpToCorners κ := by
  obtain ⟨D, ε, h₁, h₂, h₃⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := N)
  refine ⟨fun h T c hc => ?_, fun h => ?_⟩
  · obtain ⟨Θ, hΘ, he⟩ := h D ε h₁ h₂.isEmbedding h₃
    obtain ⟨φ, hφ, heφ⟩ := ClusterTree.exists_cornerExtension h₁ h₂.injective h₃ hc hΘ
    refine ⟨φ, hφ, fun q hq hp => ?_⟩
    obtain ⟨hd, heq⟩ := heφ q hq hp
    refine Eq.trans ?_ heq
    rw [ClusterTree.cornerReading, ClusterTree.cornerReading, kernelReading, kernelReading,
      show κ _ = blowupPull ε Θ _ from ContinuousAlternatingMap.ext (he _ hd.2)]
  · obtain ⟨Θ, hΘ, heΘ⟩ := exists_blowupPullback_of_local (ε := ε) (γ := fun y w => κ y w)
      fun z₀ hz₀ => by
        choose c hc using exists_eq_of_mem_closure h₁.continuous hz₀
        obtain ⟨T, hnodes, haxes, -⟩ := exists_tree h₁ h₂.isEmbedding h₃ hz₀ hc
        obtain ⟨C, hz, rfl, -⟩ := exists_treeChart h₁ h₂.isEmbedding h₃ hz₀ hc T hnodes haxes
        obtain ⟨φ, hφ, he⟩ := h C.tree C.centre C.centre_eq
        obtain ⟨U, hUc, hU, hqU⟩ := eventually_nhds_iff.1 (ClusterTree.eventually_mem_cornerCoords
          (C.toCoords_mem_cornerCoords h₁ h₂.injective h₃ hz₀ hz hnodes))
        obtain ⟨V, g, hV, hqV, hg, hge⟩ := exists_contDiff_eqOn_functionals_nhds
          C.tree.scaleFunctional_axisVector hU (hφ.mono fun q hq => hUc q hq.1 hq.2) hqU
        have hO := C.contDiffOn_toCoords.continuousOn.isOpen_inter_preimage C.isOpen_domain
          (hV.inter hU)
        refine ⟨_, hO.mem_nhds ⟨hz, hqV, hqU⟩, fun z =>
          (g (C.toCoords z)).compContinuousLinearMap (fderiv ℝ C.toCoords z),
          (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
            ((hg.comp_contDiffOn C.contDiffOn_toCoords).prodMk
              (C.contDiffOn_toCoords.fderiv_of_isOpen C.isOpen_domain le_rfl))).mono
                inter_subset_left, fun y hy hyz w => ?_⟩
        have hp := (C.toCoords_spec hy hyz.1).2.1
        have h0 := fun S => (hp S).le
        rw [← TreeChart.reading_toCoords h₁ h₂.injective h₃ κ hy hyz.1,
          show C.reading κ _ = φ _ from he _ (hUc _ hyz.2.2 h0) hp, ← hge ⟨hyz.2.1, h0⟩]
        rfl
    intro D' ε' h₁' h₂' h₃'
    obtain ⟨Θ', hΘ', he'⟩ := exists_blowupPullback_eq h₁ h₂.injective h₃ h₁' h₂'.injective h₃' hΘ
    exact ⟨Θ', hΘ', fun y hy w => (heΘ y hy w).trans (he' y hy w)⟩

/-- **The forms of the terms of regular functionals** are the forms smooth up to the corners. -/
theorem exists_configurationTerm_iff {k : ℕ} (w : ℂ) (p : Fin k → Fin m) :
    (∃ t : ConfigurationTerm n N k, ∃ h, t = ⟨w, m, p, d, κ, h⟩) ↔ IsSmoothUpToCorners κ :=
  ⟨fun ⟨_, h, _⟩ => isSmoothOnCompactification_iff_isSmoothUpToCorners.1 h, fun h =>
    ⟨_, isSmoothOnCompactification_iff_isSmoothUpToCorners.2 h, rfl⟩⟩

end QuantisationTheory.BVBFV

end
