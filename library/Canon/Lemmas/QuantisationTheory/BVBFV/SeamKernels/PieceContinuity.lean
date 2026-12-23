/-
The forms of a piece in coordinates of seam points and other points are continuous.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.LocalIntegrability
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.SeamChart

/-!
# Continuity of the forms of a piece

At configurations of distinct points with the bulk points off the boundary a regular factor, read
on the velocities given by coordinates, depends continuously on the coordinates.  So does the
weight of a product of charts with the sign of its frames.

## Main results

* `QuantisationTheory.BVBFV.continuousOn_value_frameMap`
* `QuantisationTheory.BVBFV.continuousOn_value_seamFrame`
-/

open Module Set Function Filter Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV (PolarisedManifold GaugeData PointFactor IsSmoothOnTwoPoints PowerVector
  ConfigurationVector configurationBulkPoint configurationBoundaryPoint configurationSign
  configurationTarget partitionWeight bulkPoints boundaryPoints frameMap chartValue separatedSet)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k K m : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}

/-- **A regular factor on the velocities of coordinates is continuous** at distinct points, the
bulk points off the boundary. -/
theorem continuousOn_value_frameMap {c : Fin K → P.M} {e : Fin m → P.N} (hi : G.incl = P.incl)
    (hη : IsSmoothOnTwoPoints P G.eta) {j : PointFactor n K m P.M P.N} (hj : j.IsRegular) :
    ContinuousOn (fun u => (j.value G (bulkPoints P c u)
        (boundaryPoints P e u)).compContinuousLinearMap (frameMap P c e u))
      {u : ConfigurationVector n K m | u ∈ configurationTarget c e ∧ ∀ v, u.1 v 0 ≠ 0} := by
  intro u₀ hu₀
  obtain ⟨s, -, hs, ⟨C⟩⟩ := _root_.BVBFV.exists_centring P c e hu₀.1.1 hu₀.1.2.1
  set A := {u : ConfigurationVector n K m | u ∈ configurationTarget c e ∧ ∀ v, u.1 v 0 ≠ 0}
  have hA : A ⊆ {u : ConfigurationVector n K m | ∀ v, u.1 v ∈ range (𝓡∂ (n + 1))} :=
    fun u hu v => extChartAt_target_subset_range (c v) (hu.1.1 v)
  have hmem : s ∩ A ∈ 𝓝[A] u₀ := inter_mem (nhdsWithin_mono _ hA hs) self_mem_nhdsWithin
  have hu₀s : u₀ ∈ s := mem_of_mem_nhdsWithin (hA hu₀) hs
  have hsep : s ∩ A ⊆ separatedSet C := fun u hu =>
    ⟨hu.1, hu.2.1.2.2.1, hu.2.1.2.2.2, hu.2.2⟩
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  have hc : ContinuousOn (fun u => (chartValue C G u j).compContinuousLinearMap (C.deriv u))
      (s ∩ A) :=
    ((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ)
      (E := ConfigurationVector n K m) (F := ConfigurationVector n K m) (G := ℝ)
      (ι := Fin j.degree)).comp_continuousOn (C.continuousOn_deriv.mono inter_subset_left)).clm_apply
        ((_root_.BVBFV.continuousOn_chartValue hη hj).mono hsep)
  refine (hc.congr fun u hu => ContinuousAlternatingMap.ext fun x => ?_).continuousWithinAt
    ⟨hu₀s, hu₀⟩
  exact _root_.BVBFV.chartValue_deriv hi hu.1 j x

/-- **The weight and sign of a product of charts are continuous.** -/
theorem continuousOn_pieceWeight (c : Fin K → P.M) (e : Fin m → P.N) :
    ContinuousOn (fun u : ConfigurationVector n K m =>
        partitionWeight (n := n) (c, e) (configurationBulkPoint c u)
            (configurationBoundaryPoint e u) *
          configurationSign P.orientation P.boundaryOrientation c (configurationBulkPoint c u) e
            (configurationBoundaryPoint e u))
      {u | (∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target) ∧
        ∀ b, u.2 b ∈ (extChartAt (𝓡 n) (e b)).target} := by
  intro u₀ hu₀
  obtain ⟨s, -, hs, ⟨C⟩⟩ := _root_.BVBFV.exists_centring P c e hu₀.1 hu₀.2
  set A := {u : ConfigurationVector n K m |
    (∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target) ∧
      ∀ b, u.2 b ∈ (extChartAt (𝓡 n) (e b)).target}
  have hA : A ⊆ {u : ConfigurationVector n K m | ∀ v, u.1 v ∈ range (𝓡∂ (n + 1))} :=
    fun u hu v => extChartAt_target_subset_range (c v) (hu.1 v)
  exact ((_root_.BVBFV.continuousOn_weightSign C) u₀ (mem_of_mem_nhdsWithin (hA hu₀) hs)
    ).mono_of_mem_nhdsWithin (nhdsWithin_mono _ hA hs)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] {oS : Manifold.Orientation (𝓡 n) S} {σ : S → P.N} {ε : ℝ}

/-- The differential of the map between two charts is continuous. -/
theorem IsSeamMap.continuousAt_seamTransitionDeriv {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {oN : Manifold.Orientation (𝓡 n) N} {σ : S → N} (h : IsSeamMap oS oN σ ε) {a : S} {b : N}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hb : σ ((extChartAt (𝓡 n) a).symm z) ∈ (extChartAt (𝓡 n) b).source) :
    ContinuousAt (seamTransitionDeriv σ a b) z := by
  set T := (extChartAt (𝓡 n) a).target ∩
    (extChartAt (𝓡 n) a).symm ⁻¹' (σ ⁻¹' (extChartAt (𝓡 n) b).source)
  have hT : IsOpen T := (continuousOn_extChartAt_symm a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) ((isOpen_extChartAt_source b).preimage h.smooth.continuous)
  have hf : ContDiffOn ℝ ∞ (seamTransition σ a b) T := (contMDiff_iff.1 h.smooth).2 a b
  exact ((hf.continuousOn_fderiv_of_isOpen hT (WithTop.coe_le_coe.2 le_top)).congr fun w hw =>
    ((h.hasFDerivAt_seamTransition hw.1 hw.2).fderiv).symm).continuousAt
      (hT.mem_nhds ⟨hz, hb⟩)

/-- **A regular factor on the velocities of the piece is continuous** at distinct points. -/
theorem continuousOn_value_seamFrame (h : IsSeamMap oS P.boundaryOrientation σ ε)
    (hi : G.incl = P.incl) (hη : IsSmoothOnTwoPoints P G.eta)
    {j : PointFactor n K (k + m) P.M P.N} (hj : j.IsRegular)
    (c : Fin K → P.M) (e : Fin k → S) (e' : Fin m → P.N) :
    ContinuousOn (fun z => (j.value G (configurationBulkPoint c z.2)
        (seamPoints σ e e' z)).compContinuousLinearMap (seamFrame σ c e e' z))
      (seamSeparated σ c e e') := by
  intro z₀ hz₀
  set b : Fin k → P.N := fun r => σ ((extChartAt (𝓡 n) (e r)).symm (z₀.1 r))
  set W := {z : PowerVector n k × ConfigurationVector n K m |
    ∀ r, σ ((extChartAt (𝓡 n) (e r)).symm (z.1 r)) ∈ (extChartAt (𝓡 n) (b r)).source}
  have hW : W ∈ 𝓝[seamSeparated σ c e e'] z₀ := by
    refine mem_nhdsWithin_of_mem_nhds ?_
    show ∀ᶠ z in 𝓝 z₀, ∀ r, σ ((extChartAt (𝓡 n) (e r)).symm (z.1 r)) ∈
      (extChartAt (𝓡 n) (b r)).source
    exact eventually_all.2 fun r => (h.smooth.continuous.continuousAt.comp
      ((continuousAt_extChartAt_symm'' (hz₀.1 r)).comp
        (f := fun z : PowerVector n k × ConfigurationVector n K m => z.1 r)
        ((continuous_apply r).comp continuous_fst).continuousAt)).eventually_mem
      ((isOpen_extChartAt_source (b r)).mem_nhds (mem_extChartAt_source (b r)))
  set A := {u : ConfigurationVector n K (k + m) |
    u ∈ configurationTarget c (Fin.append b e') ∧ ∀ v, u.1 v 0 ≠ 0}
  have hpts : ∀ z ∈ seamSeparated σ c e e' ∩ W,
      boundaryPoints P (Fin.append b e') (seamEmbed σ e b z) = seamPoints σ e e' z ∧
        seamEmbed σ e b z ∈ A := by
    intro z hz
    refine ⟨boundaryPoints_seamEmbed hz.2, ⟨fun v => hz.1.2.1 v, fun i => ?_, hz.1.2.2.2.1, ?_⟩,
      fun v => hz.1.2.2.2.2.2 v⟩
    · rw [seamEmbed, seamJoin_apply]
      induction i using Fin.addCases with
      | left r =>
        simp only [Fin.append_left]
        exact (extChartAt (𝓡 n) (b r)).map_source (hz.2 r)
      | right r =>
        simp only [Fin.append_right]
        exact hz.1.2.2.1 r
    · show Injective (boundaryPoints P (Fin.append b e') (seamEmbed σ e b z))
      rw [boundaryPoints_seamEmbed hz.2]
      exact hz.1.2.2.2.2.1
  have hz₀W : z₀ ∈ W := fun r => mem_extChartAt_source (b r)
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := seamSeparated σ c e e' ∩ W) ?_
    (inter_mem self_mem_nhdsWithin hW)
  have he : ContinuousOn (seamEmbed σ e b) (seamSeparated σ c e e' ∩ W) := fun z hz =>
    (h.hasFDerivAt_seamEmbed hz.1.1 hz.2).continuousAt.continuousWithinAt
  have hd : ContinuousOn (seamEmbedDeriv σ e b) (seamSeparated σ c e e' ∩ W) := by
    refine continuousOn_clm_apply.2 fun x => ?_
    refine seamJoin.continuous.comp_continuousOn (ContinuousOn.prodMk
      (continuousOn_pi.2 fun r => fun z hz => ?_) continuousOn_const)
    exact (((h.continuousAt_seamTransitionDeriv (hz.1.1 r) (hz.2 r)).comp
      (f := fun z : PowerVector n k × ConfigurationVector n K m => z.1 r)
      ((continuous_apply r).comp continuous_fst).continuousAt).clm_apply
        continuousAt_const).continuousWithinAt
  have hc : ContinuousOn (fun z => ((j.value G (bulkPoints P c (seamEmbed σ e b z))
      (boundaryPoints P (Fin.append b e') (seamEmbed σ e b z))).compContinuousLinearMap
        (frameMap P c (Fin.append b e') (seamEmbed σ e b z))).compContinuousLinearMap
          (seamEmbedDeriv σ e b z)) (seamSeparated σ c e e' ∩ W) :=
    ((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ)
      (E := PowerVector n k × ConfigurationVector n K m)
      (F := ConfigurationVector n K (k + m)) (G := ℝ) (ι := Fin j.degree)).comp_continuousOn
        hd).clm_apply ((continuousOn_value_frameMap hi hη hj).comp he fun z hz => (hpts z hz).2)
  refine (hc.congr fun z hz => ContinuousAlternatingMap.ext fun x => ?_).continuousWithinAt
    ⟨hz₀, hz₀W⟩
  show j.value G _ (seamPoints σ e e' z) _ = j.value G _ (boundaryPoints P (Fin.append b e') _) _
  rw [(hpts z hz).1]
  exact congrArg _ (funext fun i => (frameMap_seamEmbedDeriv hz.2 (x i)).symm)

end QuantisationTheory.BVBFV
