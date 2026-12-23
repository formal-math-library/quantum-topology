/-
Generic paths on a balanced diagram are residual in every small open set of structures.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Deformation
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.FloerAnalysis.Stab.PushPath
import Canon.Lemmas.Sutured.GenericPaths
import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Generic paths on a balanced diagram and residual sets

The open set of structures near the complex structure from which a generic path is taken may be
replaced by any smaller one: the paths inside the smaller set are open among all, and the property
holds for a residual set of them.

## Main result

* `Sutured.SurfaceFloerData.holdsForGenericPath_iff_residual`: a property holds for a generic path
  if and only if it holds off a meagre set of paths in every small open set of structures.
-/

open Filter Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

namespace Sutured.SurfaceFloerData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))

/-- Inside an open set of structures, a property of the paths of the data holds on a dense
countable intersection of open sets of nearly symmetric paths if and only if it holds for a
residual set of the paths of the data. -/
theorem model_iff_residual {U : Set (EndomorphismField 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct)}
    (hU : IsOpen U) {P : T.Path → Prop} :
    (HoldsForGenericPath.model SymmetricProductSpace.mk T.nearDiagonal T.metric (T.structures ∩ U)
      fun J => ∃ p : T.Path, EqOn p.1 J (Icc 0 1) ∧ P p) ↔
      ∀ᶠ J in residual {J : T.Path // ∀ s ∈ Icc (0 : ℝ) 1, J.1 s ∈ U}, P J.1 := by
  set N := nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
    (T.structures ∩ U)
  have hN (J : N) : J.1 ∈ nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
      T.structures := ⟨J.2.1, fun s hs => (J.2.2 s hs).1⟩
  let i (J : {J : T.Path // ∀ s ∈ Icc (0 : ℝ) 1, J.1 s ∈ U}) : N :=
    ⟨J.1.1, J.1.2.1.1, fun s hs => ⟨J.1.2.1.2 s hs, J.2 s hs⟩⟩
  have hi : Topology.IsInducing i := (Topology.IsInducing.subtypeVal.comp
    Topology.IsInducing.subtypeVal).codRestrict fun J => (i J).2
  choose c hc using fun J : N => (T.existsUnique_path_eqOn (hN J)).exists
  let k (J : N) : {J : T.Path // ∀ s ∈ Icc (0 : ℝ) 1, J.1 s ∈ U} :=
    ⟨c J, fun s hs => by rw [hc J hs]; exact (J.2.2 s hs).2⟩
  have hik (J : N) : Inseparable (i (k J)) J :=
    (subtype_inseparable_iff _ _).2 (nhds_eq_of_eqOn_Icc (hc J))
  have hki (J) : k (i J) = J :=
    Subtype.ext ((T.existsUnique_path_eqOn (hN (i J))).unique (hc _) fun _ _ => rfl)
  have hk : Continuous k := hi.continuous_iff.2 <| continuous_def.2 fun O hO => by
    rwa [show (i ∘ k) ⁻¹' O = O from Set.ext fun J => (hik J).mem_open_iff hO]
  constructor
  · rintro ⟨G, hG, hd, hP⟩
    filter_upwards [residual_of_dense_Gδ (hG.preimage hi.continuous)
      (Stab.dense_preimage_of_inverse hk hik (fun J => .of_eq (hki J)) hG hd)] with J hJ
    obtain ⟨p, hp, hPp⟩ := hP _ hJ
    rwa [(T.existsUnique_path_eqOn (hN (i J))).unique (fun _ _ => rfl) hp]
  · intro h
    have hk' : IsOpenMap k := fun O hO => by
      rw [show k '' O = i ⁻¹' O from Set.ext fun J => ⟨?_, fun hJ => ⟨_, hJ, hki J⟩⟩]
      · exact hO.preimage hi.continuous
      · rintro ⟨J, hJ, rfl⟩
        exact ((hik J).mem_open_iff hO).2 hJ
    have : BaireSpace N := by
      have := T.baireSpace_nearlySymmetricPaths
      have hsub : N ⊆ _ := fun J hJ => hN ⟨J, hJ⟩
      have e : Topology.IsOpenEmbedding (inclusion hsub) := by
        refine ⟨.inclusion _, ?_⟩
        rw [range_inclusion]
        convert AnalyticBridge.isOpen_setOf_forall_mem (fun J (hJ : J ∈ nearlySymmetricPaths
          SymmetricProductSpace.mk T.nearDiagonal T.metric T.structures) => hJ.1.1) hU using 1
        exact Set.ext fun J => ⟨fun h s hs => (h.2 s hs).2, fun h =>
          ⟨J.2.1, fun s hs => ⟨J.2.2 s hs, h s hs⟩⟩⟩
      exact e.baireSpace
    obtain ⟨G, hG, hd, hGP⟩ := eventually_residual.1
      ((tendsto_residual_of_isOpenMap hk hk').eventually h)
    exact ⟨G, hG, hd, fun J hJ => ⟨c J, hc J, hGP J hJ⟩⟩

/-- **Generic paths are residual.**  A property holds for a generic path near the complex structure
if and only if, in every small enough open set `U` of structures, it holds for a residual set of
the paths inside `U`. -/
theorem holdsForGenericPath_iff_residual {P : T.Path → Prop} :
    T.HoldsForGenericPath P ↔
      ∀ᶠ U : Set (EndomorphismField 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct) in
          (𝓝 (complexStructure D.SymProduct)).smallSets,
        IsOpen U → ∀ᶠ J in residual {J : T.Path // ∀ s ∈ Icc (0 : ℝ) 1, J.1 s ∈ U}, P J.1 := by
  constructor
  · rintro ⟨U, hU, h0, hG⟩
    refine eventually_smallSets.2 ⟨U, hU.mem_nhds h0, fun W hW hWo => ?_⟩
    have hsub : {J : T.Path | ∀ s ∈ Icc (0 : ℝ) 1, J.1 s ∈ W} ⊆
      {J : T.Path | ∀ s ∈ Icc (0 : ℝ) 1, J.1 s ∈ U} := fun J hJ s hs => hW (hJ s hs)
    have ho : IsOpen {J : T.Path | ∀ s ∈ Icc (0 : ℝ) 1, J.1 s ∈ W} :=
      AnalyticBridge.isOpen_setOf_forall_mem (fun J (hJ : J ∈ T.paths) => hJ.1.1.1) hWo
    have e : Topology.IsOpenEmbedding (inclusion hsub) :=
      ⟨.inclusion hsub, by rw [range_inclusion]; exact ho.preimage continuous_subtype_val⟩
    exact (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually
      ((T.model_iff_residual hU).1 hG)
  · intro h
    obtain ⟨W, hW, h⟩ := eventually_smallSets.1 h
    exact ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.2 hW,
      (T.model_iff_residual isOpen_interior).2 (h _ interior_subset isOpen_interior)⟩

end Sutured.SurfaceFloerData
