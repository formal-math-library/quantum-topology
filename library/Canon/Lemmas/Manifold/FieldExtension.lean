/-
Fields along a closed submanifold extend.
-/
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extension of fields along a closed submanifold

Near each of its points an embedded submanifold without boundary is a smooth retract of an open
set.  So a smooth vector field along a closed submanifold, not necessarily tangent to it, extends to
a smooth field on the manifold.

## Main results

* `Manifold.IsEmbeddedSubmanifold.exists_localRetraction`: the retractions.
* `Manifold.exists_contMDiff_extension`, `Manifold.exists_contMDiff_extension_mem_convex`: the
  extension of fields, also with values in convex sets.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace Manifold

section Retraction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] {i : M → X}

/-- Near each of its points an embedded submanifold has a smooth retraction. -/
theorem IsEmbeddedSubmanifold.exists_localRetraction
    (hi : IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i) (m₀ : M) :
    ∃ (U : Set X) (r : X → M), IsOpen U ∧ i m₀ ∈ U ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U ∧
      ∀ m, i m ∈ U → r (i m) = m := by
  obtain ⟨N, _, _, h⟩ := isImmersionAt_of_injective_mfderiv (n := ∞) (by simp)
    Filter.univ_mem hi.contMDiff.contMDiffOn (hi.injective_mfderiv m₀)
  set δ := h.domChart
  set χ := h.codChart
  have hsrc : ∀ a ∈ δ.source, i a ∈ χ.source := fun a ha => h.source_subset_preimage_source ha
  have hw : ∀ a ∈ δ.source, h.equiv.symm (χ (i a)) = (δ a, 0) := fun a ha => by
    have := h.writtenInCharts (show δ a ∈ (h.domChart.extend 𝓘(ℝ, F)).target by
      simpa using δ.map_source ha)
    simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.comp_apply,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, id_eq] at this
    rw [δ.left_inv ha] at this
    exact (ContinuousLinearEquiv.symm_apply_eq _).2 this
  obtain ⟨O, hO, hOi⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 δ.open_source
  have hV : IsOpen {v | (h.equiv.symm v).1 ∈ δ.target} :=
    δ.open_target.preimage (continuous_fst.comp h.equiv.symm.continuous)
  have hm : ∀ m, i m ∈ O → m ∈ δ.source := fun m hm => hOi ▸ hm
  refine ⟨O ∩ (χ.source ∩ χ ⁻¹' {v | (h.equiv.symm v).1 ∈ δ.target}),
    fun x => δ.symm (h.equiv.symm (χ x)).1, hO.inter (χ.isOpen_inter_preimage hV), ?_, ?_, ?_⟩
  · have h0 := h.mem_domChart_source
    refine ⟨(hOi.symm ▸ h0 : m₀ ∈ i ⁻¹' O), hsrc m₀ h0, ?_⟩
    change (h.equiv.symm (χ (i m₀))).1 ∈ δ.target
    rw [hw m₀ h0]
    exact δ.map_source h0
  · refine (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
      (((contDiff_fst.comp h.equiv.symm.contDiff).contMDiff).comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mono
          fun x hx => hx.2.1)) fun x hx => hx.2.2
  · intro m hmU
    change δ.symm (h.equiv.symm (χ (i m))).1 = m
    rw [hw m (hm m hmU.1)]
    exact δ.left_inv (hm m hmU.1)

end Retraction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SigmaCompactSpace X] {M : Type*} [TopologicalSpace M] [ChartedSpace G M] {i : M → X}

/-- **Extension of fields with values in convex sets.**  Smooth fields near the points of a closed
submanifold, with values in given convex sets, are joined to a smooth vector field with such values
if the submanifold has smooth retractions near its points. -/
theorem exists_contMDiff_extension_mem_convex (hi : Continuous i) (hc : IsClosed (range i))
    (hr : ∀ m₀, ∃ (U : Set X) (r : X → M), IsOpen U ∧ i m₀ ∈ U ∧ ContMDiffOn I J ∞ r U ∧
      ∀ m, i m ∈ U → r (i m) = m) {t : M → Set E} (ht : ∀ m, Convex ℝ (t m))
    (h : ∀ m₀, ∃ v : M → E, ∀ᶠ m in 𝓝 m₀,
      ContMDiffAt J I.tangent ∞ (fun m => (⟨i m, v m⟩ : TangentBundle I X)) m ∧ v m ∈ t m) :
    ∃ V : ∀ x : X, TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I X)) ∧ ∀ m, V (i m) ∈ t m := by
  have hconv : ∀ x, Convex ℝ {u : TangentSpace I x | ∀ m, i m = x → (u : E) ∈ t m} :=
    fun x u hu w hw a b ha hb hab m hm => ht m (hu m hm) (hw m hm) ha hb hab
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := (⊤ : ℕ∞))
    (F_fiber := E) (TangentSpace I : X → Type _) _ hconv fun x₀ => by
      by_cases hx₀ : x₀ ∈ range i
      · obtain ⟨m₀, rfl⟩ := hx₀
        obtain ⟨U, r, hU, hmU, hrU, hri⟩ := hr m₀
        obtain ⟨v, hv⟩ := h m₀
        obtain ⟨N, hN, hNo, hmN⟩ := eventually_nhds_iff.1 hv
        set e := trivializationAt E (TangentSpace I) (i m₀)
        have hUN : IsOpen (U ∩ r ⁻¹' N) := hrU.continuousOn.isOpen_inter_preimage hU hNo
        have hv' : ContMDiffOn I I.tangent ∞
            (fun x => (⟨i (r x), v (r x)⟩ : TangentBundle I X)) (U ∩ r ⁻¹' N) :=
          ContMDiffOn.comp (t := N) (fun m hm => (hN m hm).1.contMDiffWithinAt)
            (hrU.mono inter_subset_left) fun x hx => hx.2
        have hO : IsOpen (U ∩ r ⁻¹' N ∩ (fun x => i (r x)) ⁻¹' e.baseSet ∩ e.baseSet) :=
          ((hi.comp_continuousOn (hrU.continuousOn.mono inter_subset_left)).isOpen_inter_preimage
            hUN e.open_baseSet).inter e.open_baseSet
        have hm₀ : i m₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
        refine ⟨_, hO.mem_nhds ⟨⟨⟨hmU, ?_⟩, ?_⟩, hm₀⟩,
          fun x => e.symm x (e ⟨i (r x), v (r x)⟩).2, ?_, ?_⟩
        · rwa [mem_preimage, hri m₀ hmU]
        · rwa [mem_preimage, hri m₀ hmU]
        · refine (e.contMDiffOn_section_iff hO inter_subset_right).2 ?_
          refine (contMDiff_snd.comp_contMDiffOn (e.contMDiffOn.comp
            (hv'.mono fun x hx => hx.1.1) fun x hx => e.mem_source.2 hx.1.2)).congr fun x hx => ?_
          change (e ⟨x, e.symm x (e ⟨i (r x), v (r x)⟩).2⟩).2 = (e ⟨i (r x), v (r x)⟩).2
          rw [e.apply_mk_symm hx.2]
        · rintro x ⟨⟨⟨hxU, hxN⟩, hxe⟩, hx⟩ m rfl
          change e.symm (i m) (e ⟨i (r (i m)), v (r (i m))⟩).2 ∈ t m
          rw [mem_preimage, hri m hxU] at hxN
          rw [hri m hxU]
          exact (e.symm_apply_apply_mk hx (v m)).symm ▸ (hN m hxN).2
      · exact ⟨(range i)ᶜ, hc.isOpen_compl.mem_nhds hx₀, fun _ => 0,
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn,
          fun x hx m hm => (hx ⟨m, hm⟩).elim⟩
  exact ⟨s, s.contMDiff, fun m => hs (i m) m rfl⟩

/-- **Extension of fields.**  A smooth field along a closed submanifold that has smooth retractions
near its points extends to a smooth vector field. -/
theorem exists_contMDiff_extension (hc : IsClosed (range i))
    (hr : ∀ m₀, ∃ (U : Set X) (r : X → M), IsOpen U ∧ i m₀ ∈ U ∧ ContMDiffOn I J ∞ r U ∧
      ∀ m, i m ∈ U → r (i m) = m) {v : M → E}
    (hv : ContMDiff J I.tangent ∞ fun m => (⟨i m, v m⟩ : TangentBundle I X)) :
    ∃ V : ∀ x : X, TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I X)) ∧ ∀ m, V (i m) = v m :=
  exists_contMDiff_extension_mem_convex
    ((FiberBundle.continuous_proj E (TangentSpace I)).comp hv.continuous) hc hr
    (t := fun m => {v m}) (fun _ => convex_singleton _)
    fun _ => ⟨v, .of_forall fun m => ⟨hv m, rfl⟩⟩

end Manifold
