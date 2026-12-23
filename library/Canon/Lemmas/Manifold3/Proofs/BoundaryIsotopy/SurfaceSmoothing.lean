/-
Embeddings of surfaces with boundary into surfaces without, made smooth relative to the boundary.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Topology.RelativeSmoothing
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.BoundaryGerm
import Canon.Lemmas.FurtherProofs.BorderedMoves.RelativeSmoothing
import Canon.Lemmas.TopManifold.Basic.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Smoothing of surfaces in surfaces

An embedding of a compact surface with boundary into a surface without boundary is isotopic to a
smooth one, and the smooth one can be prescribed near the boundary.

## Main results

* `Manifold3.exists_immersion_of_eventually`: the smooth embedding, if the given one is smooth near
  the boundary.
* `Manifold3.exists_immersion_of_germ`: the general case.
-/

open Set Filter Function Topology BorderedFloer
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  [IsManifold (𝓡 2) ∞ B]

/-- An embedding of a surface with boundary that is smooth near the boundary is made smooth. -/
theorem exists_immersion_of_eventually {d₀ : S → B} (hd₀ : Continuous d₀) (hinj : Injective d₀)
    {U : Set S} (hU : IsOpen U) (hbU : (𝓡∂ 2).boundary S ⊆ U)
    (hs : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ d₀ U)
    (hs' : ∀ x ∈ U, Injective (mfderiv (𝓡∂ 2) (𝓡 2) d₀ x)) :
    ∃ e : S ≃ₜ S, Canon.IsIsotopicToIdRel ((𝓡∂ 2).boundary S) e ∧
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (d₀ ∘ e) ∧
      (∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) (d₀ ∘ e) x)) ∧
      ∀ x ∈ (𝓡∂ 2).boundary S, e =ᶠ[𝓝 x] id := by
  obtain ⟨N, _, _, _, _, ι, hι, hιe, hιr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 2) S
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
  have hfc := hd₀.comp hιe.continuous
  have hfi := hinj.comp hιe.injective
  have hf : IsOpenEmbedding (d₀ ∘ ι) := .of_continuous_injective_isOpenMap hfc hfi
    (TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := 2)
      (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩) (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩)
      hfc hfi)
  let W : TopologicalSpace.Opens B := ⟨range (d₀ ∘ ι), hf.isOpen_range⟩
  let b : N ≃ₜ W := hf.isEmbedding.toHomeomorph
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) N
  -- a compact neighbourhood of the boundary
  obtain ⟨A, hA, hbA, hAU⟩ := exists_compact_between
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)).isCompact hU hbU
  have hreg : ∀ x, ι x ∈ U → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (d₀ ∘ ι) x := fun x hx => by
    have hd := (hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hi : Injective (mfderiv (𝓡 2) (𝓡 2) (d₀ ∘ ι) x) := by
      rw [mfderiv_comp x hd ((hι x).mdifferentiableAt (by simp))]
      refine (hs' _ hx).comp ?_
      rw [← (hι x).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((hι x).mfderivToContinuousLinearEquiv (by simp)).injective
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem ((hU.preimage hιe.continuous).mem_nhds hx) fun y hy =>
        (hs.contMDiffAt (hU.mem_nhds hy)).comp y (hι y).contMDiffAt)
      ⟨hi, (LinearMap.injective_iff_surjective (f := ((show EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡 2) (𝓡 2) (d₀ ∘ ι) x) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))).1 hi⟩
  obtain ⟨T, Q, hQ, hT, hTb, hT0, hTQ, hTd⟩ :=
    exists_compact_motion_localDiffeomorphAt (J := 𝓡 2) b (K := ι ⁻¹' A)
      (C := ι ⁻¹' (interior A)ᶜ) (hA.isClosed.preimage hιe.continuous)
      (fun x hx => Manifold.isLocalDiffeomorphAt_of_comp_left (j := (Subtype.val : W → B))
        Subtype.val_injective (Manifold.isLocalDiffeomorph_subtype_val W _) (hreg x (hAU hx)))
      (hιe.isInducing.isCompact_preimage' isOpen_interior.isClosed_compl.isCompact
        fun x hx => by
          rw [hιr, ← ModelWithCorners.compl_boundary]
          exact fun h => hx (hbA h))
      (fun x _ => by
        obtain ⟨c, hc⟩ := Port.exists_complexChart x
        obtain ⟨V, hV, -, hVc⟩ := local_compact_nhds (c.open_source.mem_nhds hc)
        let e := c.toOpenPartialHomeomorph.restrOpen (interior V) isOpen_interior
        exact ⟨{ toPartialEquiv := e.toPartialEquiv
                 open_source := e.open_source
                 open_target := e.open_target
                 contMDiffOn_toFun := c.contMDiffOn_toFun.mono fun _ h => h.1
                 contMDiffOn_invFun := c.contMDiffOn_invFun.mono fun _ h => h.1 },
          ⟨hc, mem_interior_iff_mem_nhds.2 hV⟩,
          hVc.of_isClosed_subset isClosed_closure (closure_minimal
            (fun _ h => interior_subset h.2) hVc.isClosed)⟩)
      fun x _ => Port.exists_complexChart (b x)
  obtain ⟨H, hH, hHg, hHout⟩ := exists_motion_extend hιe hT hTb hQ hTQ
  have hbQ : ∀ x ∈ (𝓡∂ 2).boundary S, x ∉ ι '' Q := by
    rintro _ hx ⟨y, -, rfl⟩
    have hy : ι y ∈ (𝓡∂ 2).interior S := hιr ▸ mem_range_self y
    exact (ModelWithCorners.disjoint_interior_boundary.le_bot ⟨hy, hx⟩).elim
  have hfix : ∀ x ∈ (𝓡∂ 2).boundary S, H 1 =ᶠ[𝓝 x] id := fun x hx =>
    eventually_of_mem ((hQ.image hιe.continuous).isClosed.isOpen_compl.mem_nhds (hbQ x hx))
      (hHout 1)
  have hloc : ∀ x : N, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ (d₀ ∘ H 1) (ι x) := fun x => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (hι x) ?_
    have h := (hTd x ((em (ι x ∈ A)).imp id fun h h' => h (interior_subset h'))).comp
      (K := 𝓡 2) (P := B) (Manifold.isLocalDiffeomorph_subtype_val W _)
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h
      (Eventually.of_forall fun y => congrArg d₀ (hHg 1 y).symm)
  have hcase : ∀ x, x ∈ (𝓡∂ 2).boundary S ∨ ∃ y, ι y = x := fun x =>
    or_iff_not_imp_left.2 fun h => by
      rwa [← mem_compl_iff, ModelWithCorners.compl_boundary, ← hιr] at h
  refine ⟨H 1, .of_bijective (fun t => H t) hH (fun t => (H t).bijective) (fun x => ?_)
    (fun _ => rfl) fun t x hx => hHout t x (hbQ x hx), fun x => ?_, fun x => ?_, hfix⟩
  · rcases hcase x with hx | ⟨y, rfl⟩
    · exact hHout 0 x (hbQ x hx)
    · rw [hHg, hT0]
  · rcases hcase x with hx | ⟨y, rfl⟩
    · exact (hs.contMDiffAt (hU.mem_nhds (hbU hx))).congr_of_eventuallyEq
        ((hfix x hx).fun_comp d₀)
    · exact (hloc y).contMDiffAt
  · rcases hcase x with hx | ⟨y, rfl⟩
    · rw [((hfix x hx).fun_comp d₀).mfderiv_eq]
      exact hs' x (hbU hx)
    · rw [← (hloc y).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((hloc y).mfderivToContinuousLinearEquiv (by simp)).injective

/-- **Smoothing relative to the boundary.**  An embedding `d₀` of a compact surface with boundary
in a surface without boundary is isotopic, fixing the boundary, to a smooth one with the same image.
Near the boundary the smooth one is a given immersion `δ`. -/
theorem exists_immersion_of_germ [T2Space B] {d₀ : S → B} (hd₀ : Continuous d₀)
    (hinj : Injective d₀) {U : Set S} (hU : IsOpen U) (hbU : (𝓡∂ 2).boundary S ⊆ U) {δ : S → B}
    (hδ : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ δ U)
    (hδ' : ∀ x ∈ U, Injective (mfderiv (𝓡∂ 2) (𝓡 2) δ x)) (hmem : ∀ x ∈ U, δ x ∈ range d₀)
    (heq : ∀ x ∈ (𝓡∂ 2).boundary S, δ x = d₀ x) :
    ∃ (d : S → B) (e : S ≃ₜ S), Canon.IsIsotopicToIdRel ((𝓡∂ 2).boundary S) e ∧
      (∀ x, d x = d₀ (e x)) ∧ ContMDiff (𝓡∂ 2) (𝓡 2) ∞ d ∧
      (∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) d x)) ∧
      ∀ x ∈ (𝓡∂ 2).boundary S, d =ᶠ[𝓝 x] δ := by
  rcases isEmpty_or_nonempty S with _ | _
  · exact ⟨d₀, Homeomorph.refl S, Canon.isIsotopicToIdRel_refl _, fun _ => rfl,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  have hbd := TopManifold.boundary_eq_modelBoundary (n := 2) (X := S)
  have hbc : IsCompact ((𝓡∂ 2).boundary S) :=
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)).isCompact
  have hδc : ∀ x ∈ U, ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ δ x := fun x hx =>
    hδ.contMDiffAt (hU.mem_nhds hx)
  -- the given immersion is injective near the boundary
  obtain ⟨V, hV, hVi⟩ := Set.InjOn.exists_mem_nhdsSet (f := δ) (s := (𝓡∂ 2).boundary S)
    (fun x hx y hy h => hinj (by rwa [← heq x hx, ← heq y hy])) hbc
    (fun x hx => (hδc x (hbU hx)).continuousAt) fun x hx =>
      Manifold.exists_mem_nhds_injOn_of_injective_mfderiv ((hδc x (hbU hx)).of_le (by simp))
        (hδ' x (hbU hx))
  obtain ⟨V', hV', hbV', hV'V⟩ := mem_nhdsSet_iff_exists.1 hV
  have hcl := hd₀.isClosedEmbedding hinj
  have hg : ∀ x ∈ U, d₀ (invFun d₀ (δ x)) = δ x := fun x hx => invFun_eq (hmem x hx)
  obtain ⟨e, he, heg⟩ := TopManifold.exists_homeomorph_eventuallyEq_boundary (n := 2) (X := S)
    (U := V' ∩ U) (g := invFun d₀ ∘ δ)
    (TopManifold.isTopologicalManifold_of_compactSpace fun x => ⟨chartAt _ x, mem_chart_source _ x⟩)
    (hV'.inter hU) (hbd ▸ subset_inter hbV' hbU)
    (hcl.isInducing.continuousOn_iff.2 ((hδ.continuousOn.mono inter_subset_right).congr
      fun x hx => hg x hx.2))
    (fun x hx y hy h => hVi (hV'V hx.1) (hV'V hy.1) (by
      rw [← hg x hx.2, ← hg y hy.2]
      exact congrArg d₀ h))
    fun x hx => hinj (by
      rw [hbd] at hx
      exact (hg x (hbU hx)).trans (heq x hx))
  rw [hbd] at he heg
  have hed : ∀ x ∈ (𝓡∂ 2).boundary S, d₀ ∘ e =ᶠ[𝓝 x] δ := fun x hx => by
    filter_upwards [heg x hx, hU.mem_nhds (hbU hx)] with y hy hyU
    exact (congrArg d₀ hy).trans (hg y hyU)
  obtain ⟨e', he', hs, hs', heq'⟩ := exists_immersion_of_eventually (d₀ := d₀ ∘ e)
    (U := {x | d₀ ∘ e =ᶠ[𝓝 x] δ} ∩ U) (hd₀.comp e.continuous) (hinj.comp e.injective)
    (isOpen_setOfPred_eventually_nhds.inter hU) (fun x hx => ⟨hed x hx, hbU hx⟩)
    (fun x hx => ((hδc x hx.2).congr_of_eventuallyEq hx.1).contMDiffWithinAt)
    fun x hx => by
      rw [hx.1.mfderiv_eq]
      exact hδ' x hx.2
  refine ⟨d₀ ∘ e ∘ e', e'.trans e, he'.trans he, fun _ => rfl, hs, hs', fun x hx => ?_⟩
  have h := heq' x hx
  exact (h.fun_comp (d₀ ∘ e)).trans (hed x hx)

end Manifold3
