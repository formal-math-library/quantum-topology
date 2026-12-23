/-
The completion of the cyclic cover of a degree along a flat sphere in the interior.
-/
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionOriented
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreeCover

/-!
# The completion of the cover of a degree

Let `S` be a closed connected flat surface in the interior of a compact oriented four-manifold,
near every point of which some loop of the complement has degree one.  The completion of the
cyclic cover of the degree is a compact connected oriented manifold, the branch set is again
such a surface, and loops of degree one upstairs run near all of its points.

## Main results

* `FarTopology.CG.DegreeCover.isTotallyBranched`: total branching.
* `FarTopology.CG.DegreeCover.completionPiece`: the completion as a manifold with a surface.
* `FarTopology.CG.DegreeCover.nonempty_orientation_completion`: it is orientable.
* `FarTopology.CG.DegreeCover.exists_complDegree`: the degree off the branch set.
-/

open Set Topology AlgebraicTopology TopManifold CassonGordon SingularSimplex
open CategoryTheory Simplicial Opposite

noncomputable section

namespace FarTopology.CG.DegreeCover

variable {X : Type} [TopologicalSpace X] {S : Set X} {a : singularCochain ↥Sᶜ ℤ 1} {n : ℕ}
  (C : DegreeCover a n)

/-- Loops of degree one near every point of the surface branch the cover totally. -/
theorem isTotallyBranched [NeZero n]
    (hmer : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ (y : ↥Sᶜ) (γ : Path y y),
      (∀ t, (γ t : X) ∈ U) ∧ a (ofPath γ) = 1) :
    IsTotallyBranched C.proj C.deck := by
  refine ⟨C.proj_deck, C.exists_zpow_deck_eq, fun x hx U hU => ?_⟩
  obtain ⟨y, γ, hγU, hγ⟩ := hmer x hx U hU
  obtain ⟨⟨z, hz⟩⟩ := (Nat.card_pos_iff.1 ((C.card_fiber y).symm ▸ NeZero.pos n)).1
  exact ⟨z, C.joinedIn_deck γ hγ (B := Subtype.val ⁻¹' U) hγU hz⟩

/-- **The completion with its surface.**  The completion is a compact connected manifold whose
boundary lies over the boundary; the branch set is a closed connected flat surface off it. -/
theorem completionPiece [CompactSpace X] [PathConnectedSpace ↥Sᶜ] [NeZero n]
    (hX : IsTopologicalManifold 4 X) (hS : IsClosed S) (hne : S.Nonempty)
    (hSc : IsPreconnected S) (hflat : ∀ x ∈ S, HasFlatChartAt 4 2 S x)
    (ha : a ∈ singularCocyclesB ℤ ↥Sᶜ ℤ 1)
    (hmer : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ (y : ↥Sᶜ) (γ : Path y y),
      (∀ t, (γ t : X) ∈ U) ∧ a (ofPath γ) = 1) :
    IsTopologicalManifold 4 (Completion C.proj) ∧ CompactSpace (Completion C.proj) ∧
      PathConnectedSpace C.E ∧ ConnectedSpace (Completion C.proj) ∧
      (∀ v, v ∈ boundary 4 (Completion C.proj) ↔ Completion.proj v ∈ boundary 4 X) ∧
      IsClosed (Completion.proj (p := C.proj) ⁻¹' S) ∧
      IsPreconnected (Completion.proj (p := C.proj) ⁻¹' S) ∧
      (∀ v ∈ Completion.proj (p := C.proj) ⁻¹' S,
        HasFlatChartAt 4 2 (Completion.proj (p := C.proj) ⁻¹' S) v) ∧
      Disjoint (Completion.proj (p := C.proj) ⁻¹' S) (boundary 4 (Completion C.proj)) := by
  have := hX.t2Space
  have hb := C.isTotallyBranched hmer
  have hn := NeZero.pos n
  have hprop : IsProperSubmanifold 4 2 S := ⟨by norm_num, hS, fun x hx => Or.inl (hflat x hx)⟩
  have hT2 : T2Space C.E := C.isCoveringMap.t2Space
  have : T2Space (Completion C.proj) := Completion.t2Space
  have hcomp : CompactSpace (Completion C.proj) := compactSpace_completion hS C.isCoveringMap
    fun y => (Nat.card_pos_iff.1 (by rw [C.card_fiber y]; exact hn)).2
  have hE : PathConnectedSpace C.E := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, γ, -, hγ⟩ := hmer x hx univ Filter.univ_mem
    exact C.pathConnectedSpace ha γ hγ
  have hbd := hb.mem_boundary_iff C.isCoveringMap hn C.card_fiber hX hprop
  refine ⟨hb.isTopologicalManifold C.isCoveringMap hn C.card_fiber hX hprop, hcomp, hE, ?_, hbd,
    hS.preimage Completion.continuous_proj, ?_, fun v hv => ?_,
    disjoint_left.2 fun v hv hv' => ?_⟩
  · have hd := hb.denseRange_ofCover
    have hr : IsConnected (closure (range (Completion.ofCover (p := C.proj)))) :=
      (isConnected_range
        (Completion.isOpenEmbedding_ofCover C.proj.continuous).continuous).closure
    rw [hd.closure_range] at hr
    exact connectedSpace_iff_univ.2 hr
  · -- the branch set is a copy of the surface
    have : CompactSpace ↥(Completion.proj (p := C.proj) ⁻¹' S) :=
      isCompact_iff_compactSpace.1 (hS.preimage Completion.continuous_proj).isCompact
    let f : ↥(Completion.proj (p := C.proj) ⁻¹' S) → ↥S := fun v => ⟨Completion.proj v.1, v.2⟩
    have hf : IsHomeomorph f := isHomeomorph_iff_continuous_bijective.2
      ⟨(Completion.continuous_proj.comp continuous_subtype_val).subtype_mk _,
        fun v w h => Subtype.ext (by
          rw [Completion.eq_ofBranch_of_proj_mem v.2, Completion.eq_ofBranch_of_proj_mem w.2]
          exact congrArg Completion.ofBranch h),
        fun z => ⟨⟨Completion.ofBranch z, z.2⟩, rfl⟩⟩
    have : PreconnectedSpace ↥S := isPreconnected_iff_preconnectedSpace.1 hSc
    have h := isPreconnected_range
      (continuous_subtype_val.comp (hf.homeomorph f).symm.continuous)
    rwa [range_comp, (hf.homeomorph f).symm.surjective.range_eq, image_univ,
      Subtype.range_coe] at h
  · rw [Completion.eq_ofBranch_of_proj_mem hv]
    exact hb.hasFlatChartAt C.isCoveringMap hn C.card_fiber _ (hflat _ hv)
  · obtain ⟨Φ, hΦ, -⟩ := hflat _ hv
    exact notMem_boundary_of_mem_source Φ hΦ ((hbd v).1 hv')

/-- **The completion is orientable.** -/
theorem nonempty_orientation_completion [CompactSpace X] [NeZero n]
    (hX : IsTopologicalManifold 4 X) (o : Orientation 4 X) (hS : IsClosed S)
    (hflat : ∀ x ∈ S, HasFlatChartAt 4 2 S x)
    (hmer : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ (y : ↥Sᶜ) (γ : Path y y),
      (∀ t, (γ t : X) ∈ U) ∧ a (ofPath γ) = 1) :
    Nonempty (Orientation 4 (Completion C.proj)) :=
  (C.isTotallyBranched hmer).nonempty_orientation C.isCoveringMap (NeZero.pos n) C.card_fiber hX
    ⟨by norm_num, hS, fun x hx => Or.inl (hflat x hx)⟩ o

/-- **The degree off the branch set.**  The complement of the branch set is the cover; the degree
there is a cocycle, and loops of degree one run near every point of the branch set. -/
theorem exists_complDegree [NeZero n] (ha : a ∈ singularCocyclesB ℤ ↥Sᶜ ℤ 1)
    (hmer : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ (y : ↥Sᶜ) (γ : Path y y),
      (∀ t, (γ t : X) ∈ U) ∧ a (ofPath γ) = 1) :
    ∃ (h : C.E ≃ₜ ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ)
      (dS : singularCochain ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ ℤ 1),
      (∀ z, (h z : Completion C.proj) = Completion.ofCover z) ∧
      dS ∈ singularCocyclesB ℤ ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ ℤ 1 ∧
      (∀ e, dS (singularSimplexMap 1 (h : C(C.E, ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ)) e) =
        C.degree e) ∧
      ∀ v ∈ Completion.proj (p := C.proj) ⁻¹' S, ∀ U ∈ 𝓝 v,
        ∃ (y : ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ) (γ : Path y y),
          (∀ t, (γ t : Completion C.proj) ∈ U) ∧ dS (ofPath γ) = 1 := by
  let g : C.E → ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ := fun z =>
    ⟨Completion.ofCover z, (C.proj z).2⟩
  have hι := Completion.isOpenEmbedding_ofCover (p := ⇑C.proj) C.proj.continuous
  have hg : IsEmbedding g :=
    IsEmbedding.of_comp (hι.continuous.subtype_mk _) continuous_subtype_val hι.isEmbedding
  let h : C.E ≃ₜ ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ :=
    hg.toHomeomorphOfSurjective fun v => by
      obtain ⟨z, hz⟩ := Completion.exists_ofCover_of_proj_notMem v.2
      exact ⟨z, Subtype.ext hz⟩
  refine ⟨h, _, fun z => rfl, (singularCocycleMap ℤ ℤ 1
    (h.symm : C(↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ, C.E)) ⟨_, C.degree_mem⟩).2,
    fun e => ?_, fun v hv U hU => ?_⟩
  · show C.degree (singularSimplexMap 1 _ (singularSimplexMap 1 _ e)) = C.degree e
    congr 1
    exact ext_toMap fun s => by
      rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_singularSimplexMap,
        ContinuousMap.comp_apply]
      exact h.symm_apply_apply _
  rw [Completion.eq_ofBranch_of_proj_mem hv, Completion.nhds_ofBranch] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨y, γ, hγV, hγ⟩ := hmer _ hv V hV
  -- the loop run through `n` times
  have hmul : ∀ k : ℕ, ∃ δ : Path y y, (∀ t, (δ t : X) ∈ V) ∧ a (ofPath δ) = k := by
    intro k
    induction k with
    | zero =>
      exact ⟨Path.refl y, fun _ => by simpa using hγV 0, by
        rw [SingularCochain.map_ofPath_refl ((singularCocycles_one_eq ℤ ↥Sᶜ ℤ).le ha)]; rfl⟩
    | succ k ih =>
      obtain ⟨δ, hδV, hδ⟩ := ih
      refine ⟨δ.trans γ, fun t => ?_, ?_⟩
      · have ht : δ.trans γ t ∈ range (δ.trans γ) := mem_range_self t
        rw [Path.trans_range] at ht
        rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
        · exact hδV s
        · exact hγV s
      · rw [SingularCochain.map_ofPath_trans ((singularCocycles_one_eq ℤ ↥Sᶜ ℤ).le ha), hδ, hγ]
        push_cast
        ring
  obtain ⟨δ, hδV, hδ⟩ := hmul n
  obtain ⟨⟨z, hz⟩⟩ := (Nat.card_pos_iff.1 ((C.card_fiber y).symm ▸ NeZero.pos n)).1
  obtain ⟨Γ, hΓ, hdeg⟩ := C.exists_lift_loop δ (k := 1) (by rw [hδ, mul_one]) hz
  refine ⟨h z, Γ.map h.continuous, fun t => hVU ?_, ?_⟩
  · show (C.proj (Γ t) : X) ∈ V
    rw [hΓ]
    exact hδV t
  · show C.degree (singularSimplexMap 1 _ (ofPath (Γ.map h.continuous))) = 1
    rw [← hdeg]
    congr 1
    exact ext_toMap fun s => by
      rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
      exact h.symm_apply_apply _

end FarTopology.CG.DegreeCover

end
