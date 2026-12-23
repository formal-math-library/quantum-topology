import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The part of a surgery that comes from space

The complement of a link in space is placed in the surgery as an open set. What remains, the new
cores and the image of the added point, separates no connected open set.

## Main results

* `Canon.Link.IsSurgeryGluing.isOpenEmbedding_spatial`
* `Canon.Link.IsSurgeryGluing.isPathConnected_inter_spatial`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

/-- A set that meets small neighbourhoods of each point of a preconnected open set in path
connected pieces meets that set in a path connected piece. -/
theorem isPathConnected_inter_of_local {X : Type*} [TopologicalSpace X] {V W : Set X}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hne : V.Nonempty)
    (hloc : ∀ x ∈ V, ∀ U ∈ 𝓝 x, ∃ O ⊆ U, O ∈ 𝓝 x ∧ IsPathConnected (O ∩ W)) :
    IsPathConnected (V ∩ W) := by
  choose O hOV hO hOc using fun x : V => hloc x x.2 V (hV.mem_nhds x.2)
  have hsub : ∀ x, O x ∩ W ⊆ V ∩ W := fun x => inter_subset_inter_left _ (hOV x)
  obtain ⟨x₀⟩ : Nonempty V := hne.to_subtype
  obtain ⟨q, hq⟩ := (hOc x₀).nonempty
  let P : V → Prop := fun x => ∀ y ∈ O x ∩ W, JoinedIn (V ∩ W) q y
  have hP : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq P).2 fun x => by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (interior_mem_nhds.2 (hO x))] with x' hx'
    obtain ⟨O', hO', -, hO'c⟩ := hloc x' x'.2 (O x ∩ O x')
      (inter_mem (mem_interior_iff_mem_nhds.1 hx') (hO x'))
    obtain ⟨z, hz, hzW⟩ := hO'c.nonempty
    have hz₁ : z ∈ O x ∩ W := ⟨(hO' hz).1, hzW⟩
    have hz₂ : z ∈ O x' ∩ W := ⟨(hO' hz).2, hzW⟩
    refine propext ⟨fun h y hy => ?_, fun h y hy => ?_⟩
    · exact (h z hz₂).trans (((hOc x).joinedIn z hz₁ y hy).mono (hsub x))
    · exact (h z hz₁).trans (((hOc x').joinedIn z hz₂ y hy).mono (hsub x'))
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hVc
  have hP₀ : P x₀ := fun y hy => ((hOc x₀).joinedIn q hq y hy).mono (hsub x₀)
  refine ⟨q, hsub x₀ hq, fun {y} hy => ?_⟩
  obtain ⟨O', hO', hyO, hO'c⟩ := hloc y hy.1 (O ⟨y, hy.1⟩) (hO ⟨y, hy.1⟩)
  exact (hP.apply_eq_of_preconnectedSpace x₀ ⟨y, hy.1⟩ ▸ hP₀ : P ⟨y, hy.1⟩) y
    ⟨hO' (mem_of_mem_nhds hyO), hy.2⟩

namespace Link

open SolidTorusCore Link.IsOpenTubeFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The complement of a link in space, placed in the surgery by the exterior map. -/
def IsSurgeryGluing.spatial (g : L.IsSurgeryGluing o τ ψ σ) : C(↥L.complement, M) :=
  g.exteriorMap.comp L.complementMap

/-- The complement of a link in space is an open part of the surgery. -/
theorem IsSurgeryGluing.isOpenEmbedding_spatial (g : L.IsSurgeryGluing o τ ψ σ) :
    IsOpenEmbedding g.spatial := by
  have := g.t2Space
  obtain ⟨hT, -, -, hm, hE⟩ := g.exists_coresHomeomorph
  have hext : IsOpenEmbedding g.exteriorMap :=
    (isOpen_coresCompl hT).isOpenEmbedding_subtypeVal.comp hE.homeomorph.isOpenEmbedding
  refine hext.comp (.of_continuous_injective_isOpenMap L.complementMap.continuous
    (fun x y e => Subtype.ext (toSphereThree_injective (congrArg Subtype.val e))) fun U hU => ?_)
  have h := isOpenEmbedding_toSphereThree.isOpenMap _
    (L.isCompact_image.isClosed.isOpen_compl.isOpenMap_subtype_val _ hU)
  convert h.preimage (continuous_subtype_val (p := (· ∈ (L.sphereImage)ᶜ))) using 1
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, Subtype.ext e⟩

/-- The part of a surgery that comes from space meets every connected open set in a path connected
set. -/
theorem IsSurgeryGluing.isPathConnected_inter_spatial (g : L.IsSurgeryGluing o τ ψ σ) {V : Set M}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hne : V.Nonempty) :
    IsPathConnected (V ∩ range g.spatial) := by
  have := g.t2Space
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨hT, hTd, hTo, hm, hE⟩ := g.exists_coresHomeomorph
  have hN : SphereThree.northPole ∈ L.sphereImageᶜ := fun ⟨x, _, hx⟩ =>
    toSphereThree_ne_northPole x hx
  set p₀ := ψ SphereThree.northPole with hp₀
  have hU := isOpen_coresCompl hT
  have hrange : range g.spatial = coresCompl (newSolidTorus σ) \ {p₀} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨hm _, fun h => toSphereThree_ne_northPole x.1 ?_⟩
      exact g.exterior_injective (L.complementMap x).2 hN h
    · rintro ⟨hp, hp'⟩
      obtain ⟨q, hq⟩ := hE.bijective.surjective ⟨p, hp⟩
      have hq' : ψ q.1 = p := congrArg Subtype.val hq
      have hqN : q.1 ≠ SphereThree.northPole := fun h => hp' (hq' ▸ h ▸ rfl : p = p₀)
      have e := toSphereThree_ofSphereThree hqN
      exact ⟨⟨ofSphereThree q.1, fun h => q.2 ⟨_, h, e⟩⟩, (congrArg ψ e).trans hq'⟩
  refine isPathConnected_inter_of_local hV hVc hne fun x _ U hU' => ?_
  rw [hrange]
  by_cases hx : x ∈ coresCompl (newSolidTorus σ)
  · by_cases hxp : x = p₀
    · -- a punctured ball of a chart
      subst hxp
      set e := chartAt (EuclideanSpace ℝ (Fin 3)) p₀
      have hsrc : p₀ ∈ e.source := mem_chart_source _ _
      have hmem : e '' (e.source ∩ (interior U ∩ coresCompl (newSolidTorus σ))) ∈ 𝓝 (e p₀) :=
        e.image_mem_nhds hsrc (inter_mem (e.open_source.mem_nhds hsrc)
          (inter_mem (interior_mem_nhds.2 hU') (hU.mem_nhds hx)))
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hmem
      have hsub : ball (e p₀) r ⊆ e.target := fun y hy => by
        obtain ⟨z, hz, rfl⟩ := hball hy
        exact e.map_source hz.1
      refine ⟨e.symm '' ball (e p₀) r, ?_, ?_, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := hball hy
        rw [e.left_inv hz]
        exact interior_subset hz'.1
      · simpa [e.left_inv hsrc] using e.symm.image_mem_nhds (e.map_source hsrc) (ball_mem_nhds _ hr)
      · have hset : e.symm '' ball (e p₀) r ∩ (coresCompl (newSolidTorus σ) \ {p₀}) =
            (e.symm ∘ OpenPartialHomeomorph.univBall (e p₀) r) '' {0}ᶜ := by
          set b := OpenPartialHomeomorph.univBall (e p₀) r
          have hb0 : b 0 = e p₀ := OpenPartialHomeomorph.univBall_apply_zero _ _
          ext z
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, -, hne'⟩
            rw [← OpenPartialHomeomorph.univBall_target (e p₀) hr] at hy
            refine ⟨b.symm y, fun h => hne' ?_, congrArg e.symm (b.right_inv hy)⟩
            rw [mem_singleton_iff] at h ⊢
            rw [← b.right_inv hy, h, hb0, e.left_inv hsrc]
          · rintro ⟨v, hv, rfl⟩
            have hy : b v ∈ ball (e p₀) r :=
              OpenPartialHomeomorph.univBall_target (e p₀) hr ▸ b.map_source (by simp [b])
            refine ⟨⟨_, hy, rfl⟩, ?_, fun h => hv (b.injOn (by simp [b]) (by simp [b]) ?_)⟩
            · obtain ⟨z, ⟨hz, hz'⟩, hze⟩ := hball hy
              show e.symm (b v) ∈ _
              rw [← hze, e.left_inv hz]
              exact hz'.2
            · rw [hb0]
              exact e.symm.injOn (hsub hy) (e.map_source hsrc)
                ((mem_singleton_iff.1 h).trans (e.left_inv hsrc).symm)
        rw [hset]
        refine IsPathConnected.image' (isPathConnected_compl_singleton_of_one_lt_rank
          (by simp [← Module.finrank_eq_rank]) 0) ?_
        exact e.symm.continuousOn.comp
          (OpenPartialHomeomorph.continuous_univBall _ _).continuousOn fun v _ => hsub
            (OpenPartialHomeomorph.univBall_target (e p₀) hr ▸
              (OpenPartialHomeomorph.univBall (e p₀) r).map_source (by simp))
    · obtain ⟨O, ⟨hO, hOc⟩, hOU⟩ := (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.1
        (inter_mem hU' ((hU.sdiff isClosed_singleton).mem_nhds ⟨hx, hxp⟩))
      refine ⟨O, fun y hy => (hOU hy).1, hO, ?_⟩
      rw [inter_eq_left.2 fun y (hy : y ∈ O) => (hOU hy).2]
      exact hOc
  · have hne' : p₀ ∉ ({x} : Set M) := fun h => hx (by
      rw [← mem_singleton_iff.1 h, hp₀]; exact hm ⟨_, hN⟩)
    obtain ⟨i, a, δ, h0, hδ, hxW, hWU⟩ := exists_piece_subset_cores hT hx
      (inter_mem hU' (isClosed_singleton.isOpen_compl.mem_nhds
        (show x ∈ ({p₀} : Set M)ᶜ from fun h => hne' (mem_singleton_iff.1 h ▸ rfl))))
    refine ⟨_, fun y hy => (hWU hy).1, (isOpen_image_piece (hT i) (hTo i) a hδ).mem_nhds hxW, ?_⟩
    have e : newSolidTorus σ i '' piece a δ ∩ (coresCompl (newSolidTorus σ) \ {p₀}) =
        Subtype.val '' ((↑) ⁻¹' (newSolidTorus σ i '' piece a δ) :
          Set (coresCompl (newSolidTorus σ))) := by
      rw [Subtype.image_preimage_coe, inter_comm _ (newSolidTorus σ i '' piece a δ)]
      ext y
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun h' => (hWU h.1).2 h'⟩⟩
    rw [e]
    exact (isPathConnected_piece_coresCompl hT hTd i a h0 hδ).image continuous_subtype_val

end Link

end Canon
