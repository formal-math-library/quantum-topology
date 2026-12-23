import Canon.Lemmas.Topology.BranchedCover.Proper

/-!
# Coverings are branched coverings

* `IsEvenlyCovered.existsUnique_mem`: a consistent choice of components over the neighbourhoods of
  an evenly covered point belongs to exactly one point over it.
* `isBranchedCovering_empty_iff`: the branched coverings of a locally connected space without a
  branch set are the coverings that are onto.
-/

open Set Topology TopologicalSpace Filter

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X}

section

variable {I : Type*} [TopologicalSpace I] {U : Set X} (H : p ⁻¹' U ≃ₜ U × I)
  (hH : ∀ x, (H x).1.1 = p x)

include hH

/-- A point over an evenly covered set is given by its image and its sheet. -/
theorem symm_apply_of_isEvenlyCovered {x : M} (hx : p x ∈ U) {i : I} (hi : (H ⟨x, hx⟩).2 = i) :
    H.symm (⟨p x, hx⟩, i) = ⟨x, hx⟩ :=
  H.symm_apply_eq.2 (Prod.ext (Subtype.ext (hH ⟨x, hx⟩).symm) hi.symm)

/-- Over a connected subset of an evenly covered set the components of the preimage are the
sheets. -/
theorem mem_connectedComponentIn_preimage_iff [DiscreteTopology I] {V : Set X}
    (hV : IsPreconnected V)
    (hVU : V ⊆ U) {x x' : M} (hx : p x ∈ V) (hx' : p x' ∈ V) :
    x' ∈ connectedComponentIn (p ⁻¹' V) x ↔ (H ⟨x', hVU hx'⟩).2 = (H ⟨x, hVU hx⟩).2 := by
  constructor
  · intro h
    have hs : connectedComponentIn (p ⁻¹' V) x ⊆ p ⁻¹' U :=
      (connectedComponentIn_subset _ _).trans (preimage_mono hVU)
    have hc :
      IsPreconnected (Subtype.val ⁻¹' connectedComponentIn (p ⁻¹' V) x : Set (p ⁻¹' U)) := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hs]
      exact isPreconnected_connectedComponentIn
    exact hc.constant (continuous_snd.comp H.continuous).continuousOn h
      (mem_connectedComponentIn (F := p ⁻¹' V) hx)
  · intro h
    have := isPreconnected_iff_preconnectedSpace.1 hV
    have hs : Continuous fun v : V => (H.symm (⟨v, hVU v.2⟩, (H ⟨x, hVU hx⟩).2) : M) := by fun_prop
    refine (isPreconnected_range hs).subset_connectedComponentIn
      ⟨⟨p x, hx⟩, congrArg Subtype.val (symm_apply_of_isEvenlyCovered H hH (hVU hx) rfl)⟩ ?_
      ⟨⟨p x', hx'⟩, congrArg Subtype.val (symm_apply_of_isEvenlyCovered H hH (hVU hx') h)⟩
    rintro _ ⟨v, rfl⟩
    have h1 := hH (H.symm (⟨v, hVU v.2⟩, (H ⟨x, hVU hx⟩).2))
    rw [H.apply_symm_apply] at h1
    rw [mem_preimage, ← h1]
    exact v.2

end

section

variable [LocallyConnectedSpace X] {I : Type*} [TopologicalSpace I]

/-- Small neighbourhoods in a locally connected space are connected. -/
theorem exists_isConnected_of_mem_nhds {y : X} {N : Set X} (hN : N ∈ 𝓝 y) :
    ∃ V ⊆ N, IsOpen V ∧ y ∈ V ∧ IsConnected V :=
  let ⟨V, ⟨hV, hy, hc⟩, hVN⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.1 hN
  ⟨V, hVN, hV, hy, hc⟩

/-- The components over small neighbourhoods of an evenly covered point are small neighbourhoods of
the points over it. -/
theorem IsEvenlyCovered.exists_connectedComponentIn_subset {x : M} (hx : IsEvenlyCovered p (p x) I)
    {N : Set M} (hN : N ∈ 𝓝 x) : ∃ V, IsOpen V ∧ p x ∈ V ∧ connectedComponentIn (p ⁻¹' V) x ⊆ N ∧
      connectedComponentIn (p ⁻¹' V) x ∈ 𝓝 x := by
  have hp := hx.continuousAt
  obtain ⟨_, U, hxU, hU, hpU, H, hH⟩ := hx
  have hsc : Continuous fun u : U => (H.symm (u, (H ⟨x, hxU⟩).2) : M) := by fun_prop
  have hN' := hsc.continuousAt.preimage_mem_nhds (x := ⟨p x, hxU⟩) (t := N)
    (by rwa [symm_apply_of_isEvenlyCovered H hH hxU rfl])
  obtain ⟨V, hVN, hV, hxV, hVc⟩ :=
    exists_isConnected_of_mem_nhds (hU.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hN')
  have hVU : V ⊆ U := hVN.trans (Subtype.coe_image_subset _ _)
  refine ⟨V, hV, hxV, fun x' hx' => ?_, ?_⟩
  · have hx'V : p x' ∈ V := connectedComponentIn_subset (p ⁻¹' V) x hx'
    obtain ⟨u, hu, e⟩ := hVN hx'V
    obtain rfl : u = ⟨p x', hVU hx'V⟩ := Subtype.ext e
    rwa [mem_preimage, symm_apply_of_isEvenlyCovered H hH (hVU hx'V)
      ((mem_connectedComponentIn_preimage_iff H hH hVc.isPreconnected hVU hxV hx'V).1 hx')] at hu
  · have h1 : (fun z => (H z).2) ⁻¹' {(H ⟨x, hxU⟩).2} ∈ 𝓝 (⟨x, hxU⟩ : p ⁻¹' U) :=
      ((isOpen_discrete _).preimage (continuous_snd.comp H.continuous)).mem_nhds rfl
    filter_upwards [hpU.isOpenEmbedding_subtypeVal.image_mem_nhds.2 h1,
      hp.preimage_mem_nhds (hV.mem_nhds hxV)]
    rintro _ ⟨z, hz, rfl⟩ hzV
    exact (mem_connectedComponentIn_preimage_iff H hH hVc.isPreconnected hVU hxV hzV).2 hz

/-- A consistent choice of components over the neighbourhoods of an evenly covered point belongs to
exactly one point over it. -/
theorem IsEvenlyCovered.existsUnique_mem {y : X} (hy : IsEvenlyCovered p y I)
    {K : OpenNhdsOf y → Set M} (hK : Monotone K)
    (h : ∀ U : OpenNhdsOf y, ∃ x ∈ p ⁻¹' U, K U = connectedComponentIn (p ⁻¹' U) x) :
    ∃! x, p x = y ∧ ∀ U, x ∈ K U := by
  obtain ⟨_, U, hyU, hU, hpU, H, hH⟩ := hy
  obtain ⟨V, hVU, hV, hyV, hVc⟩ := exists_isConnected_of_mem_nhds (hU.mem_nhds hyU)
  obtain ⟨x, hx, hxK⟩ := h ⟨⟨V, hV⟩, hyV⟩
  -- the point over `y` in the sheet of `x`
  obtain ⟨⟨x₀, hx₀U⟩, hx₀⟩ := H.surjective (⟨y, hyU⟩, (H ⟨x, hVU hx⟩).2)
  have hxy : p x₀ = y := by rw [← hH ⟨x₀, hx₀U⟩, hx₀]
  subst hxy
  refine ⟨x₀, ⟨rfl, fun W => ?_⟩, fun z ⟨hz, hzK⟩ => ?_⟩
  · obtain ⟨W', hW', hW'o, hyW', hW'c⟩ :=
      exists_isConnected_of_mem_nhds (inter_mem (W.isOpen.mem_nhds W.mem) (hV.mem_nhds hyV))
    obtain ⟨x', hx', hx'K⟩ := h ⟨⟨W', hW'o⟩, hyW'⟩
    have h1 : x' ∈ connectedComponentIn (p ⁻¹' V) x := hxK ▸
      hK (show (⟨⟨W', hW'o⟩, hyW'⟩ : OpenNhdsOf (p x₀)) ≤ ⟨⟨V, hV⟩, hyV⟩ from
        hW'.trans inter_subset_right) (hx'K ▸ mem_connectedComponentIn hx')
    refine hK (show (⟨⟨W', hW'o⟩, hyW'⟩ : OpenNhdsOf (p x₀)) ≤ W from hW'.trans inter_subset_left)
      (hx'K ▸ ?_)
    refine (mem_connectedComponentIn_preimage_iff H hH hW'c.isPreconnected
      (hW'.trans (inter_subset_right.trans hVU)) hx' hyW').2 ?_
    rw [hx₀]
    exact ((mem_connectedComponentIn_preimage_iff H hH hVc.isPreconnected hVU hx
      (hW' hx').2).1 h1).symm
  · have hzV : p z ∈ V := hz ▸ hyV
    have h1 := (mem_connectedComponentIn_preimage_iff H hH hVc.isPreconnected hVU hx hzV).1
      (hxK ▸ hzK _)
    refine congrArg Subtype.val (H.injective (a₁ := ⟨z, hVU hzV⟩) (a₂ := ⟨x₀, hx₀U⟩) ?_)
    rw [hx₀]
    exact Prod.ext (Subtype.ext ((hH _).trans hz)) h1

/-- The domain of a covering of a part of a locally connected space is locally connected. -/
theorem IsCoveringMapOn.locallyConnectedSpace {s : Set X} (hp : IsCoveringMapOn p s)
    (hs : ∀ x, p x ∈ s) : LocallyConnectedSpace M :=
  locallyConnectedSpace_iff_connected_subsets.2 fun x _ hN =>
    let ⟨_, _, _, hVN, hn⟩ := (hp (p x) (hs x)).exists_connectedComponentIn_subset hN
    ⟨_, hn, isPreconnected_connectedComponentIn, hVN⟩

/-- **A covering is a branched covering** without a branch set, if the space is locally
connected. -/
theorem IsCoveringMap.isBranchedCovering (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    IsBranchedCovering p ∅ := by
  have := hp.isCoveringMapOn.locallyConnectedSpace fun _ => trivial
  refine ⟨hs, by simpa using hp.isCoveringMapOn, fun y N hN => ?_, fun x N hN => ?_,
    fun x => ⟨fun N => ⟨fun hN => ?_, fun ⟨U, ⟨hU, hxU⟩, hUN⟩ => ?_⟩⟩,
    fun hK h => (hp _).existsUnique_mem hK h⟩
  · simpa using exists_isConnected_of_mem_nhds hN
  · simpa using exists_isConnected_of_mem_nhds hN
  · obtain ⟨V, hV, hxV, hVN, -⟩ := (hp (p x)).exists_connectedComponentIn_subset hN
    exact ⟨V, ⟨hV, hxV⟩, hVN⟩
  · exact mem_of_superset (((hU.preimage hp.continuous).connectedComponentIn).mem_nhds
      (mem_connectedComponentIn hxU)) hUN

/-- **The branched coverings without a branch set** are the coverings that are onto. -/
theorem isBranchedCovering_empty_iff :
    IsBranchedCovering p ∅ ↔ IsCoveringMap p ∧ Function.Surjective p :=
  ⟨fun h => ⟨isCoveringMap_iff_isCoveringMapOn_univ.2 (by simpa using h.isCoveringMapOn),
    h.surjective⟩, fun h => h.1.isBranchedCovering h.2⟩

end
