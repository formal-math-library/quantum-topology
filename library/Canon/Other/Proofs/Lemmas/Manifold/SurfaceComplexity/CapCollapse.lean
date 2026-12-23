import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCapData
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture

/-!
# Capping a boundary component lowers the weight

A surjection of compact surfaces that collapses one connected piece of the boundary to an interior
point and is injective elsewhere strictly lowers the weight: it is onto on fundamental groups and
the boundary loses a component.

## Main results

* `Canon.surfaceWeight_lt_of_collapse`
-/

noncomputable section

open Set Function Topology

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {C : Set X} {p : Y}

/-- A map that identifies only the points of `C`, which go to `p`, has `C` as fibre over `p`. -/
theorem preimage_singleton_eq_of_collapse (hC : C.Nonempty) (hfC : f '' C ⊆ {p})
    (hinj : ∀ a b, f a = f b → a = b ∨ a ∈ C ∧ b ∈ C) : f ⁻¹' {p} = C := by
  obtain ⟨c, hc⟩ := hC
  refine Subset.antisymm (fun x hx => ?_) fun x hx => hfC ⟨x, hx, rfl⟩
  rcases hinj x c (hx.trans (hfC ⟨c, hc, rfl⟩ : f c = p).symm) with rfl | ⟨h, -⟩
  exacts [hc, h]

/-- A surjection of compact Hausdorff spaces that identifies only the points of `C` is an open
embedding off `C`. -/
theorem isOpenEmbedding_compl_of_collapse [CompactSpace X] [T2Space Y] (hC : C.Nonempty)
    (hfC : f '' C ⊆ {p}) (hinj : ∀ a b, f a = f b → a = b ∨ a ∈ C ∧ b ∈ C) (hsurj : Surjective f) :
    IsOpenEmbedding (fun x : (Cᶜ : Set X) => f x) := by
  have hpre := preimage_singleton_eq_of_collapse hC hfC hinj
  have hCo : IsOpen Cᶜ := hpre ▸ (isClosed_singleton.preimage f.continuous).isOpen_compl
  refine .of_continuous_injective_isOpenMap (by fun_prop) (fun a b h => Subtype.ext ?_)
    fun U hU => ?_
  · rcases hinj a b h with h | ⟨ha, -⟩
    exacts [h, absurd ha a.2]
  · have hV : IsOpen (Subtype.val '' U) := hCo.isOpenEmbedding_subtypeVal.isOpenMap U hU
    have : (fun x : (Cᶜ : Set X) => f x) '' U = (f '' (Subtype.val '' U)ᶜ)ᶜ := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        rcases hinj b a hba with h | ⟨-, h⟩
        exacts [hb (h ▸ mem_image_of_mem _ ha), a.2 h]
      · intro hy
        obtain ⟨x, rfl⟩ := hsurj y
        obtain ⟨a, ha, rfl⟩ := not_not.1 fun h => hy ⟨x, h, rfl⟩
        exact ⟨a, ha, rfl⟩
    rw [this]
    exact (hV.isClosed_compl.isCompact.image f.continuous).isClosed.isOpen_compl

/-- Collapsing a boundary component of a connected surface to an interior point lowers the
complexity. -/
theorem surfaceComplexity_lt_of_collapse [CompactSpace X] [CompactSpace Y] [ConnectedSpace X]
    (hX : IsTopologicalManifoldWithBoundary 2 X) (hY : IsTopologicalManifoldWithBoundary 2 Y)
    (hC : IsConnected C) (hCb : C ⊆ manifoldBoundary 2 X) (hp : p ∈ manifoldInterior 2 Y)
    (hfC : f '' C ⊆ {p}) (hinj : ∀ a b, f a = f b → a = b ∨ a ∈ C ∧ b ∈ C)
    (hsurj : Surjective f) : surfaceComplexity Y < surfaceComplexity X := by
  have := hX.t2Space
  have := hY.t2Space
  have := hX.locallyPathConnectedSpace
  have := hY.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ConnectedSpace Y := hsurj.connectedSpace f.continuous
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hpre := preimage_singleton_eq_of_collapse hC.nonempty hfC hinj
  have hemb := isOpenEmbedding_compl_of_collapse hC.nonempty hfC hinj hsurj
  have hrange : range (fun x : (Cᶜ : Set X) => f x) = {p}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩ hx
      exact x.2 (hpre ▸ hx)
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨⟨x, fun hx => hy (hfC ⟨x, hx, rfl⟩)⟩, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hX.dense_manifoldInterior.nonempty
  let x : (Cᶜ : Set X) := ⟨x₀, fun h => hCb h hx₀⟩
  have hhom : homTwoCard Y ≤ homTwoCard X := by
    refine homTwoCard_le_of_surjective f x₀ (hX.finite_hom x₀) fun γ => ?_
    let h : (Cᶜ : Set X) ≃ₜ ({p}ᶜ : Set Y) :=
      hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
    obtain ⟨δ, hδ⟩ := (isPathConnected_compl_point_and_surjective hp).2 (h x) γ
    obtain ⟨ε, hε⟩ := (bijective_fundamentalGroup_map_homeomorph h x).2 δ
    refine ⟨FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x ε, ?_⟩
    rw [← hδ, ← hε]
    exact (fundamentalGroup_map_comp f ⟨Subtype.val, continuous_subtype_val⟩ ε).symm.trans
      (fundamentalGroup_map_comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(({p}ᶜ : Set Y), Y))
        (h : C((Cᶜ : Set X), ({p}ᶜ : Set Y))) ε)
  have hCo : IsOpen Cᶜ := hpre ▸ (isClosed_singleton.preimage f.continuous).isOpen_compl
  have := hX.finite_connectedComponents_boundary
  set A : Set (manifoldBoundary 2 X) := Subtype.val ⁻¹' C with hA
  let θ : manifoldBoundary 2 (Cᶜ : Set X) ≃ₜ (Aᶜ : Set (manifoldBoundary 2 X)) :=
    { toFun := fun z => ⟨⟨z.1.1, (mem_manifoldBoundary_subtype_iff hCo z.1).1 z.2⟩, z.1.2⟩
      invFun := fun z => ⟨⟨z.1.1, z.2⟩, (mem_manifoldBoundary_subtype_iff hCo _).2 z.1.2⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let φ := θ.symm.trans (boundaryHomeomorphOfIsOpenEmbedding hemb fun y hy => by
    rw [hrange]
    rintro rfl
    exact hy hp)
  have : CompactSpace (manifoldBoundary 2 Y) :=
    isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary (n := 2) (M := Y)).isCompact
  have hAc : IsCompact (Aᶜ : Set (manifoldBoundary 2 X)) :=
    isCompact_iff_compactSpace.2 φ.symm.compactSpace
  have hclop : IsClopen A := ⟨(hpre ▸ isClosed_singleton.preimage f.continuous :
    IsClosed C).preimage continuous_subtype_val, compl_compl A ▸ hAc.isClosed.isOpen_compl⟩
  have : ConnectedSpace A := by
    refine isConnected_iff_connectedSpace.1 ⟨?_, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    · obtain ⟨c, hc⟩ := hC.nonempty
      exact ⟨⟨c, hCb hc⟩, hc⟩
    · rw [hA, Subtype.image_preimage_coe, inter_eq_right.2 hCb]
      exact hC.isPreconnected
  have hb : Nat.card (ConnectedComponents (manifoldBoundary 2 X)) =
      1 + Nat.card (ConnectedComponents (manifoldBoundary 2 Y)) := by
    rw [natCard_connectedComponents_eq_add hclop, natCard_connectedComponents_congr φ]
    congr 1
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
  have := Nat.log_mono_right (b := 2) hhom
  simp only [surfaceComplexity, hb]
  omega

/-- Collapsing a boundary component of a compact surface to an interior point lowers the weight. -/
theorem surfaceWeight_lt_of_collapse [CompactSpace X] [CompactSpace Y]
    (hX : IsTopologicalManifoldWithBoundary 2 X) (hY : IsTopologicalManifoldWithBoundary 2 Y)
    (hC : IsConnected C) (hCb : C ⊆ manifoldBoundary 2 X) (hp : p ∈ manifoldInterior 2 Y)
    (hfC : f '' C ⊆ {p}) (hinj : ∀ a b, f a = f b → a = b ∨ a ∈ C ∧ b ∈ C)
    (hsurj : Surjective f) : surfaceWeight Y < surfaceWeight X := by
  have := hX.t2Space
  have := hY.t2Space
  have := hX.locallyPathConnectedSpace
  obtain ⟨c, hc⟩ := hC.nonempty
  set X₀ := connectedComponent c with hX₀def
  have hX₀ : IsClopen X₀ := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hCX : C ⊆ X₀ := hC.isPreconnected.subset_connectedComponent hc
  set Y₀ := f '' X₀ with hY₀def
  have hcompl : Y₀ᶜ = f '' X₀ᶜ := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
      rcases hinj x' x he with h | ⟨-, h⟩
      exacts [hx (h ▸ hx'), hx (hCX h)]
  have hY₀ : IsClopen Y₀ := ⟨(hX₀.isClosed.isCompact.image f.continuous).isClosed,
    isClosed_compl_iff.1 (hcompl ▸
      (hX₀.compl.isClosed.isCompact.image f.continuous).isClosed)⟩
  have := isCompact_iff_compactSpace.1 hX₀.isClosed.isCompact
  have := isCompact_iff_compactSpace.1 hX₀.compl.isClosed.isCompact
  have := isCompact_iff_compactSpace.1 hY₀.isClosed.isCompact
  have : ConnectedSpace X₀ := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let f₀ : C(X₀, Y₀) := ⟨fun x => ⟨f x, mem_image_of_mem f x.2⟩, by fun_prop⟩
  have hinj₁ : Injective fun x : (X₀ᶜ : Set X) => f x := fun a b h => Subtype.ext <|
    (hinj a b h).resolve_right fun h' => a.2 (hCX h'.1)
  have hψ : IsClosedEmbedding fun x : (X₀ᶜ : Set X) => f x :=
    (f.continuous.comp continuous_subtype_val).isClosedEmbedding hinj₁
  let ψ : (X₀ᶜ : Set X) ≃ₜ (Y₀ᶜ : Set Y) := hψ.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by rw [hcompl]; exact image_eq_range f _ ▸ rfl))
  rw [surfaceWeight_eq_add_of_isClopen hX hX₀, surfaceWeight_eq_add_of_isClopen hY hY₀,
    surfaceWeight_congr ψ, Nat.add_lt_add_iff_right]
  have : ConnectedSpace Y₀ :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent.image f
        f.continuous.continuousOn)
  rw [surfaceWeight_of_connectedSpace, surfaceWeight_of_connectedSpace]
  refine Nat.pow_lt_pow_left ?_ two_ne_zero
  refine surfaceComplexity_lt_of_collapse (f := f₀) (C := Subtype.val ⁻¹' C)
    (p := ⟨p, ⟨c, mem_connectedComponent, hfC ⟨c, hc, rfl⟩⟩⟩)
    (hX.of_isOpenEmbedding hX₀.isOpen.isOpenEmbedding_subtypeVal)
    (hY.of_isOpenEmbedding hY₀.isOpen.isOpenEmbedding_subtypeVal) ⟨⟨⟨c, hCX hc⟩, hc⟩,
      IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    (fun x hx => (mem_manifoldBoundary_subtype_iff hX₀.isOpen x).2 (hCb hx)) ?_ ?_ ?_ ?_
  · rw [Subtype.image_preimage_coe, inter_eq_right.2 hCX]
    exact hC.isPreconnected
  · by_contra hb
    exact (mem_manifoldBoundary_subtype_iff hY₀.isOpen _).1 hb hp
  · rintro _ ⟨x, hx, rfl⟩
    exact Subtype.ext (hfC ⟨x, hx, rfl⟩)
  · exact fun a b h => (hinj a b (congrArg Subtype.val h)).imp Subtype.ext id
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

end Canon
