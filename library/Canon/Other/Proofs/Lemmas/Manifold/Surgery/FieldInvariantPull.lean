import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantLocal

/-!
# Local changes of a family of fields read in space

A continuous family of fields of a manifold, read in space through a map that is a local
diffeomorphism and injective on an open set, keeps the invariant if it vanishes only in compact
parts of finitely many disjoint contractible regions inside the image and is fixed on a collar.
The family may be a given field on a closed set around the collar and a global family off it.

## Main results

* `Canon.continuousOn_pullVector_uncurry`;
* `Canon.FieldDegree.exists_spanning_fieldInvariant_pullVector_eq`;
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {f : (EuclideanSpace ℝ (Fin 3)) → M} {Z : Set (EuclideanSpace ℝ (Fin 3))}

/-- A continuous family of sections read in space is jointly continuous where the map is a local
diffeomorphism. -/
theorem continuousOn_pullVector_uncurry
    (hf : ∀ x ∈ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    {F : ℝ → ∀ q : M, TangentSpace (𝓡 3) q}
    {J : Set ℝ} (hF : ContinuousOn
      (fun z : ℝ × M => (⟨z.2, F z.1 z.2⟩ : TangentBundle (𝓡 3) M)) (J ×ˢ (f '' Z))) :
    ContinuousOn (fun z : ℝ × (EuclideanSpace ℝ (Fin 3)) => pullVector f (F z.1) z.2) (J ×ˢ Z) := by
  rintro ⟨t, x⟩ ⟨htJ, hxZ⟩
  obtain ⟨Φ, hx, he⟩ := hf x hxZ
  have hfc : ContinuousAt f x :=
    (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hx, he⟩).continuousAt
  have ht : ContinuousOn (tangentMapWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target)
      (Bundle.TotalSpace.proj ⁻¹' Φ.target) :=
    Φ.symm.contMDiffOn_toFun.continuousOn_tangentMapWithin (by simp) Φ.open_target.uniqueMDiffOn
  have hmem : f x ∈ Φ.target := he hx ▸ Φ.map_source hx
  have hsec : ContinuousWithinAt
      (fun z : ℝ × (EuclideanSpace ℝ (Fin 3)) => (⟨f z.2, F z.1 (f z.2)⟩ : TangentBundle (𝓡 3) M))
          (J ×ˢ Z) (t, x) :=
    (hF (t, f x) ⟨htJ, mem_image_of_mem f hxZ⟩).comp
        (f := fun z : ℝ × (EuclideanSpace ℝ (Fin 3)) => (z.1, f z.2))
      (x := (t, x))
      (continuousAt_fst.prodMk (hfc.comp continuousAt_snd)).continuousWithinAt
      fun z hz => ⟨hz.1, mem_image_of_mem f hz.2⟩
  have hc : ContinuousWithinAt (fun z : ℝ × (EuclideanSpace ℝ (Fin 3)) =>
      (tangentBundleModelSpaceHomeomorph (𝓡 3)
      (tangentMapWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target ⟨f z.2, F z.1 (f z.2)⟩)).2)
      (J ×ˢ Z) (t, x) := by
    refine continuous_snd.continuousAt.comp_continuousWithinAt
      ((Homeomorph.continuous _).continuousAt.comp_continuousWithinAt ?_)
    exact ContinuousAt.comp_continuousWithinAt
      (g := tangentMapWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target)
      (ht.continuousAt ((Φ.open_target.preimage
        (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)))).mem_nhds
            hmem)) hsec
  refine hc.congr_of_eventuallyEq_of_mem (EventuallyEq.symm ?_) ⟨htJ, hxZ⟩
  filter_upwards [nhdsWithin_le_nhds
    ((Φ.open_source.preimage continuous_snd).mem_nhds (x := (t, x)) hx)] with z hz
  have hfy : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f z.2 := ⟨Φ, hz, he⟩
  have hyt : f z.2 ∈ Φ.target := he hz ▸ Φ.map_source hz
  have hd := Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hyt)
  have hid : Φ.symm ∘ f =ᶠ[𝓝 z.2] id := by
    filter_upwards [Φ.open_source.mem_nhds hz] with w hw
    show Φ.symm (f w) = w
    rw [he hw]
    exact Φ.left_inv hw
  have hcomp := differential_comp (I := 𝓡 3) (J := 𝓡 3) (K := 𝓡 3) (g := Φ.symm) (f := f)
    (hd.mdifferentiableAt (by simp)) (hfy.contMDiffAt.mdifferentiableAt (by simp))
  have hone : differential (𝓡 3) (𝓡 3) (Φ.symm ∘ f) z.2 = ContinuousLinearMap.id ℝ _ :=
    (hid.mfderiv_eq).trans mfderiv_id
  show (mfderivWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target (f z.2) (F z.1 (f z.2)) :
      (EuclideanSpace ℝ (Fin 3))) =
    pullVector f (F z.1) z.2
  rw [mfderivWithin_of_isOpen Φ.open_target hyt]
  have := DFunLike.congr_fun (hone.symm.trans hcomp) (pullVector f (F z.1) z.2)
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    differential_pullVector hfy] at this
  exact this.symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- A local diffeomorphism that is injective on an open set is a homeomorphism onto the image. -/
theorem exists_homeomorph_image_of_isLocalDiffeomorphAt
    (hf : ∀ x ∈ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hZ : IsOpen Z) (hinj : InjOn f Z) : ∃ e : Z ≃ₜ f '' Z, ∀ x, (e x : M) = f x := by
  have hfc : ContinuousOn f Z := fun x hx =>
    (hf x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hopen : IsOpenMap (Z.domRestrict f) := by
    refine isOpenMap_iff_nhds_le.2 fun ⟨x, hx⟩ => ?_
    obtain ⟨Φ, hxΦ, he⟩ := hf x hx
    intro N hN
    rw [Filter.mem_map] at hN
    have h1 : Subtype.val '' (Z.domRestrict f ⁻¹' N) ∈ 𝓝 x := by
      have := image_mem_map (m := (Subtype.val : Z → (EuclideanSpace ℝ (Fin 3)))) hN
      rwa [map_nhds_subtype_coe_eq_nhds hx (hZ.mem_nhds hx)] at this
    have h2 := Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ ▸ image_mem_map
      (m := Φ) (Filter.inter_mem h1 (Φ.open_source.mem_nhds hxΦ))
    rw [show Z.domRestrict f ⟨x, hx⟩ = Φ x from he hxΦ]
    refine mem_of_superset h2 ?_
    rintro _ ⟨w, ⟨⟨v, hv, rfl⟩, hw⟩, rfl⟩
    exact (he hw) ▸ hv
  refine ⟨(Equiv.Set.imageOfInjOn f Z hinj).toHomeomorphOfContinuousOpen
    (hfc.mapsToRestrict (mapsTo_image f Z)) fun V hV => ?_, fun x => rfl⟩
  have := (hopen V hV).preimage (continuous_subtype_val : Continuous (Subtype.val : f '' Z → M))
  convert this using 1
  ext ⟨y, hy⟩
  simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, congrArg Subtype.val h⟩,
    fun ⟨v, hv, h⟩ => ⟨v, hv, Subtype.ext h⟩⟩

namespace FieldDegree

/-- A family of fields that vanishes in the image only in compact parts of regions and is fixed on
the collar keeps the invariant of a spanning chain off those parts, for chains of the indices that
differ within them. -/
theorem exists_spanning_fieldInvariant_pullVector_eq [T2Space M]
    (hf : ∀ x ∈ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hZ : IsOpen Z) (hinj : InjOn f Z)
    {ι : Type*} (I : Finset ι) {U A : ι → Set M} (hU : ∀ s ∈ I, IsOpen (U s) ∧
      ContractibleSpace (U s) ∧ U s ⊆ f '' Z ∧ IsCompact (A s) ∧ A s ⊆ U s ∧
      ∃ p ∈ A s, Nonempty (↥(U s \ A s) ≃ₜ ↥(U s \ {p})))
    (hdis : (I : Set ι).PairwiseDisjoint U) {F : ℝ → ∀ q : M, TangentSpace (𝓡 3) q}
    (hF : ContinuousOn (fun z : ℝ × M => (⟨z.2, F z.1 z.2⟩ : TangentBundle (𝓡 3) M))
      (Icc (0 : ℝ) 1 ×ˢ (f '' Z)))
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Z, F t (f x) = 0 → ∃ s ∈ I, f x ∈ A s)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : ∀ x ∈ Z ∩ T, ∀ s ∈ I, f x ∉ A s)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Z ∩ T, F t (f x) = F 0 (f x))
    {S : singularChains (EuclideanSpace ℝ (Fin 3)) 2} (hS : S ∈ chainsWithin Z 2)
    (hST : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin (Z ∩ T) 1) :
    ∃ S' ∈ chainsWithin (Z \ ⋃ s ∈ I, f ⁻¹' A s) 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S' = singularBoundary
          (EuclideanSpace ℝ (Fin 3)) 1 S ∧
      ∀ cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2,
        singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb =
          fieldPush (pullVector f (F 0)) 1 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S) →
        ∀ η η' : singularChains (EuclideanSpace ℝ (Fin 3)) 1,
          η' - η ∈ chainsOf (fun e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => ∀ t, ∃ s ∈ I,
            e t ∈ Z ∧ f (e t) ∈ A s) →
          fieldInvariant (pullVector f (F 1)) S' cb η' =
            fieldInvariant (pullVector f (F 0)) S' cb η := by
  have hfc : ContinuousOn f Z := fun x hx =>
    (hf x hx).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨e, he⟩ := exists_homeomorph_image_of_isLocalDiffeomorphAt hf hZ hinj
  -- the parts of `Z` over sets inside the image
  have hfe : ∀ y, f (e.symm y : (EuclideanSpace ℝ (Fin 3))) = (y : M) := fun y =>
    (he _).symm.trans (congrArg (fun z : f '' Z => (z : M)) (e.apply_symm_apply y))
  have hhom : ∀ V ⊆ f '' Z, Nonempty (↥(Z ∩ f ⁻¹' V) ≃ₜ ↥V) := fun V hV => ⟨
    { toFun := fun x => ⟨f x, x.2.2⟩
      invFun := fun y => ⟨e.symm ⟨y, hV y.2⟩, (e.symm ⟨y, hV y.2⟩).2, by
        show f _ ∈ V
        rw [hfe]; exact y.2⟩
      left_inv := fun x => Subtype.ext (hinj (e.symm ⟨f x, hV x.2.2⟩).2 x.2.1 (hfe _))
      right_inv := fun y => Subtype.ext (hfe _)
      continuous_toFun := (hfc.comp_continuous continuous_subtype_val fun x => x.2.1).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _ }⟩
  refine (exists_spanning_fieldInvariant_eq I
    (R := fun s => Z ∩ f ⁻¹' U s) (K := fun s => Z ∩ f ⁻¹' A s) hZ (fun s hs => ?_)
    (fun s hs r hr hne => ?_) (fun s hs => ?_) hS (T := T) hST
    (fun t => pullVector f (F t))
    ((continuousOn_pullVector_uncurry hf hF).mono fun z hz => ⟨hz.1, hz.2.1⟩)
    (fun t ht x hx h0 => ?_) (fun t ht x hx => ?_)).elim fun S' h => ?_
  · obtain ⟨hUo, hUc, hUZ, hAc, hAU, p, hp, ⟨g⟩⟩ := hU s hs
    obtain ⟨k⟩ := hhom (U s) hUZ
    obtain ⟨kA⟩ := hhom (A s) (hAU.trans hUZ)
    obtain ⟨k₁⟩ := hhom (U s \ A s) (sdiff_subset.trans hUZ)
    obtain ⟨k₂⟩ := hhom (U s \ {p}) (sdiff_subset.trans hUZ)
    set x := (e.symm ⟨p, hUZ (hAU hp)⟩ : (EuclideanSpace ℝ (Fin 3)))
    have hxZ : x ∈ Z := (e.symm ⟨p, hUZ (hAU hp)⟩).2
    have hfx : f x = p := hfe ⟨p, hUZ (hAU hp)⟩
    have := isCompact_iff_compactSpace.1 hAc
    refine ⟨hfc.isOpen_inter_preimage hZ hUo, k.contractibleSpace, inter_subset_left, ?_,
      inter_subset_inter_right _ (preimage_mono hAU), x, ⟨hxZ, by simpa [hfx] using hAU hp⟩, ⟨?_⟩⟩
    · exact isCompact_iff_compactSpace.2 kA.symm.compactSpace
    · refine (Homeomorph.setCongr ?_).trans (k₁.trans (g.trans (k₂.symm.trans
        (Homeomorph.setCongr ?_))))
      · ext y
        simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage]
        tauto
      · ext y
        simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_singleton_iff]
        exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun e' => h.2.2 (e' ▸ hfx)⟩,
          fun h => ⟨h.1.1, h.1.2, fun e' => h.2 (hinj h.1.1 hxZ (e'.trans hfx.symm))⟩⟩
  · exact ((hdis hs hr hne).preimage f).mono inter_subset_right inter_subset_right
  · exact Set.disjoint_left.2 fun x hxT hxK => hT x ⟨hxK.1, hxT⟩ s hs hxK.2
  · have hd := differential_pullVector (s := F t) (hf x hx.1)
    rw [h0, map_zero] at hd
    obtain ⟨s, hs, hA⟩ := hzero t ht x hx.1 hd.symm
    exact hx.2 (mem_iUnion₂.2 ⟨s, hs, hx.1, hA⟩)
  · simp only [pullVector, hfix t ht x hx]
  · obtain ⟨hS', hb, heq⟩ := h
    have hsub : Z \ ⋃ s ∈ I, Z ∩ f ⁻¹' A s ⊆ Z \ ⋃ s ∈ I, f ⁻¹' A s := fun x hx =>
      ⟨hx.1, fun h => hx.2 (by
        obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 h
        exact mem_iUnion₂.2 ⟨s, hs, hx.1, hxs⟩)⟩
    refine ⟨S', chainsWithin_mono hsub hS', hb,
      fun cb hcb hb' η η' hη => heq cb hcb hb' η η' (chainsOf_le (fun σ hσ =>
        toChain_mem_chainsOf fun t => ?_) hη)⟩
    obtain ⟨s, hs, hZ', hA⟩ := hσ t
    exact mem_iUnion₂.2 ⟨s, hs, hZ', hA⟩

end FieldDegree

end Canon

end
