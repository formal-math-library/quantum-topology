import Canon.Lemmas.BranchedCover.FlatChartShrink
import Canon.Lemmas.BranchedCover.TubeLift
import Canon.Lemmas.Links3.Topology.BranchedDoubleCover
import Mathlib.Topology.LocalAtTarget

/-!
# Branched double covers with a locally flat branch set

A double cover of a 3-dimensional space branched along a subset `B` is the map `(z, t) ↦ (z², t)` in
suitable charts, when there are charts of the space in which `B` is the axis `z = 0`.

* `Published3.BranchedDoubleCover.restrictPreimage`, `homeomorph_comp`: branched double covers
  restrict to open subsets of the base, and can be followed by a homeomorphism of the base.
* `Published3.BranchedDoubleCover.exists_homeomorph`: two double covers branched along the same set
  are isomorphic, when its complement has only one connected covering with two sheets.
* `Published3.BranchedDoubleCover.isDoubleBranchedCover`: the converse of
  `Published3.BranchedDoubleCover.of_isDoubleBranchedCover`.
-/

namespace Published3.BranchedDoubleCover

open Set Topology

variable {M M' X Y : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  [TopologicalSpace Y] {p : M → X} {p' : M' → X} {B : Set X}

/-- A function on an open subset of `X` with values in `M`, extended to `X`, is continuous where it
was. -/
theorem continuousOn_extend {U : Set X} {V : Set U} {s : U → M} (hs : ContinuousOn s V) (y : M) :
    ContinuousOn (Function.extend Subtype.val s fun _ => y) (Subtype.val '' V) := by
  rwa [IsInducing.subtypeVal.continuousOn_image_iff, Function.extend_comp Subtype.val_injective]

/-- A branched double cover restricts to one of every open subset. -/
theorem restrictPreimage (h : IsBranchedDoubleCover p B) {U : Set X} (hU : IsOpen U) :
    IsBranchedDoubleCover (U.restrictPreimage p) (Subtype.val ⁻¹' B) := by
  refine ⟨isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨h.1.continuous.restrictPreimage,
    IsClosedMap.restrictPreimage h.1.isClosedMap U, fun x => ?_⟩,
    fun x hx => (h.2.1 x hx).restrictPreimage U x.2, fun b hb => ?_⟩
  · have h1 : U.restrictPreimage p ⁻¹' {x} = Subtype.val ⁻¹' (p ⁻¹' {(x : X)}) :=
      Set.ext fun y => Subtype.ext_iff
    rw [h1, IsInducing.subtypeVal.isCompact_preimage_iff]
    · exact h.1.isCompact_preimage isCompact_singleton
    · rintro y (hy : p y = x)
      exact ⟨⟨y, mem_preimage.2 (hy ▸ x.2)⟩, rfl⟩
  · obtain ⟨y, hy, hu⟩ := (h.2.2 b hb).1
    refine ⟨⟨⟨y, by rw [mem_preimage, hy]; exact b.2⟩, Subtype.ext hy, fun z hz =>
      Subtype.ext (hu z (congrArg Subtype.val hz))⟩, ?_⟩
    rintro V hV ⟨s, hs, hps⟩
    have h1 : Subtype.val '' V \ B = Subtype.val '' (V \ Subtype.val ⁻¹' B) :=
      (image_sdiff_preimage).symm
    refine (h.2.2 b hb).2 (Subtype.val '' V) (hU.isOpenMap_subtype_val.image_mem_nhds hV)
      ⟨Function.extend Subtype.val (fun x => (s x : M)) fun _ => y, ?_, ?_⟩ <;> rw [h1]
    · exact continuousOn_extend (continuous_subtype_val.comp_continuousOn hs) y
    · rintro _ ⟨x, hx, rfl⟩
      rw [Subtype.val_injective.extend_apply]
      exact congrArg Subtype.val (hps x hx)

/-- A branched double cover can be followed by a homeomorphism of the base. -/
theorem homeomorph_comp (h : IsBranchedDoubleCover p B) (g : X ≃ₜ Y) :
    IsBranchedDoubleCover (g ∘ p) (g '' B) := by
  refine ⟨g.isProperMap.comp h.1, fun y hy => ?_, ?_⟩
  · simpa using (h.2.1 (g.symm y) fun h' => hy ⟨_, h', g.apply_symm_apply y⟩).homeomorph_comp g
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨y, hy, hu⟩ := (h.2.2 b hb).1
    refine ⟨⟨y, congrArg g hy, fun z hz => hu z (g.injective hz)⟩, ?_⟩
    rintro V hV ⟨s, hs, hps⟩
    have h1 (x) (hx : x ∈ g ⁻¹' V \ B) : g x ∈ V \ g '' B :=
      ⟨hx.1, fun h' => hx.2 ((g.injective.mem_set_image).1 h')⟩
    exact (h.2.2 b hb).2 (g ⁻¹' V) (g.continuous.continuousAt.preimage_mem_nhds hV)
      ⟨s ∘ g, hs.comp g.continuous.continuousOn h1, fun x hx => g.injective (hps _ (h1 x hx))⟩

/-- Over the complement of its branch set, a branched double cover is a covering map. -/
theorem isCoveringMap_restrictPreimage (h : IsBranchedDoubleCover p B) :
    IsCoveringMap (Bᶜ.restrictPreimage p) :=
  (show IsCoveringMapOn p Bᶜ from fun x hx =>
    (h.2.1 x hx).to_isEvenlyCovered_preimage).isCoveringMap_restrictPreimage

/-- Over the complement of its branch set, a branched double cover has two points in every fibre. -/
theorem natCard_fiber_restrictPreimage (h : IsBranchedDoubleCover p B) (x : ↥Bᶜ) :
    Nat.card (Bᶜ.restrictPreimage p ⁻¹' {x}) = 2 := by
  simpa using ((h.2.1 x x.2).restrictPreimage Bᶜ x.2).natCard_fiber

/-- The part of a branched double cover over the complement of the branch set is path-connected,
when the complement is path-connected and the branch set is not empty. -/
theorem pathConnectedSpace_preimage_compl (h : IsBranchedDoubleCover p B) (hB : B.Nonempty)
    [PathConnectedSpace ↥Bᶜ] [LocallyPathConnectedSpace ↥Bᶜ] : PathConnectedSpace ↥(p ⁻¹' Bᶜ) := by
  have hq := isCoveringMap_restrictPreimage h
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥Bᶜ)
  have h2 := natCard_fiber_restrictPreimage h x
  obtain ⟨e⟩ : Nonempty (Bᶜ.restrictPreimage p ⁻¹' {x}) :=
    (Nat.card_pos_iff.1 (h2 ▸ two_pos)).1
  -- some loop exchanges the two points over `x`, since there is no section
  obtain ⟨γ, hγ⟩ : ∃ γ : FundamentalGroup ↥Bᶜ x, hq.monodromy γ e ≠ e := by
    by_contra! h'
    obtain ⟨s, -, hs⟩ := hq.exists_continuousMap_section_of_forall_monodromy_eq e h'
    obtain ⟨b, hb⟩ := hB
    obtain ⟨y, -⟩ := (h.2.2 b hb).1.exists
    have h3 : univ \ B = Subtype.val '' (univ : Set ↥Bᶜ) := by
      rw [image_univ, Subtype.range_coe, compl_eq_univ_sdiff]
    refine (h.2.2 b hb).2 univ Filter.univ_mem
      ⟨Function.extend Subtype.val (fun x => (s x : M)) fun _ => y, ?_, ?_⟩ <;> rw [h3]
    · exact continuousOn_extend (continuous_subtype_val.comp s.continuous).continuousOn y
    · rintro _ ⟨x, -, rfl⟩
      rw [Subtype.val_injective.extend_apply]
      exact congrArg Subtype.val (hs x)
  have hj : ∀ e', Joined (e : ↥(p ⁻¹' Bᶜ)) (e' : Bᶜ.restrictPreimage p ⁻¹' {x}) := fun e' => by
    by_cases he' : e' = e
    · rw [he']
    · obtain ⟨e₂, -, hu⟩ := (Nat.card_eq_two_iff' e).1 h2
      rw [(hu e' he').trans (hu _ hγ).symm]
      obtain ⟨Γ, -⟩ := Quotient.exists_rep (hq.liftPathQuotient γ e)
      exact ⟨Γ⟩
  have key (a : ↥(p ⁻¹' Bᶜ)) : Joined (e : ↥(p ⁻¹' Bᶜ)) a := by
    let δ : Path (Bᶜ.restrictPreimage p a) x := PathConnectedSpace.somePath _ _
    let Γ := hq.liftPath δ a δ.source
    have hΓ0 : Γ 0 = a := hq.liftPath_zero δ a δ.source
    have hΓ1 : Bᶜ.restrictPreimage p (Γ 1) = x :=
      (congrFun (hq.liftPath_lifts δ a δ.source) 1).trans δ.target
    exact (hj ⟨Γ 1, hΓ1⟩).trans (Joined.symm ⟨⟨Γ, hΓ0, rfl⟩⟩)
  exact ⟨⟨e⟩, fun a a' => (key a).symm.trans (key a')⟩

/-- Two double covers branched along the same set are isomorphic if they are so over its
complement. -/
theorem exists_homeomorph_of_compl (h : IsBranchedDoubleCover p B) (h' : IsBranchedDoubleCover p' B)
    (φ : ↥(p ⁻¹' Bᶜ) ≃ₜ ↥(p' ⁻¹' Bᶜ)) (hφ : ∀ a, p' (φ a) = p a) :
    ∃ ψ : M ≃ₜ M', ∀ y, p' (ψ y) = p y := by
  obtain ⟨F, hF, hpF, hFφ⟩ := exists_extension h h' φ.continuous hφ
  obtain ⟨G, hG, hpG, hGφ⟩ := exists_extension h' h φ.symm.continuous
    fun a => by simpa using (hφ (φ.symm a)).symm
  refine ⟨⟨⟨F, G, fun y => ?_, fun y => ?_⟩, hF, hG⟩, hpF⟩
  · by_cases hy : p y ∈ B
    · exact (h.2.2 _ hy).1.unique ((hpG _).trans (hpF _)) rfl
    · rw [hFφ ⟨y, hy⟩, hGφ, φ.symm_apply_apply]
  · by_cases hy : p' y ∈ B
    · exact (h'.2.2 _ hy).1.unique ((hpF _).trans (hpG _)) rfl
    · rw [hGφ ⟨y, hy⟩, hFφ, φ.apply_symm_apply]

/-- **Uniqueness.**  Two double covers branched along the same set are isomorphic, when the
fundamental group of its complement has only one non-trivial homomorphism to the group with two
elements. -/
theorem exists_homeomorph (h : IsBranchedDoubleCover p B) (h' : IsBranchedDoubleCover p' B)
    (hB : B.Nonempty) [PathConnectedSpace ↥Bᶜ] [LocallyPathConnectedSpace ↥Bᶜ] (x : ↥Bᶜ)
    (hχ : ∀ χ χ' : FundamentalGroup ↥Bᶜ x →* Multiplicative (ZMod 2), χ ≠ 1 → χ' ≠ 1 → χ = χ') :
    ∃ φ : M ≃ₜ M', ∀ y, p' (φ y) = p y := by
  have := pathConnectedSpace_preimage_compl h hB
  have := pathConnectedSpace_preimage_compl h' hB
  obtain ⟨φ, hφ⟩ := (isCoveringMap_restrictPreimage h).exists_homeomorph_of_card_fiber_eq_two
    (isCoveringMap_restrictPreimage h') (natCard_fiber_restrictPreimage h x)
    (natCard_fiber_restrictPreimage h' x) hχ
  exact exists_homeomorph_of_compl h h' φ fun a => congrArg Subtype.val (hφ a)

/-- A branched double cover is the map `(z, t) ↦ (z², t)` in suitable charts, when the base has
charts in which the branch set is the axis `z = 0`. -/
theorem isDoubleBranchedCover (h : IsBranchedDoubleCover p B)
    (hB : ∀ b ∈ B, ∃ e : OpenPartialHomeomorph X (ℂ × ℝ), b ∈ e.source ∧
      ∀ x ∈ e.source, x ∈ B ↔ (e x).1 = 0) : Manifold3.IsDoubleBranchedCover p B := by
  refine ⟨h.2.1, fun b hb => (BranchedCover.exists_charts_sq_iff_polarDouble p B b).1 ?_⟩
  obtain ⟨e, hbe, he⟩ := hB b hb
  obtain ⟨c, hbc, hct, hc⟩ := e.exists_univ_of_straighten he hbe hb
  -- the restriction to the domain of the chart, in the coordinates of the chart
  let g : c.source ≃ₜ ℝ × ℂ := c.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr hct).trans ((Homeomorph.Set.univ _).trans (Homeomorph.prodComm _ _)))
  have h1 := homeomorph_comp (restrictPreimage h c.open_source) g
  have h2 : g '' (Subtype.val ⁻¹' B) = {q : ℝ × ℂ | q.2 = 0} := by
    ext q
    obtain ⟨x, rfl⟩ := g.surjective q
    rw [g.injective.mem_set_image]
    exact hc x x.2
  rw [h2] at h1
  have hpc : PathConnectedSpace ↥({q : ℝ × ℂ | q.2 = 0}ᶜ) :=
    FundamentalGroup.pathConnectedSpace_of_circleProd BranchedCover.puncturedHomeomorph
  have hopen : IsOpen ({q : ℝ × ℂ | q.2 = 0}ᶜ) :=
    (isClosed_eq continuous_snd continuous_const).isOpen_compl
  have hlpc : LocallyPathConnectedSpace ↥({q : ℝ × ℂ | q.2 = 0}ᶜ) :=
    hopen.locallyPathConnectedSpace
  obtain ⟨φ, hφ⟩ := exists_homeomorph h1 (prod_sq ℝ) ⟨(0, 0), rfl⟩ ⟨(0, 1), by simp⟩
    fun χ χ' => BranchedCover.monoidHom_zmod_two_eq_of_punctured _
  let d : OpenPartialHomeomorph M (ℂ × ℝ) := BranchedCover.chartOfSubtype
    (φ.trans (Homeomorph.prodComm _ _)).toOpenPartialHomeomorph
    (c.open_source.preimage h.1.continuous) (0, 0)
  have hd : d.source = p ⁻¹' c.source := by
    rw [BranchedCover.chartOfSubtype_source]
    exact image_univ.trans Subtype.range_coe
  refine ⟨d, c, hbc, hd, by rw [hct]; rfl, fun y hy => ?_, hc⟩
  rw [hd] at hy
  have h3 : d y = ((φ ⟨y, hy⟩).2, (φ ⟨y, hy⟩).1) :=
    BranchedCover.chartOfSubtype_apply_coe _ (c.open_source.preimage h.1.continuous) _ ⟨y, hy⟩
  rw [h3]
  exact (congrArg Prod.swap (hφ ⟨y, hy⟩)).symm

end Published3.BranchedDoubleCover
