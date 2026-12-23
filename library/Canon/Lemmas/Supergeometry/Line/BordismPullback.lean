import Canon.Lemmas.Supergeometry.Line.GermLift

/-!
# Pullbacks of bordisms

## Main results

* `Supermanifold.LineBordism.exists_pullback`: a bordism over `S` has a pullback along every
  morphism to `S`.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

namespace Supermanifold

variable {S' S : Supermanifold.{0}} {f : Hom S' S}

/-- If one of two morphisms is proper on a set, then so is its pullback on the preimage. -/
theorem IsProductOn.isProperMap_preimage {A B D : Supermanifold.{0}} {f : Hom A S} {p : Hom B S}
    {a : Hom D A} {b : Hom D B} (h : IsProductOn f p ⊤ a b) {C : Set B.space}
    (hC : IsProperMap fun y : C => p y) : IsProperMap fun x : b ⁻¹' C => a x := by
  refine isProperMap_iff_ultrafilter.2
    ⟨a.toContinuousMap.continuous.comp continuous_subtype_val, fun U s hU => ?_⟩
  have hb : Tendsto ((fun y : C => p y) ∘ C.restrictPreimage b) U (𝓝 (f s)) :=
    ((f.toContinuousMap.continuous.tendsto s).comp hU).congr fun x =>
      congrArg (fun k : Hom D S => k x) h.comm
  obtain ⟨y, hy, hUy⟩ := hC.ultrafilter_le_nhds_of_tendsto (𝒰 := U.map (C.restrictPreimage b))
    (tendsto_map' hb)
  obtain ⟨x, ⟨rfl, hx⟩, -⟩ := h.existsUnique_point s y hy
  refine ⟨⟨x, (hx.symm ▸ y.2 : b x ∈ C)⟩, rfl, tendsto_subtype_rng.2 (h.tendsto_nhds_iff.2
    ⟨hU, hx.symm ▸ (continuous_subtype_val.tendsto y).comp hUy⟩)⟩

/-- An ultrafilter whose projection converges and that contains the neighbourhoods of the core of an
object converges to a point of the core. -/
theorem LineObject.exists_le_nhds (Y : LineObject S) {U : Ultrafilter Y.total.space}
    (hU : ↑U ≤ 𝓝ˢ (range Y.incl)) {s : S.space} (hs : Tendsto Y.proj U (𝓝 s)) :
    ∃ y ∈ range Y.incl, ↑U ≤ 𝓝 y := by
  by_contra! h
  let p := Y.proj.comp Y.incl
  obtain ⟨O, hO, hsO, hOU⟩ : ∃ O, IsOpen O ∧ Y.incl '' (p ⁻¹' {s}) ⊆ O ∧ O ∉ U := by
    refine ((Y.isProperMap_core.isCompact_preimage isCompact_singleton).image
      Y.incl.toContinuousMap.continuous).induction_on (p := fun K => ∃ O, IsOpen O ∧ K ⊆ O ∧ O ∉ U)
        ⟨∅, isOpen_empty, subset_rfl, U.empty_notMem⟩ (fun _ _ h ⟨O, hO, hK, hOU⟩ =>
          ⟨O, hO, h.trans hK, hOU⟩) ?_ ?_
    · rintro _ _ ⟨O, hO, hK, hOU⟩ ⟨O', hO', hK', hOU'⟩
      exact ⟨O ∪ O', hO.union hO', union_subset_union hK hK',
        fun h => (Ultrafilter.union_mem_iff.1 h).elim hOU hOU'⟩
    · rintro _ ⟨y, -, rfl⟩
      obtain ⟨O, ⟨hy, hO⟩, hOU⟩ : ∃ O, (Y.incl y ∈ O ∧ IsOpen O) ∧ O ∉ U := by
        by_contra! h'
        exact h _ ⟨y, rfl⟩ ((nhds_basis_opens _).ge_iff.2 h')
      exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hy), O, hO, subset_rfl, hOU⟩
  have hD : IsClosed (p '' (Y.incl ⁻¹' Oᶜ)) := Y.isProperMap_core.isClosedMap _
    (hO.isClosed_compl.preimage Y.incl.toContinuousMap.continuous)
  obtain ⟨E, hE, hEc, hED⟩ := exists_mem_nhds_isClosed_subset (hD.isOpen_compl.mem_nhds (x := s) (by
    rintro ⟨y, hy, rfl⟩
    exact hy (hsO ⟨y, rfl, rfl⟩)))
  refine (Ultrafilter.union_mem_iff.1 (hU ((hO.union (hEc.isOpen_compl.preimage
    Y.proj.toContinuousMap.continuous)).mem_nhdsSet.2 ?_))).elim hOU fun h =>
      Ultrafilter.compl_mem_iff_notMem.1 h (hs hE)
  rintro _ ⟨y, rfl⟩
  by_cases hy : Y.incl y ∈ O
  · exact .inl hy
  · exact .inr fun h => hED h ⟨y, hy, rfl⟩

namespace LineFamily

variable {Z' F' : LineFamily S'} {Z F : LineFamily S} {ψ : Isometry f Z' Z} {φ : Isometry f F' F}
  (hψ : IsProductOn f Z.proj ⊤ Z'.proj ψ.map) (hφ : IsProductOn f F.proj ⊤ F'.proj φ.map)
  {κ : LocalHom Z.total F.total} {l : Hom (Z'.total.sub (κ.comp (.ofHom ψ.map)).domain) F'.total}
  (hl : φ.map.comp l = (κ.comp (.ofHom ψ.map)).map)

include hψ hφ hl

/-- The image of the preimage of a set under the pullback of an isometry. -/
theorem image_preimage_eq (hκ : IsIsometry (.id S) Z F κ) (hl' : IsIsometry (.id S') Z' F' ⟨_, l⟩)
    (A : Set Z.total.space) :
    LocalHom.image ⟨_, l⟩ (ψ.map ⁻¹' A) = φ.map ⁻¹' κ.image A := by
  have hx (x) : φ.map (l x) = κ.map ⟨ψ.map x.1, (LocalHom.mem_domain_comp.1 x.2).2⟩ :=
    congrArg (fun k : Hom _ F.total => k x) hl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hA, rfl⟩
    exact ⟨⟨_, (LocalHom.mem_domain_comp.1 x.2).2⟩, hA, (hx x).symm⟩
  · rintro z ⟨a, hA, ha⟩
    have hz : F.proj (φ.map z) = f (F'.proj z) :=
      congrArg (fun k : Hom F'.total S => k z) φ.proj_comp
    obtain ⟨x, ⟨hxz, hxa⟩, -⟩ := hψ.existsUnique_point (F'.proj z) a.1
      ((hκ.proj_apply a).symm.trans ((congrArg F.proj ha).trans hz))
    have hd : x ∈ (κ.comp (.ofHom ψ.map)).domain :=
      LocalHom.mem_domain_comp.2 ⟨trivial, (hxa ▸ a.2 : ψ.map x ∈ κ.domain)⟩
    refine ⟨⟨x, hd⟩, (hxa ▸ hA : ψ.map x ∈ A), (hφ.existsUnique_point _ _ hz).unique
      ⟨(hl'.proj_apply ⟨x, hd⟩).trans hxz, (hx _).trans (Eq.trans ?_ ha)⟩ ⟨rfl, rfl⟩⟩
    exact congrArg κ.map (Subtype.ext hxa)

end LineFamily

/-- If near a point only images of points near the core belong to the image of a set, then the same
holds for the pullbacks. -/
theorem LineObject.IsPullback.eventually_mem_image {Z' : LineObject S'} {Z : LineObject S}
    {ψ : LineFamily.Isometry f Z'.toLineFamily Z.toLineFamily} {j : Hom Z'.core Z.core}
    (h : IsPullback ψ j) {F' : LineFamily S'} {F : LineFamily S} {φ : LineFamily.Isometry f F' F}
    (hφ : IsProductOn f F.proj ⊤ F'.proj φ.map) {κ : LocalHom Z.total F.total}
    {l : Hom (Z'.total.sub (κ.comp (.ofHom ψ.map)).domain) F'.total}
    (hl : φ.map.comp l = (κ.comp (.ofHom ψ.map)).map)
    (hκ : LineFamily.IsIsometry (.id S) Z.toLineFamily F κ)
    (hl' : LineFamily.IsIsometry (.id S') Z'.toLineFamily F' ⟨_, l⟩) {A : Set Z.total.space}
    {z : F'.total.space} (hz : ∀ V : Opens Z.total.space, range Z.incl ⊆ V →
      ∀ᶠ w in 𝓝 (φ.map z), w ∈ κ.image A → w ∈ κ.image (V ∩ A))
    {V' : Opens Z'.total.space} (hV' : range Z'.incl ⊆ V') : ∀ᶠ w in 𝓝 z,
      w ∈ LocalHom.image ⟨_, l⟩ (ψ.map ⁻¹' A) → w ∈ LocalHom.image ⟨_, l⟩ (V' ∩ ψ.map ⁻¹' A) := by
  have hi := LineFamily.image_preimage_eq h.isProductOn hφ hl hκ hl'
  by_contra hf
  let G : Filter (Z'.total.sub (κ.comp (.ofHom ψ.map)).domain).space :=
    comap (fun x => (l x, ψ.map x.1)) (𝓝 z ×ˢ 𝓝ˢ (range Z.incl)) ⊓ 𝓟 {x | x.1 ∉ V'}
  have hG : G.NeBot := by
    refine inf_principal_neBot_iff.2 fun U hU => ?_
    obtain ⟨t, ht, hU⟩ := mem_comap.1 hU
    obtain ⟨Q, hQ, N, hN, hQN⟩ := mem_prod_iff.1 ht
    obtain ⟨V, hV, hZV, hVN⟩ := mem_nhdsSet_iff_exists.1 hN
    obtain ⟨w, hw, hw₁, hw₂⟩ := ((not_eventually.1 hf).and_eventually
      ((φ.map.toContinuousMap.continuous.continuousAt.eventually (hz ⟨V, hV⟩ hZV)).and hQ)).exists
    rw [Classical.not_imp, hi A] at hw
    have hw₃ : w ∈ φ.map ⁻¹' κ.image (V ∩ A) := hw₁ hw.1
    rw [← hi] at hw₃
    obtain ⟨x, ⟨hxV, hxA⟩, rfl⟩ := hw₃
    exact ⟨x, hU (hQN ⟨hw₂, hVN hxV⟩), fun hx => hw.2 ⟨x, ⟨hx, hxA⟩, rfl⟩⟩
  have hG₁ : ∀ {T : Set (F'.total.space × Z.total.space)}, T ∈ 𝓝 z ×ˢ 𝓝ˢ (range Z.incl) →
      ∀ᶠ x in (Ultrafilter.of G : Filter _), (l x, ψ.map x.1) ∈ T := fun hT =>
    Ultrafilter.of_le G (mem_inf_of_left (preimage_mem_comap hT))
  have hl₁ : Tendsto l (Ultrafilter.of G) (𝓝 z) := fun Q hQ =>
    (hG₁ (prod_mem_prod hQ univ_mem)).mono fun x hx => hx.1
  have hs : Tendsto (fun x : (κ.comp (.ofHom ψ.map)).domain => Z'.proj x.1) (Ultrafilter.of G)
      (𝓝 (F'.proj z)) :=
    ((F'.proj.toContinuousMap.continuous.tendsto z).comp hl₁).congr fun x => hl'.proj_apply x
  have hψ : ∀ x, Z.proj (ψ.map x) = f (Z'.proj x) := fun x =>
    congrArg (fun k : Hom Z'.total S => k x) ψ.proj_comp
  obtain ⟨y, hy, hy'⟩ := Z.exists_le_nhds (U := (Ultrafilter.of G).map fun x => ψ.map x.1)
    (s := f (F'.proj z)) (fun N hN => (hG₁ (prod_mem_prod univ_mem hN)).mono fun x hx => hx.2)
    (tendsto_map'_iff.2 (((f.toContinuousMap.continuous.tendsto _).comp hs).congr fun x =>
      (hψ x.1).symm))
  have hy₁ : Tendsto (fun x : (κ.comp (.ofHom ψ.map)).domain => ψ.map x.1) (Ultrafilter.of G)
    (𝓝 y) := hy'
  obtain ⟨x, ⟨hx, rfl⟩, -⟩ := h.isProductOn.existsUnique_point (F'.proj z) y
    (tendsto_nhds_unique ((Z.proj.toContinuousMap.continuous.tendsto y).comp hy₁)
      (((f.toContinuousMap.continuous.tendsto _).comp hs).congr fun x => (hψ x.1).symm))
  have hx₁ := h.isProductOn.tendsto_nhds_iff.2 ⟨hx ▸ hs, hy₁⟩
  obtain ⟨a, ha, ha'⟩ := ((hx₁.eventually (V'.2.mem_nhds (hV' ((h.mem_core x).2 hy)))).and
    (Ultrafilter.of_le G (mem_inf_of_right (mem_principal_self _)))).exists
  exact ha' ha

namespace LineBordism

variable {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}

/-- A bordism over `S` has a pullback along every morphism to `S`. -/
theorem exists_pullback {φ₀ : LineFamily.Isometry f Y₀'.toLineFamily Y₀.toLineFamily}
    {φ₁ : LineFamily.Isometry f Y₁'.toLineFamily Y₁.toLineFamily} {j₀ : Hom Y₀'.core Y₀.core}
    {j₁ : Hom Y₁'.core Y₁.core} (h₀ : LineObject.IsPullback φ₀ j₀)
    (h₁ : LineObject.IsPullback φ₁ j₁) (B : LineBordism Y₀ Y₁) :
    ∃ (B' : LineBordism Y₀' Y₁') (φ : LineFamily.Isometry f B'.family B.family)
      (hφ : ∀ x, x ∈ B'.core ↔ φ.map x ∈ B.core),
      IsProductOn f B.family.proj ⊤ B'.family.proj φ.map ∧
      B.incoming.comp h₀.map.germ = (φ.map.germ fun x => (hφ x).1).comp B'.incoming ∧
      B.outgoing.comp h₁.map.germ = (φ.map.germ fun x => (hφ x).1).comp B'.outgoing := by
  obtain ⟨F', φ, hφ, -⟩ := B.family.exists_pullback f
  obtain ⟨l₀, hl₀, hi₀⟩ := LineFamily.exists_isometry_comp_eq (g := .id S') hφ
    (B.isIsometry_source.comp φ₀.isIsometry)
  obtain ⟨l₁, hl₁, hi₁⟩ := LineFamily.exists_isometry_comp_eq (g := .id S') hφ
    (B.isIsometry_target.comp φ₁.isIsometry)
  have e₀ := LineFamily.image_preimage_eq h₀.isProductOn hφ hl₀ B.isIsometry_source hi₀
  have e₁ := LineFamily.image_preimage_eq h₁.isProductOn hφ hl₁ B.isIsometry_target hi₁
  let κ₀ : LocalHom Y₀'.total F'.total := ⟨_, l₀⟩
  let κ₁ : LocalHom Y₁'.total F'.total := ⟨_, l₁⟩
  have hp₀ : (Y₀'.plus : Set Y₀'.total.space) = φ₀.map ⁻¹' Y₀.plus := Set.ext h₀.mem_plus
  have hp₁ : (Y₁'.plus : Set Y₁'.total.space) = φ₁.map ⁻¹' Y₁.plus := Set.ext h₁.mem_plus
  have hm₁ : (Y₁'.minus : Set Y₁'.total.space) = φ₁.map ⁻¹' Y₁.minus := Set.ext h₁.mem_minus
  have hc₁ : range Y₁'.incl = φ₁.map ⁻¹' range Y₁.incl := Set.ext h₁.mem_core
  have hr : remainder κ₀ κ₁ = φ.map ⁻¹' B.core := by
    rw [remainder, hp₀, hm₁, e₀, e₁]
    rfl
  have hinj {Z' : LineObject S'} {Z : LineObject S}
      {ψ : LineFamily.Isometry f Z'.toLineFamily Z.toLineFamily} {j : Hom Z'.core Z.core}
      (h : LineObject.IsPullback ψ j) {κ : LocalHom Z.total B.family.total}
      {l : Hom (Z'.total.sub (κ.comp (.ofHom ψ.map)).domain) F'.total}
      (hl : φ.map.comp l = (κ.comp (.ofHom ψ.map)).map)
      (hi : LineFamily.IsIsometry (.id S') Z'.toLineFamily F' ⟨_, l⟩) {A : Set Z.total.space}
      (hκ : InjOn κ.map (Subtype.val ⁻¹' A)) : InjOn l (Subtype.val ⁻¹' (ψ.map ⁻¹' A)) := by
    intro x hx y hy hxy
    have hz (x) : φ.map (l x) = κ.map ⟨ψ.map x.1, (LocalHom.mem_domain_comp.1 x.2).2⟩ :=
      congrArg (fun k : Hom _ B.family.total => k x) hl
    have h₂ := hκ (x₁ := ⟨_, (LocalHom.mem_domain_comp.1 x.2).2⟩)
      (x₂ := ⟨_, (LocalHom.mem_domain_comp.1 y.2).2⟩) hx hy
      ((hz x).symm.trans ((congrArg φ.map hxy).trans (hz y)))
    have h₃ : Z'.proj x.1 = Z'.proj y.1 :=
      (hi.proj_apply x).symm.trans ((congrArg F'.proj hxy).trans (hi.proj_apply y))
    exact Subtype.ext ((h.isProductOn.existsUnique_point (Z'.proj y.1) (ψ.map y.1)
      (congrArg (fun k : Hom Z'.total S => k y.1) ψ.proj_comp)).unique
        ⟨h₃, congrArg Subtype.val h₂⟩ ⟨rfl, rfl⟩)
  let B' : LineBordism Y₀' Y₁' :=
    { family := F'
      source := κ₀
      target := κ₁
      isIsometry_source := hi₀
      isIsometry_target := hi₁
      core_subset_source := fun x hx =>
        LocalHom.mem_domain_comp.2 ⟨trivial, B.core_subset_source ((h₀.mem_core x).1 hx)⟩
      core_subset_target := fun x hx =>
        LocalHom.mem_domain_comp.2 ⟨trivial, B.core_subset_target ((h₁.mem_core x).1 hx)⟩
      injOn_source := hp₀ ▸ hinj h₀ hl₀ hi₀ B.injOn_source
      injOn_target := hp₁ ▸ hinj h₁ hl₁ hi₁ B.injOn_target
      disjoint_source := by
        rw [hp₀, hm₁, hc₁, ← preimage_union, e₀, e₁]
        exact B.disjoint_source.preimage _
      disjoint_target := by
        rw [hp₁, hm₁, hc₁, ← preimage_union, e₁, e₁]
        exact B.disjoint_target.preimage _
      isProperMap_core := by
        rw [hr]
        exact hφ.isProperMap_preimage B.isProperMap_core
      isThickening := fun V₀ V₁ hV₀ hV₁ z hz => by
        rw [hr] at hz
        have hd := disjoint_left.1 B.disjoint_source
        have h₂ := h₀.eventually_mem_image hφ hl₀ B.isIsometry_source hi₀ (A := Y₀.plus) (z := z)
          (fun V hV => mem_of_superset (mem_interior_iff_mem_nhds.1 (B.isThickening V ⊤ hV
            (fun _ _ => trivial) hz)) fun w hw hwp => by
              rcases hw with (hw | hw) | hw
              · exact absurd (.inl hwp) hw
              · exact hw
              · exact absurd (B.target.image_mono (fun _ h => .inl h.2) hw) (hd hwp)) hV₀
        have h₃ := h₁.eventually_mem_image hφ hl₁ B.isIsometry_target hi₁ (A := Y₁.minus) (z := z)
          (fun V hV => mem_of_superset (mem_interior_iff_mem_nhds.1 (B.isThickening ⊤ V
            (fun _ _ => trivial) hV hz)) fun w hw hwm => by
              rcases hw with (hw | hw) | hw
              · exact absurd (.inr hwm) hw
              · exact absurd (B.target.image_mono (fun _ h => .inl h) hwm)
                  (hd (B.source.image_mono (fun _ h => h.2) hw))
              · exact hw) hV₁
        rw [← hp₀] at h₂
        rw [← hm₁] at h₃
        refine mem_interior_iff_mem_nhds.2 ((h₂.and h₃).mono fun w hw => ?_)
        by_cases hw₀ : w ∈ κ₀.image Y₀'.plus
        · exact .inl (.inr (hw.1 hw₀))
        by_cases hw₁ : w ∈ κ₁.image Y₁'.minus
        · exact .inr (hw.2 hw₁)
        · exact .inl (.inl (not_or.2 ⟨hw₀, hw₁⟩)) }
  have g₀ : (B.source.comp (.ofHom φ₀.map)).AgreeNear (range Y₀'.incl) ⟨_, φ.map.comp l₀⟩ :=
    hl₀ ▸ .refl _ B'.core_subset_source
  have g₁ : (B.target.comp (.ofHom φ₁.map)).AgreeNear (range Y₁'.incl) ⟨_, φ.map.comp l₁⟩ :=
    hl₁ ▸ .refl _ B'.core_subset_target
  exact ⟨B', φ, fun x => Iff.of_eq (congrArg (x ∈ ·) hr), hφ,
    Quot.sound (g₀.trans (LocalHom.ofHom_comp_agreeNear φ.map κ₀ B'.core_subset_source).symm),
    Quot.sound (g₁.trans (LocalHom.ofHom_comp_agreeNear φ.map κ₁ B'.core_subset_target).symm)⟩

end LineBordism

end Supermanifold

end
