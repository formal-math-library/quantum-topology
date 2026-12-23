import Canon.Models.ConvexUnionFinite

open CategoryTheory Limits Set Topology MayerVietorisExact Module

noncomputable section

namespace EulerCharModels

section Definition

variable {M : Type} [TopologicalSpace M]

def HasFiniteImage {V U : Set M} (h : V ⊆ U) (n : ℕ) : Prop :=
  ∀ k, FiniteDimensional ℚ (LinearMap.range (inclH ℚ k h).hom) ∧ (n ≤ k → inclH ℚ k h = 0)

def ImageFinite (K : Set M) : Prop :=
  ∀ U, IsOpen U → K ⊆ U → ∃ V, IsOpen V ∧ K ⊆ V ∧ ∃ (h : V ⊆ U) (n : ℕ), HasFiniteImage h n

theorem inclH_comp (k : ℕ) {W V U : Set M} (h₁ : W ⊆ V) (h₂ : V ⊆ U) :
    inclH ℚ k h₁ ≫ inclH ℚ k h₂ = inclH ℚ k (h₁.trans h₂) := by
  rw [← Functor.map_comp]
  rfl

namespace HasFiniteImage

variable {W V U U' : Set M} {n : ℕ}

theorem mono {h : V ⊆ U} (hf : HasFiniteImage h n) {m : ℕ} (hm : n ≤ m) :
    HasFiniteImage h m :=
  fun k => ⟨(hf k).1, fun hk => (hf k).2 (hm.trans hk)⟩

theorem comp_left {h : V ⊆ U} (hf : HasFiniteImage h n) (hW : W ⊆ V) :
    HasFiniteImage (hW.trans h) n := by
  intro k
  have := (hf k).1
  refine ⟨?_, fun hk => ?_⟩
  · rw [← inclH_comp k hW h, ModuleCat.hom_comp]
    exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  · rw [← inclH_comp k hW h, (hf k).2 hk, comp_zero]

theorem comp_right {h : V ⊆ U} (hf : HasFiniteImage h n) (hU : U ⊆ U') :
    HasFiniteImage (h.trans hU) n := by
  intro k
  have := (hf k).1
  refine ⟨?_, fun hk => ?_⟩
  · rw [← inclH_comp k h hU, ModuleCat.hom_comp, LinearMap.range_comp]
    infer_instance
  · rw [← inclH_comp k h hU, (hf k).2 hk, zero_comp]

end HasFiniteImage

theorem hasFiniteImage_of_hasFiniteHomology {V U : Set M} (h : V ⊆ U) {n : ℕ}
    (hV : HasFiniteHomology V n) : HasFiniteImage h n := by
  intro k
  have := hV.1 k
  refine ⟨LinearMap.finiteDimensional_range _, fun hk => ?_⟩
  have hz := (finrank_zero_iff_forall_zero (K := ℚ)).1 (hV.2 k hk)
  ext x
  rw [hz x, map_zero, map_zero]

theorem imageFinite_of_forall_hasFiniteHomology {K : Set M}
    (h : ∀ U, IsOpen U → K ⊆ U → ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ∃ n, HasFiniteHomology V n) :
    ImageFinite K := by
  intro U hU hKU
  obtain ⟨V, hV, hKV, hVU, n, hn⟩ := h U hU hKU
  exact ⟨V, hV, hKV, hVU, n, hasFiniteImage_of_hasFiniteHomology hVU hn⟩

theorem ImageFinite.of_forall_subset {K : Set M}
    (h : ∀ U, IsOpen U → K ⊆ U → ∃ U', IsOpen U' ∧ K ⊆ U' ∧ U' ⊆ U ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∃ (h : V ⊆ U') (n : ℕ), HasFiniteImage h n) :
    ImageFinite K := by
  intro U hU hKU
  obtain ⟨U', -, -, hU'U, V, hV, hKV, hVU', n, hn⟩ := h U hU hKU
  exact ⟨V, hV, hKV, hVU'.trans hU'U, n, hn.comp_right hU'U⟩

theorem ImageFinite.exists_subset {K : Set M} (hK : ImageFinite K) {U O : Set M}
    (hU : IsOpen U) (hKU : K ⊆ U) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧ ∃ (h : V ⊆ U) (n : ℕ), HasFiniteImage h n := by
  obtain ⟨V, hV, hKV, hVU, n, hn⟩ := hK U hU hKU
  exact ⟨V ∩ O, hV.inter hO, subset_inter hKV hKO, inter_subset_right,
    inter_subset_left.trans hVU, n, hn.comp_left inter_subset_left⟩

theorem imageFinite_empty : ImageFinite (∅ : Set M) :=
  imageFinite_of_forall_hasFiniteHomology fun _ _ _ =>
    ⟨∅, isOpen_empty, empty_subset _, empty_subset _, 0,
      have : IsEmpty ↥(∅ : Set M) := ⟨fun x => x.2⟩
      hasFiniteHomology_of_isEmpty _⟩

theorem imageFinite_univ_of_hasFiniteHomology {n : ℕ} (hM : HasFiniteHomology M n) :
    ImageFinite (univ : Set M) :=
  imageFinite_of_forall_hasFiniteHomology fun _ _ hU =>
    ⟨univ, isOpen_univ, subset_rfl, hU, n, hM.of_homeomorph (Homeomorph.Set.univ M).symm⟩

theorem hasFiniteHomology_of_hasFiniteImage_refl {V : Set M} {n : ℕ}
    (hf : HasFiniteImage (subset_refl V) n) : HasFiniteHomology V n := by
  have hid : ∀ k, inclH ℚ k (subset_refl V) = 𝟙 _ := fun k => by
    rw [← (FR ℚ k).map_id]
    rfl
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · have := (hf k).1
    rw [hid, ModuleCat.hom_id, LinearMap.range_id] at this
    exact Module.Finite.equiv (Submodule.topEquiv (R := ℚ))
  · have hz : IsZero (HR k V) := (IsZero.iff_id_eq_zero _).2 ((hid k).symm.trans ((hf k).2 hk))
    have : Subsingleton (HR k V) := ModuleCat.isZero_iff_subsingleton.1 hz
    exact finrank_zero_of_subsingleton

theorem hasFiniteHomology_of_imageFinite_univ (h : ImageFinite (univ : Set M)) :
    ∃ n, HasFiniteHomology M n := by
  obtain ⟨V, -, hV, hVU, n, hn⟩ := h univ isOpen_univ subset_rfl
  obtain rfl := eq_univ_of_univ_subset hV
  exact ⟨n, (hasFiniteHomology_of_hasFiniteImage_refl hn).of_homeomorph
    (Homeomorph.Set.univ M)⟩

end Definition

section Transport

variable {N M : Type} [TopologicalSpace N] [TopologicalSpace M]

theorem HasFiniteImage.image {f : N → M} (hf : IsEmbedding f) {V' U' : Set N} {U : Set M}
    {h : V' ⊆ U'} {n : ℕ} (hfi : HasFiniteImage h n) (hU : f '' U' ⊆ U) :
    HasFiniteImage ((image_mono h).trans hU) n := by
  let φ := hf.homeomorphImage V'
  let g : C(U', U) := ⟨fun u => ⟨f u, hU (mem_image_of_mem f u.2)⟩,
    (hf.continuous.comp continuous_subtype_val).subtype_mk _⟩
  intro k
  let ψ := (FR ℚ k).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of V') (Y := TopCat.of ↥(f '' V')) φ)
  have hsq : ψ.hom ≫ inclH ℚ k ((image_mono h).trans hU) =
      inclH ℚ k h ≫ (FR ℚ k).map (TopCat.ofHom g) := by
    rw [Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
  have hsurj : LinearMap.range ψ.hom.hom = ⊤ := ModuleCat.range_eq_top_of_epi _
  have := (hfi k).1
  refine ⟨?_, fun hk => ?_⟩
  · rw [← LinearMap.range_comp_of_range_eq_top _ hsurj, ← ModuleCat.hom_comp, hsq,
      ModuleCat.hom_comp, LinearMap.range_comp]
    infer_instance
  · rw [← cancel_epi ψ.hom, comp_zero, hsq, (hfi k).2 hk, zero_comp]

theorem ImageFinite.image_of_isOpenEmbedding {f : N → M} (hf : IsOpenEmbedding f) {K : Set N}
    (hK : ImageFinite K) : ImageFinite (f '' K) := by
  intro U hU hKU
  obtain ⟨V', hV', hKV', hV'U', n, hn⟩ :=
    hK (f ⁻¹' U) (hU.preimage hf.continuous) (image_subset_iff.1 hKU)
  exact ⟨f '' V', hf.isOpenMap _ hV', image_mono hKV', _, n,
    hn.image hf.isEmbedding (image_preimage_subset f U)⟩

theorem ImageFinite.image_homeomorph (e : N ≃ₜ M) {K : Set N} (hK : ImageFinite K) :
    ImageFinite (e '' K) :=
  hK.image_of_isOpenEmbedding e.isOpenEmbedding

end Transport

section Shrink

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem exists_shrink {K₁ K₂ V'₁ V'₂ O : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hV'₁ : IsOpen V'₁) (hV'₂ : IsOpen V'₂) (hO : IsOpen O) (h₁ : K₁ ⊆ V'₁) (h₂ : K₂ ⊆ V'₂)
    (hKO : K₁ ∩ K₂ ⊆ O) :
    ∃ V₁ V₂, IsOpen V₁ ∧ IsOpen V₂ ∧ K₁ ⊆ V₁ ∧ K₂ ⊆ V₂ ∧ V₁ ⊆ V'₁ ∧ V₂ ⊆ V'₂ ∧
      V₁ ∩ V₂ ⊆ O := by
  have hdisj : Disjoint (K₁ \ O) (K₂ \ O) := by
    rw [Set.disjoint_left]
    exact fun x hx₁ hx₂ => hx₁.2 (hKO ⟨hx₁.1, hx₂.1⟩)
  obtain ⟨W₁, W₂, hW₁, hW₂, hsub₁, hsub₂, hW⟩ := SeparatedNhds.of_isCompact_isCompact
    (hK₁.diff hO) (hK₂.diff hO) hdisj
  refine ⟨V'₁ ∩ (W₁ ∪ O), V'₂ ∩ (W₂ ∪ O), hV'₁.inter (hW₁.union hO),
    hV'₂.inter (hW₂.union hO), fun x hx => ⟨h₁ hx, ?_⟩, fun x hx => ⟨h₂ hx, ?_⟩,
    inter_subset_left, inter_subset_left, ?_⟩
  · by_cases hxO : x ∈ O
    · exact Or.inr hxO
    · exact Or.inl (hsub₁ ⟨hx, hxO⟩)
  · by_cases hxO : x ∈ O
    · exact Or.inr hxO
    · exact Or.inl (hsub₂ ⟨hx, hxO⟩)
  · rintro x ⟨⟨-, hx₁ | hx₁⟩, -, hx₂ | hx₂⟩
    · exact absurd hx₂ (Set.disjoint_left.1 hW hx₁)
    all_goals assumption

end Shrink

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

def extChartHomeo (I : ModelWithCorners ℝ E H) (x : M) {T : Set E}
    (hT : T ⊆ (extChartAt I x).target) :
    ↥((extChartAt I x).source ∩ extChartAt I x ⁻¹' T) ≃ₜ T where
  toFun y := ⟨extChartAt I x y, y.2.2⟩
  invFun b := ⟨(extChartAt I x).symm b, (extChartAt I x).map_target (hT b.2), by
    rw [mem_preimage, (extChartAt I x).right_inv (hT b.2)]
    exact b.2⟩
  left_inv y := Subtype.ext ((extChartAt I x).left_inv y.2.1)
  right_inv b := Subtype.ext ((extChartAt I x).right_inv (hT b.2))
  continuous_toFun := ((continuousOn_extChartAt x).comp_continuous continuous_subtype_val
    fun y => y.2.1).subtype_mk _
  continuous_invFun := ((continuousOn_extChartAt_symm x).comp_continuous continuous_subtype_val
    fun b => hT b.2).subtype_mk _

theorem chartStep (I : ModelWithCorners ℝ E H) (x : M) {K : Set M} (hK : IsCompact K)
    (hKx : K ⊆ (chartAt H x).source) :
    ImageFinite K := by
  refine imageFinite_of_forall_hasFiniteHomology fun U hU hKU => ?_
  set e := extChartAt I x with he
  have hsrc : e.source = (chartAt H x).source := extChartAt_source I x
  set G : Set E := I.symm ⁻¹' ((chartAt H x).target ∩ (chartAt H x).symm ⁻¹' U) with hG
  have hGo : IsOpen G :=
    ((chartAt H x).isOpen_inter_preimage_symm hU).preimage I.continuous_symm
  have hGt : ∀ p ∈ G, p ∈ range I → p ∈ e.target ∧ e.symm p ∈ U := fun p hp hpI => by
    refine ⟨?_, ?_⟩
    · rw [he, extChartAt_target]
      exact ⟨hp.1, hpI⟩
    · rw [he, extChartAt_coe_symm]
      exact hp.2
  have hKG : e '' K ⊆ G := by
    rintro _ ⟨y, hy, rfl⟩
    have hys : y ∈ (chartAt H x).source := hKx hy
    refine ⟨?_, ?_⟩
    · rw [he, extChartAt_coe, Function.comp_apply, I.left_inv]
      exact (chartAt H x).map_source hys
    · rw [he, extChartAt_coe, Function.comp_apply, I.left_inv, mem_preimage,
        (chartAt H x).left_inv hys]
      exact hKU hy
  have hL : IsCompact (e '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt x).mono (hsrc ▸ hKx))
  choose! r hr0 hrG using fun p (hp : p ∈ G) => Metric.isOpen_iff.1 hGo p hp
  obtain ⟨t, ht, hcover⟩ := hL.elim_nhds_subcover (fun p => Metric.ball p (r p))
    fun p hp => Metric.ball_mem_nhds p (hr0 p (hKG hp))
  set B : Set E := ⋃ i ∈ t, Metric.ball i (r i) ∩ range I with hB
  have hBG : ∀ p ∈ B, p ∈ G ∧ p ∈ range I := fun p hp => by
    obtain ⟨i, hi, hpi, hpI⟩ := mem_iUnion₂.1 hp
    exact ⟨hrG i (hKG (ht i hi)) hpi, hpI⟩
  have hBt : B ⊆ e.target := fun p hp => (hGt p (hBG p hp).1 (hBG p hp).2).1
  refine ⟨e.source ∩ e ⁻¹' B, ?_, ?_, ?_, t.card,
    (hasFiniteHomology_biUnion_ball_inter_range I t id r).of_homeomorph
      (extChartHomeo I x hBt).symm⟩
  · have hpre : e.source ∩ e ⁻¹' B = e.source ∩ e ⁻¹' (⋃ i ∈ t, Metric.ball i (r i)) := by
      ext y
      refine ⟨fun ⟨hy, hyB⟩ => ⟨hy, ?_⟩, fun ⟨hy, hyB⟩ => ⟨hy, ?_⟩⟩
      · obtain ⟨i, hi, hpi, -⟩ := mem_iUnion₂.1 hyB
        exact mem_iUnion₂.2 ⟨i, hi, hpi⟩
      · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hyB
        exact mem_iUnion₂.2 ⟨i, hi, hpi, extChartAt_target_subset_range x (e.map_source hy)⟩
    rw [hpre]
    exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  · intro y hy
    have hys : y ∈ e.source := hsrc ▸ hKx hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hcover (mem_image_of_mem e hy))
    exact ⟨hys, mem_iUnion₂.2 ⟨i, hi, hyi, extChartAt_target_subset_range x (e.map_source hys)⟩⟩
  · rintro y ⟨hys, hyB⟩
    have h := (hGt _ (hBG _ hyB).1 (hBG _ hyB).2).2
    rwa [e.left_inv hys] at h

end Chart

section Tests

theorem imageFinite_closedBall (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    ImageFinite (Metric.closedBall c ρ) :=
  chartStep (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) c
    (isCompact_closedBall c ρ) fun y _ => by
      rw [chartAt_self_eq]
      exact mem_univ y

theorem imageFinite_unitInterval_real : ImageFinite unitInterval :=
  chartStep (modelWithCornersSelf ℝ ℝ) (0 : ℝ) isCompact_Icc fun y _ => by
    rw [chartAt_self_eq]
    exact mem_univ y

theorem imageFinite_univ_unitInterval : ImageFinite (univ : Set unitInterval) :=
  imageFinite_univ_of_hasFiniteHomology hasFiniteHomology_unitInterval

theorem exists_hasFiniteHomology_unitInterval : ∃ n, HasFiniteHomology unitInterval n :=
  hasFiniteHomology_of_imageFinite_univ imageFinite_univ_unitInterval

end Tests

end EulerCharModels
