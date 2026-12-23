/-
The transfer for a finite group acting on an orbifold.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Chart
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Transfer.Chart
import Mathlib.GroupTheory.CosetCover

/-!
# The transfer for a finite group acting on an orbifold

Let a finite group act on a Hausdorff space `X` with quotient `q : X → Y`, and let `X` and `Y` be
orbifolds such that suitable charts of `X` followed by `q` are charts of `Y`.  Then the rational
homology of every open subset of `Y` is the invariant part of that of its preimage: cycles lift up
to multiples, and sums of translates detect boundaries.

## Main results

* `StableMappingClass.Moduli.isTransferable_of_charts`: the transfer for open subsets of `Y`.
-/

open AlgebraicTopology Set Topology

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {S : Type*} [Group S] [Fintype S] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction S X] [ContinuousConstSMul S X] {q : C(X, Y)}

/-- The sums of translates detect boundaries on the image of a contractible open set if every
translate of the set is equal to it or disjoint from it. -/
theorem detectsBoundaries_image (hq : ∀ a b, q a = q b ↔ ∃ s : S, s • a = b) {A : Set X}
    (hA : IsOpen A) [ContractibleSpace A]
    (h : ∀ s : S, ∀ x ∈ A, s • x ∈ A → ∀ x' ∈ A, s • x' ∈ A) (k : ℕ) :
    DetectsBoundaries S q (q '' A) k := by
  classical
  intro z' hz' hdz' c hc hdc
  have hB : IsPiece S (fun _ : X => (0 : ℝ)) A :=
    ⟨hA, ((subsingleton_singleton (a := 0)).anti (image_subset_iff.2 fun _ _ => rfl)).convex, h⟩
  have hq' : ∀ (s : S) x, q (s • x) = q x := fun s x => ((hq x _).2 ⟨s, rfl⟩).symm
  have hshift : ∀ (s : S) (z : singularChain X k),
      transferSum S k (singularChainPush k (translateMap S s) z) = transferSum S k z := by
    intro s z
    simp only [transferSum_apply, ← singularChainPush_comp]
    refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun j => ?_
    congr 2
    ext a
    exact (mul_smul j s a).symm
  obtain ⟨z₀, hz₀, hS⟩ := hB.exists_transferSum_eq hq hz'
  set z₁ := ∑ s ∈ preservers S A, singularChainPush k (translateMap S s) z₀ with hz₁def
  have hz₁ : z₁ ∈ singularChainsIn X A k := Submodule.sum_mem _ fun s hs =>
    singularChainPush_mem_singularChainsIn k _ (fun a ha => mem_preservers.1 hs a ha) hz₀
  have hm : ((preservers S A).card : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.2 (Finset.card_ne_zero_of_mem (one_mem_preservers A))
  have hS₁ : transferSum S k z₁ = ((preservers S A).card : ℤ) • transferSum S k z' := by
    rw [hz₁def, map_sum, Finset.sum_congr rfl fun s _ => hshift s z₀, Finset.sum_const, hS,
      natCast_zsmul]
  have hd₁ : singularChainBoundary X k z₁ = 0 := by
    rw [hz₁def]
    simp only [map_sum, singularChainBoundary_singularChainPush]
    refine hB.sum_preservers_push_eq_zero (singularChainBoundary_mem_singularChainsIn hz₀) ?_
    rw [← singularChainBoundary_transferSum, hS, singularChainBoundary_transferSum, hdz', map_zero]
  obtain ⟨p, hp, hdp⟩ : ∃ p ∈ singularChainsIn X A (k + 1), succBoundary X k p = z₁ := by
    cases k with
    | succ j => exact exists_succBoundary_eq_of_contractibleSpace hz₁ hd₁
    | zero =>
      refine exists_succBoundary_eq_of_isPathConnected
        (isPathConnected_iff_pathConnectedSpace.2 inferInstance) hz₁ ?_
      have h0 : coefficientSum X 0 z' = 0 := by
        rw [← coefficientSum_singularChainPush q, ← hdc, coefficientSum_succBoundary]
      have h1 := congrArg (coefficientSum X 0) hS₁
      simp only [transferSum_apply, map_sum, map_zsmul, coefficientSum_singularChainPush,
        Finset.sum_const, Finset.card_univ, h0, smul_zero] at h1
      rwa [smul_eq_zero_iff_right Fintype.card_ne_zero] at h1
  refine ⟨_, hm, transferSum S (k + 1) p, transferSum_mem_singularChainsIn S hq'
    (singularChainsIn_mono (subset_preimage_image q A) _ hp), ?_⟩
  rw [succBoundary_transferSum, hdp, hS₁]

/-- The transfer holds on the image of a contractible open set if its image is contractible and
every translate of the set is equal to it or disjoint from it. -/
theorem isTransferable_image (hq : ∀ a b, q a = q b ↔ ∃ s : S, s • a = b) {A : Set X}
    (hA : IsOpen A) [ContractibleSpace A] [ContractibleSpace (q '' A)]
    (h : ∀ s : S, ∀ x ∈ A, s • x ∈ A → ∀ x' ∈ A, s • x' ∈ A) :
    IsTransferable S q (q '' A) := fun k => by
  refine ⟨?_, detectsBoundaries_image hq hA h k⟩
  cases k with
  | zero => exact liftsCycles_zero q (image_subset_range _ _)
  | succ j =>
    intro z hz hdz
    obtain ⟨w, hw, hdw⟩ := exists_succBoundary_eq_of_contractibleSpace hz hdz
    exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, map_zero _, w, hw, by simp [hdw]⟩

/-- The transfer holds on the unions of sets of a family of open sets that is stable under
intersections, if it holds for the family. -/
theorem isTransferable_sUnion (hq : ∀ (s : S) x, q (s • x) = q x) (hq' : Function.Surjective q)
    {𝒰 𝒯 : Set (Set Y)} (hopen : ∀ U ∈ 𝒰, IsOpen U) (hinter : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∩ V ∈ 𝒰)
    (h : ∀ U ∈ 𝒰, IsTransferable S q U) (h𝒯 : 𝒯 ⊆ 𝒰) : IsTransferable S q (⋃₀ 𝒯) := by
  have hr : ∀ W : Set Y, W ⊆ range q := fun W y _ => hq' y
  exact Set.induction_sUnion_of_inter_mem (P := IsTransferable S q) hopen hinter
    (isTransferable_empty q) h (fun U V hU hV hPU hPV hPI =>
      isTransferable_union hq hU hV (hr U) (hr V) hPU hPV hPI)
    (fun T hne hdir hTo hPT k => ⟨LiftsCycles.sUnion hne hdir hTo fun W hW => (hPT W hW k).1,
      DetectsBoundaries.sUnion hne hdir hTo fun W hW => (hPT W hW k).2⟩) h𝒯

namespace OrbifoldChart

variable {d : ℕ} {c : OrbifoldChart d X} {c' : OrbifoldChart d Y}

/-- If a chart followed by `q` is a chart of the quotient, then every element of its group acts like
one of the group of the chart of the quotient. -/
theorem exists_act_eq (hs : c'.source = c.source)
    (h : ∀ v ∈ c.source, c'.toFun v = q (c.toFun v)) (γ : c.G) : ∃ γ', c'.act γ' = c.act γ := by
  let E (γ' : c'.G) : Submodule ℂ (Fin d → ℂ) :=
    LinearMap.eqLocus (c'.act γ').toLinearMap (c.act γ).toLinearMap
  have hcov : ⋃ γ', (E γ' : Set (Fin d → ℂ)) = univ := by
    refine eq_univ_of_forall fun v => mem_iUnion.2 ?_
    have h0 : Continuous fun t : ℂ => t • v := by fun_prop
    have h1 : ∀ᶠ t : ℂ in 𝓝[≠] 0, t • v ∈ c.source := (h0.tendsto 0).mono_left nhdsWithin_le_nhds
      |>.eventually (c.isOpen_source.mem_nhds (by simpa using c.zero_mem))
    obtain ⟨t, htv, ht⟩ := (h1.and self_mem_nhdsWithin).exists
    have hγ := c.act_mem γ _ htv
    obtain ⟨γ', hγ'⟩ := (c'.eq_iff _ (hs ▸ htv) _ (hs ▸ hγ)).1 (by
      rw [h _ htv, h _ hγ, (c.eq_iff _ htv _ hγ).2 ⟨γ, rfl⟩])
    refine ⟨γ', smul_right_injective _ ht ?_⟩
    simpa using hγ'
  obtain ⟨γ', hγ'⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  exact ⟨γ', ContinuousLinearEquiv.ext (funext fun v => hγ'.ge (Submodule.mem_top (x := v)))⟩

/-- The images of the pieces of the domain of a chart are contractible. -/
theorem contractibleSpace_image (c : OrbifoldChart d X) {B : Set c.source}
    (hB : IsPiece c.G (Subtype.val : c.source → Fin d → ℂ) B) (hne : B.Nonempty) :
    ContractibleSpace (c.map '' B) := by
  have := Fintype.ofFinite c.G
  let e : ULift.{u} c.source ≃ₜ c.source := Homeomorph.ulift
  let p : C(ULift.{u} c.source, X) := c.map.comp e
  have he : e '' (e ⁻¹' B) = B := image_preimage_eq _ e.surjective
  have h : IsPiece c.G (Subtype.val ∘ e) (e ⁻¹' B) :=
    ⟨hB.isOpen.preimage e.continuous, by simpa only [image_comp, he] using hB.convex,
      fun γ v hv hγ w hw => hB.smul_mem γ (e v) hv hγ (e w) hw⟩
  have := h.contractibleSpace_image (q := p)
    (L := fun γ => ContinuousLinearMap.restrictScalars ℝ (c.act γ).toContinuousLinearMap)
    (c.isOpen_source.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding) (fun _ _ => rfl)
    (c.isOpenMap_map.comp e.isOpenMap) (fun v w => (c.map_eq_iff _ _).trans
      (exists_congr fun γ => e.injective.eq_iff (a := γ • v) (b := w)))
    (hne.preimage e.surjective)
  rwa [show p '' (e ⁻¹' B) = c.map '' B by rw [← he, image_image, he]; rfl] at this

variable [T2Space X]

/-- If a chart followed by `q` is a chart of the quotient, then the transfer holds on the images of
the pieces of its domain. -/
theorem isTransferable_image (hq : ∀ a b, q a = q b ↔ ∃ s : S, s • a = b)
    (hs : c'.source = c.source) (h : ∀ v ∈ c.source, c'.toFun v = q (c.toFun v)) {B : Set c'.source}
    (hB : IsPiece c'.G (Subtype.val : c'.source → Fin d → ℂ) B) :
    IsTransferable S q (c'.map '' B) := by
  obtain rfl | hne := B.eq_empty_or_nonempty
  · rw [image_empty]
    exact isTransferable_empty q
  let c₁ : OrbifoldChart d X :=
    { c with
      source := c'.source
      isOpen_source := c'.isOpen_source
      convex_source := c'.convex_source
      zero_mem := c'.zero_mem
      act_mem := by simpa only [hs] using c.act_mem
      continuousOn := by simpa only [hs] using c.continuousOn
      isOpen_image := by simpa only [hs] using c.isOpen_image
      eq_iff := by simpa only [hs] using c.eq_iff }
  have hp (v) : c'.map v = q (c₁.map v) := h v (hs ▸ v.2)
  have hB₁ : IsPiece c₁.G (Subtype.val : c'.source → Fin d → ℂ) B := by
    refine ⟨hB.isOpen, hB.convex, fun γ => ?_⟩
    obtain ⟨γ', hγ'⟩ := exists_act_eq hs h γ
    have e (v : c'.source) : (γ : c₁.G) • v = γ' • v := Subtype.ext congr($hγ'.symm v)
    simpa only [e] using hB.smul_mem γ'
  have := c₁.contractibleSpace_image hB₁ hne
  have := c'.contractibleSpace_image hB hne
  have himg : c'.map '' B = q '' (c₁.map '' B) := by
    rw [image_image]
    exact image_congr fun v _ => hp v
  rw [himg] at this ⊢
  refine Moduli.isTransferable_image hq (c₁.isOpenMap_map _ hB.isOpen) fun s => ?_
  rintro _ ⟨y, hy, rfl⟩ hsy _ ⟨y', hy', rfl⟩
  -- the points of the piece with translates in its image are an open and closed subset
  let U : Set B := {v | s • c₁.map v ∈ c₁.map '' B}
  have hUo : IsOpen U := (c₁.isOpenMap_map _ hB.isOpen).preimage
    ((continuous_const_smul s).comp (c₁.map.continuous.comp continuous_subtype_val))
  have hU : U = ⋃ γ : {γ : c'.G // ∀ v ∈ B, γ • v ∈ B},
      {v : B | c₁.map (γ.1 • v.1 : c'.source) = s • c₁.map v} := by
    ext v
    refine ⟨fun ⟨w, hw, hwv⟩ => ?_, fun hv => ?_⟩
    · obtain ⟨γ, rfl⟩ := (c'.map_eq_iff v w).1 (by rw [hp, hp, hwv, (hq _ _).2 ⟨s, rfl⟩])
      exact mem_iUnion.2 ⟨⟨γ, hB.smul_mem γ v v.2 hw⟩, hwv⟩
    · obtain ⟨γ, hγ⟩ := mem_iUnion.1 hv
      exact ⟨_, γ.2 v v.2, hγ⟩
  have hUc : IsClosed U := hU ▸ isClosed_iUnion_of_finite fun γ => isClosed_eq
    (c₁.map.continuous.comp ((continuous_const_smul γ.1).comp continuous_subtype_val))
    ((continuous_const_smul s).comp (c₁.map.continuous.comp continuous_subtype_val))
  have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.1
    (IsInducing.subtypeVal.isPreconnected_image.1 hB.convex.isPreconnected)
  exact (IsClopen.eq_univ ⟨hUc, hUo⟩ ⟨⟨y, hy⟩, hsy⟩).ge (mem_univ ⟨y', hy'⟩)

/-- If a chart followed by `q` is a chart of the quotient, then the transfer holds on the open
subsets of its image. -/
theorem isTransferable (hq : ∀ a b, q a = q b ↔ ∃ s : S, s • a = b) (hq' : Function.Surjective q)
    (hs : c'.source = c.source) (h : ∀ v ∈ c.source, c'.toFun v = q (c.toFun v)) {V : Set Y}
    (hV : IsOpen V) (hVc : V ⊆ c'.target) : IsTransferable S q V := by
  let ι : c'.source → Fin d → ℂ := Subtype.val
  let L (γ : c'.G) := ContinuousLinearMap.restrictScalars ℝ (c'.act γ).toContinuousLinearMap
  have hL (γ : c'.G) (v) : ι (γ • v) = L γ (ι v) := rfl
  have hι : IsOpenEmbedding ι := c'.isOpen_source.isOpenEmbedding_subtypeVal
  have hq₀ (s : S) (x) : q (s • x) = q x := ((hq x _).2 ⟨s, rfl⟩).symm
  have hVu : V = ⋃₀ {W | (∃ B, IsPiece c'.G ι B ∧ W = c'.map '' B) ∧ W ⊆ V} := by
    refine subset_antisymm (fun y hy => ?_) (sUnion_subset fun W hW => hW.2)
    obtain ⟨v, rfl⟩ := c'.range_map.ge (hVc hy)
    obtain ⟨B, hB, hvB, hBV⟩ := exists_isPiece_mem hι hL (hV.preimage c'.map.continuous) hy
    exact ⟨_, ⟨⟨B, hB, rfl⟩, image_subset_iff.2 hBV⟩, mem_image_of_mem _ hvB⟩
  have hFo {W} (hW : ∃ B, IsPiece c'.G ι B ∧ W = c'.map '' B) : IsOpen W := by
    obtain ⟨B, hB, rfl⟩ := hW
    exact c'.isOpenMap_map _ hB.isOpen
  rw [hVu]
  refine isTransferable_sUnion hq₀ hq' (𝒰 := {W | IsPieceUnion c'.G ι c'.map W}) ?_
    (fun W hW W' hW' => hW.inter hι.injective hL c'.map_eq_iff hW') ?_ ?_
  · rintro _ ⟨F, -, -, hF, rfl⟩
    exact isOpen_sUnion fun W hW => hFo (hF W hW)
  · rintro _ ⟨F, -, hd, hF, rfl⟩
    refine isTransferable_sUnion hq₀ hq' (𝒰 := insert ∅ F)
      (forall_mem_insert.2 ⟨isOpen_empty, fun W hW => hFo (hF W hW)⟩) ?_
      (forall_mem_insert.2 ⟨isTransferable_empty q, fun W hW => ?_⟩) (subset_insert ∅ F)
    · rintro U (rfl | hU) W (rfl | hW)
      iterate 3 simp
      obtain rfl | hUW := eq_or_ne U W
      · exact Or.inr (by rwa [inter_self])
      · exact Or.inl (hd hU hW hUW).inter_eq
    · obtain ⟨B, hB, rfl⟩ := hF W hW
      exact isTransferable_image hq hs h hB
  · rintro _ ⟨⟨B, hB, rfl⟩, -⟩
    exact ⟨{c'.map '' B}, finite_singleton _, pairwiseDisjoint_singleton _ _,
      fun W hW => ⟨B, hB, hW⟩, (sUnion_singleton _).symm⟩

end OrbifoldChart

/-- **The transfer for a finite group acting on an orbifold**: let `q : X → Y` be the quotient by a
finite group, such that every point of `X` is the centre of a chart that gives a chart of `Y` when
it is followed by `q`.  Then the rational homology of an open subset of `Y` is the invariant part of
that of its preimage. -/
theorem isTransferable_of_charts [T2Space X] (hq : ∀ a b, q a = q b ↔ ∃ s : S, s • a = b)
    (hq' : Function.Surjective q)
    (h : ∀ x, ∃ (d : ℕ) (c : OrbifoldChart d X) (c' : OrbifoldChart d Y), c.toFun 0 = x ∧
      c'.source = c.source ∧ ∀ v ∈ c.source, c'.toFun v = q (c.toFun v)) {V : Set Y}
    (hV : IsOpen V) : IsTransferable S q V := by
  let 𝒰 : Set (Set Y) := {W | IsOpen W ∧ ∃ (d : ℕ) (c : OrbifoldChart d X) (c' : OrbifoldChart d Y),
    c'.source = c.source ∧ (∀ v ∈ c.source, c'.toFun v = q (c.toFun v)) ∧ W ⊆ c'.target}
  have hVu : V = ⋃₀ {W | W ∈ 𝒰 ∧ W ⊆ V} := by
    refine subset_antisymm (fun y hy => ?_) (sUnion_subset fun W hW => hW.2)
    obtain ⟨x, rfl⟩ := hq' y
    obtain ⟨d, c, c', rfl, hs, hc⟩ := h x
    refine ⟨V ∩ c'.target, ⟨⟨hV.inter c'.isOpen_target, d, c, c', hs, hc, inter_subset_right⟩,
      inter_subset_left⟩, hy, ?_⟩
    rw [← hc _ c.zero_mem]
    exact c'.center_mem_target
  rw [hVu]
  refine isTransferable_sUnion (fun s x => ((hq x _).2 ⟨s, rfl⟩).symm) hq' (𝒰 := 𝒰)
    (fun W hW => hW.1) (fun W hW W' hW' => ?_) (fun W hW => ?_) fun W hW => hW.1
  · obtain ⟨hWo, d, c, c', hs, hc, hWc⟩ := hW
    exact ⟨hWo.inter hW'.1, d, c, c', hs, hc, inter_subset_left.trans hWc⟩
  · obtain ⟨hWo, d, c, c', hs, hc, hWc⟩ := hW
    exact OrbifoldChart.isTransferable hq hq' hs hc hWo hWc

end StableMappingClass.Moduli
