import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.CollarBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Segment

/-!
# Smoothing strips in the boundary of a 3-manifold

Finitely many disjoint open strips in the boundary of a compact smooth 3-manifold are made smooth
near given compact parts by a homeomorphism of the manifold, and their coordinates then extend
smoothly to open sets of the manifold along a collar.

## Main results

* `Manifold3.exists_isotopy_smooth_strips`
* `Manifold3.exists_homeomorph_smooth_strips`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold3

variable {ι : Type} [Finite ι]

/-- A continuous injective map of an open set of the plane into a space with plane charts, read
backwards as a chart. -/
private theorem exists_chart_of_injOn {T : Type} [TopologicalSpace T] (hT : Canon.HasPlaneCharts T)
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → T} (hf : ContinuousOn f D) (hfi : InjOn f D) :
    ∃ c : OpenPartialHomeomorph T ℂ, c.source = f '' D ∧ c.target = D ∧ ∀ z, c.symm z = f z :=
  have hC : Canon.HasPlaneCharts ℂ := fun x => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ x⟩
  ⟨(OpenPartialHomeomorph.ofContinuousOpenRestrict hfi.toPartialEquiv hf (fun U hU => by
      have h := Canon.isOpen_image_of_planeCharts hC hT (hD.isOpenMap_subtype_val U hU)
        (hf.mono (Subtype.coe_image_subset D U)) (hfi.mono (Subtype.coe_image_subset D U))
      exact (image_comp f Subtype.val U).symm ▸ h) hD).symm, rfl, rfl, fun _ => rfl⟩

/-- Disjoint strips in a closed surface are smoothed near compact parts by an isotopy. -/
theorem exists_isotopy_smooth_strips {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T] [IsManifold (𝓡 2) ∞ T] {D K : Set ℂ}
    (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D) (e : ι → ℂ → T)
    (hc : ∀ i, ContinuousOn (e i) D) (hi : ∀ i, InjOn (e i) D)
    (hd : ∀ i j, i ≠ j → Disjoint (e i '' D) (e j '' D)) :
    ∃ H : unitInterval → T → T, Continuous (fun p : unitInterval × T => H p.1 p.2) ∧ (∀ s, Bijective (H s)) ∧
      (∀ y, H 0 y = y) ∧
      ∀ i, ∃ O ⊆ D, IsOpen O ∧ K ⊆ O ∧
        ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (H 1 ∘ e i) z := by
  let u : ULift.{0} T ≃ₜ T := Homeomorph.ulift
  have hplane : Canon.HasPlaneCharts (ULift.{0} T) := fun x => by
    obtain ⟨c, hcx⟩ := Canon.hasPlaneCharts_of_chartedSpace_euclidean (M := T) (u x)
    exact ⟨u.toOpenPartialHomeomorph.trans c, by simp [hcx]⟩
  have hcu : ∀ i, ContinuousOn (u.symm ∘ e i) D := fun i => u.symm.continuous.comp_continuousOn (hc i)
  choose C hCs hCt hCe using fun i =>
    exists_chart_of_injOn hplane hD (hcu i) (u.symm.injective.comp_injOn (hi i))
  have hfam : Canon.IsSmoothFamily (range C) := by
    rintro _ ⟨i, rfl⟩ x hx _ ⟨j, rfl⟩ hx'
    obtain rfl : i = j := by
      by_contra hne
      rw [hCs] at hx hx'
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, e'⟩ := hx'
      exact Set.disjoint_left.1 (hd i j hne) ⟨a, ha, rfl⟩ ⟨b, hb, u.symm.injective e'⟩
    have hn : (C i).target ∈ 𝓝 (C i x) :=
      (C i).open_target.mem_nhds ((C i).map_source hx)
    exact Canon.IsRegularAt.id.congr_of_eventuallyEq
      (eventually_of_mem hn fun z hz => (C i).right_inv hz)
  have : LocallyCompactSpace (ULift.{0} T) := u.isClosedEmbedding.locallyCompactSpace
  have hK₀ : IsCompact (⋃ i, (u.symm ∘ e i) '' K) :=
    isCompact_iUnion fun i => hK.image_of_continuousOn ((hcu i).mono hKD)
  obtain ⟨𝒜, h𝒜, hcov, hkeep⟩ := Canon.exists_isSmoothFamily_extend hplane hfam hK₀ (by
    intro x hx
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact ⟨C i, mem_range_self i, by rw [hCs]; exact mem_image_of_mem _ (hKD hz)⟩)
    (K := univ) isCompact_univ
  obtain ⟨cs, hm, hsm⟩ := exists_chartedSpace_of_isSmoothFamily h𝒜 fun x => hcov x (.inr trivial)
  let := cs
  have := hm
  obtain ⟨Φ, F, hF, hF0, hF1⟩ := Canon.exists_diffeomorph_areIsotopic u
  refine ⟨fun s y => (F (s, u.symm y)).2, continuous_snd.comp
    (F.continuous.comp (continuous_fst.prodMk (u.symm.continuous.comp continuous_snd))),
    fun s => ⟨fun y y' h => ?_, fun z => ?_⟩, fun y => by simp [hF0], fun i => ?_⟩
  · have : F (s, u.symm y) = F (s, u.symm y') :=
      Prod.ext ((hF (s, u.symm y)).trans (hF (s, u.symm y')).symm) h
    exact u.symm.injective (congrArg Prod.snd (F.injective this))
  · refine ⟨u (F.symm (s, z)).2, ?_⟩
    have h1 : (F.symm (s, z)).1 = s := by
      have := hF (F.symm (s, z))
      rw [F.apply_symm_apply] at this
      exact this.symm
    show (F (s, u.symm (u (F.symm (s, z)).2))).2 = z
    rw [u.symm_apply_apply]
    nth_rw 1 [← h1]
    rw [Prod.mk.eta, F.apply_symm_apply]
  have key : ∀ z ∈ K, ∃ O ⊆ D, IsOpen O ∧ z ∈ O ∧ ∀ w ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞
      ((fun y => (F (1, u.symm y)).2) ∘ e i) w := by
    intro z hz
    have hzs : (u.symm ∘ e i) z ∈ (C i).source := by
      rw [hCs]; exact mem_image_of_mem _ (hKD hz)
    obtain ⟨χ, hχ, hzχ, hsub, heq⟩ :=
      hkeep _ (mem_iUnion.2 ⟨i, z, hz, rfl⟩) (C i) (mem_range_self i) hzs
    obtain ⟨hs1, hs2⟩ := hsm χ hχ
    let Q : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ (ULift.{0} T) ∞ :=
      { toPartialEquiv := χ.symm.toPartialEquiv
        open_source := χ.open_target
        open_target := χ.open_source
        contMDiffOn_toFun := hs2
        contMDiffOn_invFun := hs1 }
    refine ⟨D ∩ (u.symm ∘ e i) ⁻¹' χ.source, inter_subset_left,
      (hcu i).isOpen_inter_preimage hD χ.open_source, ⟨hKD hz, hzχ⟩, fun w hw => ?_⟩
    have hinv : ∀ v ∈ D ∩ (u.symm ∘ e i) ⁻¹' χ.source, (u.symm ∘ e i) v = Q v := by
      intro v hv
      have : χ ((u.symm ∘ e i) v) = v := by
        rw [heq hv.2, ← hCe, (C i).right_inv (by rw [hCt]; exact hv.1)]
      exact (χ.left_inv hv.2).symm.trans (congrArg χ.symm this)
    have hwQ : w ∈ Q.source := by
      show w ∈ χ.target
      convert χ.map_source hw.2 using 1
      rw [heq hw.2, ← hCe, (C i).right_inv (by rw [hCt]; exact hw.1)]
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (u.symm ∘ e i) w :=
      IsLocalDiffeomorphAt.congr_of_eventuallyEq
        (show IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ Q w from ⟨Q, hwQ, fun _ _ => rfl⟩) (eventually_of_mem (((hcu i).isOpen_inter_preimage hD χ.open_source).mem_nhds hw) hinv)
    rw [show (fun y => (F (1, u.symm y)).2) ∘ e i = Φ ∘ (u.symm ∘ e i) from funext fun v => by
      simp only [comp_apply, hF1]; rfl]
    exact h1.comp (K := 𝓡 2) (P := T) (Φ.isLocalDiffeomorph _)
  choose! O hOD hOo hzO hO using key
  exact ⟨⋃ z ∈ K, O z, iUnion₂_subset hOD, isOpen_biUnion hOo,
    fun z hz => mem_biUnion hz (hzO z hz), fun w hw => by
      obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hw
      exact hO z hz w hwz⟩

/-- Disjoint strips in the boundary of a compact 3-manifold are smoothed near compact parts by a
homeomorphism of the manifold; their coordinates extend smoothly over disjoint open sets. -/
theorem exists_homeomorph_smooth_strips {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] {D K : Set ℂ}
    (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D) (e : ι → ℂ → X)
    (hc : ∀ i, ContinuousOn (e i) D) (hi : ∀ i, InjOn (e i) D)
    (hb : ∀ i, MapsTo (e i) D ((𝓡∂ 3).boundary X))
    (hd : ∀ i j, i ≠ j → Disjoint (e i '' D) (e j '' D)) :
    ∃ (G : X ≃ₜ X) (O : ι → Set ℂ) (W : ι → Set X) (q : ι → X → ℂ),
      (∀ x, G x ∈ (𝓡∂ 3).boundary X ↔ x ∈ (𝓡∂ 3).boundary X) ∧
      ∀ i, O i ⊆ D ∧ IsOpen (O i) ∧ K ⊆ O i ∧ IsOpen (W i) ∧ (∀ j, j ≠ i → Disjoint (W j) (W i)) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (G ∘ e i) (O i) ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (q i) (W i) ∧
        MapsTo (q i) (W i) (O i) ∧ (∀ z ∈ O i, G (e i z) ∈ W i ∧ q i (G (e i z)) = z) ∧
        (∀ x ∈ W i, x ∈ (𝓡∂ 3).boundary X → G (e i (q i x)) = x) ∧
        ∃ P : C(W i × unitInterval, X), (∀ x, P (x, 0) = G (e i (q i x))) ∧ (∀ x, P (x, 1) = x) ∧
          ∀ (x : W i) t, (x : X) ∈ (𝓡∂ 3).boundary X → P (x, t) = x := by
  let B := (𝓡∂ 3).boundary X
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) B :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 X
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 X
  have : IsManifold (𝓡 2) ∞ B := Manifold.BoundaryChart.isManifold_boundary 3 X
  have : CompactSpace B := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := X) (n := ∞) (by simp)).isCompact
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · rcases eq_empty_or_nonempty D with rfl | ⟨z, hz⟩
    · exact ⟨Homeomorph.refl X, fun _ => ∅, fun _ => ∅, fun _ _ => 0, fun _ => Iff.rfl, fun i =>
        ⟨subset_rfl, isOpen_empty, hKD, isOpen_empty, fun j _ => disjoint_empty _,
          fun z hz => hz.elim, fun z hz => hz.elim, fun z hz => hz.elim, fun z hz => hz.elim,
          fun z hz => hz.elim, ⟨fun p => p.1.1, by fun_prop⟩, fun x => x.2.elim, fun _ => rfl,
          fun _ _ _ => rfl⟩⟩
    · have : IsEmpty ι := ⟨fun i => hB.false ⟨_, hb i hz⟩⟩
      exact ⟨Homeomorph.refl X, fun _ => ∅, fun _ => ∅, fun _ _ => 0, fun _ => Iff.rfl,
        fun i => isEmptyElim i⟩
  classical
  let e' : ι → ℂ → B := fun i z => if h : e i z ∈ B then ⟨e i z, h⟩ else b₀
  have he' : ∀ i, ∀ z ∈ D, (e' i z : X) = e i z := fun i z hz => by
    simp [e', show e i z ∈ B from hb i hz]
  have hc' : ∀ i, ContinuousOn (e' i) D := fun i =>
    IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 ((hc i).congr (he' i))
  have hi' : ∀ i, InjOn (e' i) D := fun i a ha b hb' h =>
    hi i ha hb' (by rw [← he' i a ha, ← he' i b hb', h])
  have hd' : ∀ i j, i ≠ j → Disjoint (e' i '' D) (e' j '' D) := fun i j hne => by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb', h⟩
    exact Set.disjoint_left.1 (hd i j hne) ⟨a, ha, rfl⟩
      ⟨b, hb', by rw [← he' i a ha, ← he' j b hb', h]⟩
  obtain ⟨H, hH, hHb, hH0, hHs⟩ := exists_isotopy_smooth_strips hD hK hKD e' hc' hi' hd'
  choose O hOD hOo hKO hO using hHs
  obtain ⟨c, hcd, hce, hc0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := X)
  obtain ⟨G, -, hGc⟩ := exists_isotopicToId_collarShift hce hH hHb hH0
  have hr0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) ≤ 1 := by simp
  have hGB : ∀ b : B, G b = H 1 b := fun b => by
    rw [← hc0 b, hGc _ _ hr0, hc0]
  have hGe : ∀ i, ∀ z ∈ D, G (e i z) = H 1 (e' i z) := fun i z hz => by
    rw [← he' i z hz, hGB]
  have hinj : ∀ i, InjOn (H 1 ∘ e' i) (O i) := fun i =>
    (hHb 1).1.comp_injOn ((hi' i).mono (hOD i))
  have : Nonempty (EuclideanHalfSpace 1 × B) := ⟨(Manifold.halfLineMk 0, b₀)⟩
  let cinv : X → EuclideanHalfSpace 1 × B := invFun c
  have hcinv : ContMDiffOn (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ cinv (range c) :=
    Canon.contMDiffOn_invFun_of_isLocalDiffeomorph hcd hce.injective
  let W : ι → Set X := fun i => c '' (univ ×ˢ ((H 1 ∘ e' i) '' O i))
  let q : ι → X → ℂ := fun i x => invFunOn (H 1 ∘ e' i) (O i) (cinv x).2
  have hVo : ∀ i, IsOpen ((H 1 ∘ e' i) '' O i) := fun i => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨Ψ, hzΨ, hΨ⟩ := hO i z hz
    have ho : IsOpen (Ψ.toOpenPartialHomeomorph '' (Ψ.source ∩ O i)) :=
      Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (Ψ.open_source.inter (hOo i)) inter_subset_left
    refine mem_of_superset (ho.mem_nhds ⟨z, ⟨hzΨ, hz⟩, (hΨ hzΨ).symm⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw.2, hΨ hw.1⟩
  have hqi : ∀ i, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (invFunOn (H 1 ∘ e' i) (O i))
      ((H 1 ∘ e' i) '' O i) := fun i => by
    rintro _ ⟨z, hz, rfl⟩
    refine ((hO i z hz).localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have hl := (hO i z hz).localInverse_contMDiffAt.continuousAt
    have hz' : (hO i z hz).localInverse (H 1 (e' i z)) = z :=
      (hO i z hz).localInverse_left_inv ((hO i z hz).localInverse_mem_target)
    filter_upwards [(hO i z hz).localInverse_eventuallyEq_right,
      hl.eventually_mem ((hz' ▸ (hOo i).mem_nhds hz :) : O i ∈ 𝓝 _)] with y hy hyO
    have h2 := invFunOn_apply_mem (f := H 1 ∘ e' i) hyO
    have h3 : (H 1 ∘ e' i) (invFunOn (H 1 ∘ e' i) (O i) y) = y :=
      invFunOn_eq ⟨_, hyO, hy⟩
    exact hinj i (invFunOn_mem ⟨_, hyO, hy⟩) hyO (h3.trans hy.symm)
  have hmemc : ∀ b : B, (b : X) = c (Manifold.halfLineMk 0, b) := fun b => (hc0 b).symm
  refine ⟨G, O, W, q, fun x => ?_, fun i => ⟨hOD i, hOo i, hKO i, hce.isOpenMap _
    (isOpen_univ.prod (hVo i)), fun j hj => ?_, ?_, ?_, ?_, fun z hz => ?_, fun x hx hxB => ?_, ?_⟩⟩
  · refine ⟨fun hx => ?_, fun hx => hGB ⟨x, hx⟩ ▸ (H 1 ⟨x, hx⟩).2⟩
    obtain ⟨b, hb'⟩ := (hHb 1).2 ⟨G x, hx⟩
    have : G x = G b := by rw [hGB, hb']
    exact G.injective this ▸ b.2
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨r, b⟩, ⟨-, a, ha, rfl⟩, rfl⟩ ⟨⟨r', b'⟩, ⟨-, a', ha', rfl⟩, h⟩
    exact Set.disjoint_left.1 (hd' j i hj) ⟨a, hOD j ha, rfl⟩
      ⟨a', hOD i ha', (hHb 1).1 (congrArg Prod.snd (hce.injective h))⟩
  · have hval : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : B → X) :=
      Manifold.BoundaryChart.contMDiff_subtypeVal (n := 3) cs hcs
    exact fun z hz => ((hval.contMDiffAt.comp z (hO i z hz).contMDiffAt).congr_of_eventuallyEq
      (eventually_of_mem ((hOo i).mem_nhds hz) fun w hw => hGe i w (hOD i hw))).contMDiffWithinAt
  · exact (hqi i).comp (contMDiff_snd.comp_contMDiffOn (hcinv.mono (image_subset_range _ _)))
      (by rintro _ ⟨p, hp, rfl⟩; simpa [cinv, leftInverse_invFun hce.injective p] using hp.2)
  · rintro _ ⟨⟨r, _⟩, ⟨-, a, ha, rfl⟩, rfl⟩
    exact invFunOn_mem (f := H 1 ∘ e' i) ⟨a, ha, by simp [cinv, leftInverse_invFun hce.injective _]⟩
  · rw [hGe i z (hOD i hz), hmemc]
    refine ⟨⟨_, ⟨trivial, z, hz, rfl⟩, rfl⟩, ?_⟩
    simp only [q, cinv, leftInverse_invFun hce.injective _]
    exact hinj i (invFunOn_mem ⟨z, hz, rfl⟩) hz (invFunOn_eq (f := H 1 ∘ e' i) ⟨z, hz, rfl⟩)
  · obtain ⟨⟨r, b⟩, ⟨-, a, ha, rfl⟩, rfl⟩ := hx
    obtain rfl : Manifold.halfLineMk 0 = r := congrArg Prod.fst (hce.injective (hc0 ⟨_, hxB⟩))
    simp only [q, cinv, leftInverse_invFun hce.injective _]
    have hm := invFunOn_mem (f := H 1 ∘ e' i) (s := O i) ⟨a, ha, rfl⟩
    rw [hGe i _ (hOD i hm), hmemc]
    exact congrArg (fun b => c (_, b)) (invFunOn_eq (f := H 1 ∘ e' i) ⟨a, ha, rfl⟩)

  · let P : W i × unitInterval → X := fun p =>
      c (Manifold.halfLineMk (p.2 * Manifold.halfLineCoord (cinv p.1).1), (cinv p.1).2)
    have hcv : Continuous fun x : W i => cinv x :=
      (hcinv.continuousOn.mono (image_subset_range _ _)).comp_continuous continuous_subtype_val
        fun x => x.2
    refine ⟨⟨P, hce.continuous.comp ((Manifold.continuous_halfLineMk.comp
      ((continuous_subtype_val.comp continuous_snd).mul
        (Manifold.continuous_halfLineCoord.comp
          (continuous_fst.comp (hcv.comp continuous_fst))))).prodMk
      (continuous_snd.comp (hcv.comp continuous_fst)))⟩, fun x => ?_, fun x => ?_,
      fun x t hx => ?_⟩
    · obtain ⟨⟨r, _⟩, ⟨-, a, ha, rfl⟩, hx⟩ := x.2
      have hm := invFunOn_mem (f := H 1 ∘ e' i) (s := O i) ⟨a, ha, rfl⟩
      have hq : q i (x : X) = invFunOn (H 1 ∘ e' i) (O i) ((H 1 ∘ e' i) a) := by
        simp only [q, cinv, ← hx, leftInverse_invFun hce.injective _]
      show c (Manifold.halfLineMk ((0 : unitInterval) * _), (cinv x).2) = _
      rw [hq, hGe i _ (hOD i hm), hmemc, Icc.coe_zero, zero_mul]
      simp only [cinv, ← hx, leftInverse_invFun hce.injective _]
      exact congrArg (fun b => c (_, b)) (invFunOn_eq (f := H 1 ∘ e' i) ⟨a, ha, rfl⟩).symm
    · obtain ⟨p, -, hp⟩ := x.2
      simp only [ContinuousMap.coe_mk, P, Icc.coe_one, one_mul, Manifold.halfLineMk_coord, cinv,
        ← hp, leftInverse_invFun hce.injective p]
    · have h0 : cinv x = (Manifold.halfLineMk 0, ⟨x, hx⟩) :=
        hce.injective ((invFun_eq (f := c) ⟨_, hc0 ⟨x, hx⟩⟩).trans (hc0 ⟨x, hx⟩).symm)
      simp only [ContinuousMap.coe_mk, P, h0, Manifold.halfLineCoord_mk_of_nonneg le_rfl, mul_zero,
        hc0]

end Manifold3

end
