import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CircleDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.DiscPinch
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# Removing circles that bound discs from a crossing

Let `S` and `T` cross in `O` in circles, let spheres in the open part `O₁` bound balls there, and
let discs retreat from `O₁` into `T`, which has no compact simply connected component there. Then
an isotopy supported in `O₁` moves `T` so that no circle left in common bounds a singular disc in
the part of `S` in `O₁`. An innermost such circle bounds discs in both sets, whose sphere bounds a
ball; the ball cannot hold the strip of `T` beyond the circle, so it fills the pinch of the two
discs, and pushing across it removes the circle.

## Main results

* `Canon.Crossing.exists_push_circles`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N]

omit [T2Space N] in
/-- A component, in a set into which discs retreat, that lies in an embedded ball is simply
connected. -/
theorem Chartwise.DiscsRetreat.isSimplyConnected_component {O A : Set N}
    (hA : HasPlaneCharts A) (hr : Chartwise.DiscsRetreat O A) {x : N} (hx : x ∈ A)
    {f : closedBall (0 : E3) 1 → N} (hf : IsEmbedding f) (hfO : range f ⊆ O)
    (hsub : connectedComponentIn A x ⊆ range f) :
    IsSimplyConnected (connectedComponentIn A x) := by
  set K := connectedComponentIn A x
  have := hA.locallyPathConnectedSpace
  have hK : IsPathConnected K := by
    have h : IsPathConnected (Subtype.val '' pathComponent (⟨x, hx⟩ : A)) :=
      isPathConnected_pathComponent.image continuous_subtype_val
    rwa [pathComponent_eq_connectedComponent, ← connectedComponentIn_eq_image hx] at h
  have : PathConnectedSpace K := isPathConnected_iff_pathConnectedSpace.1 hK
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨inferInstance, fun a p => homotopic_refl_of_nullhomotopic_circleCurve ?_⟩
  set γ : C(Circle, K) := p.circleCurve
  let j : C(closedBall (0 : E3) 1, O) :=
    ⟨fun q => ⟨f q, hfO ⟨q, rfl⟩⟩, hf.continuous.subtype_mk _⟩
  let e := hf.toHomeomorph
  let γB : C(Circle, closedBall (0 : E3) 1) :=
    ⟨fun z => e.symm ⟨γ z, hsub (γ z).2⟩, e.symm.continuous.comp
      ((continuous_subtype_val.comp γ.continuous).subtype_mk _)⟩
  have : ContractibleSpace (closedBall (0 : E3) 1) :=
    (convex_closedBall (0 : E3) 1).contractibleSpace ⟨0, by simp⟩
  refine (hr.component ⟨x, rfl⟩).nullhomotopic γ (j.comp γB) (fun z => ?_)
    (((id_nullhomotopic (closedBall (0 : E3) 1)).comp_left γB).comp_right j)
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨γ z, hsub (γ z).2⟩)).symm

variable [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

namespace Crossing

variable {S T O O₁ : Set N}

/-- A clean disc and a disc in the second set with the same rim are moved apart by pushing across
a ball in the open part. -/
theorem exists_push_pair (o : ManifoldOrientation (𝓡 3) N) (hO : IsOpen O) (hO₁ : IsOpen O₁)
    (h₁O : O₁ ⊆ O) (hb : Chartwise.SpheresBoundBalls O₁) (hS : HasPlaneCharts (S ∩ O : Set N))
    (hT : HasPlaneCharts (T ∩ O₁ : Set N)) (hTc : closure T ∩ O₁ ⊆ T)
    (hr : Chartwise.DiscsRetreat O₁ (T ∩ O₁))
    (hns : ∀ x ∈ T ∩ O₁, IsCompact (connectedComponentIn (T ∩ O₁) x) →
      ¬ IsSimplyConnected (connectedComponentIn (T ∩ O₁) x))
    {C : Crossing S T O} (P : C.DiscPair)
    (h₁ : ∀ v ∈ closedBall (0 : ℂ) 1, (P.fst.disc v : N) ∈ O₁ ∧ (P.snd.disc v : N) ∈ O₁) :
    ∃ (K W : Set N) (ψ : N ≃ₜ N), IsCompact K ∧ K ⊆ O₁ ∧ IsIsotopicToIdRel Kᶜ ψ ∧ IsClosed W ∧
      range (fun u => (P.fst.rim u : N)) ⊆ W ∧ S ∩ ψ '' T ∩ O = (S ∩ T ∩ O) \ W ∧
      ∃ C' : Crossing S (ψ '' T) O, C'.IsShrunk C := by
  classical
  have hX : HasSpaceChartsOn O := fun x _ => ⟨chartAt E3 x, mem_chart_source E3 x⟩
  obtain ⟨δ, hδ, -, hi, hm, ho⟩ := P.exists_bicollar hX hO₁ h₁
  -- the sphere bounds a ball
  let e : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → N := fun q => P.bicollar (q.1, δ * q.2)
  have he : IsOpenEmbedding e := by
    let s : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → TwoSphere × ℝ := fun q => (q.1, δ * q.2)
    have hs : IsOpenEmbedding s := IsOpenEmbedding.id.prodMap
      ((Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp
        (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal)
    have hsm : ∀ q, s q ∈ (univ : Set TwoSphere) ×ˢ Ioo (-δ) δ := fun q =>
      ⟨mem_univ _, by
        show δ * (q.2 : ℝ) ∈ Ioo (-δ) δ
        constructor <;> nlinarith [q.2.2.1, q.2.2.2]⟩
    refine .of_continuous_injective_isOpenMap (P.continuous_bicollar.comp hs.continuous)
      (fun q q' h => hs.injective (hi (hsm q) (hsm q') h)) fun V hV => ?_
    rw [show e '' V = P.bicollar '' (s '' V) from (image_image _ _ _).symm]
    refine isOpen_image_of_spaceCharts
      (fun q _ => hasSpaceChartsOn_prod_real hasPlaneCharts_sphere q (mem_univ q)) hX
      (hs.isOpenMap _ hV) P.continuous_bicollar.continuousOn
      (hi.mono (by rintro _ ⟨q, -, rfl⟩; exact hsm q)) ?_
    rintro _ ⟨q, -, rfl⟩
    exact h₁O (hm (hsm q))
  have heO : range e ⊆ O₁ := range_subset_iff.2 fun q => hm ⟨mem_univ _, by
    show δ * (q.2 : ℝ) ∈ Ioo (-δ) δ
    constructor <;> nlinarith [q.2.2.1, q.2.2.2]⟩
  obtain ⟨f, hf, hfO₁, hfS⟩ := hb.exists_ball_of_bicollar o he heO
  have hfS' : f '' {p | ‖(p : E3)‖ = 1} = range fun x => P.bicollar (x, 0) :=
    hfS.trans (congrArg range (funext fun u => by simp [e]))
  have hmid : ∀ v ∈ closedBall (0 : ℂ) 1,
      (P.fst.disc v : N) ∈ range f ∧ (P.snd.disc v : N) ∈ range f := fun v hv => by
    have h := hfS'.superset
    rw [P.range_bicollar_zero] at h
    exact ⟨image_subset_range _ _ (h (.inl ⟨v, hv, rfl⟩)),
      image_subset_range _ _ (h (.inr ⟨v, hv, rfl⟩))⟩
  have hFc : IsClosed (range f) := by
    have : CompactSpace (closedBall (0 : E3) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact (isCompact_range hf.continuous).isClosed
  rcases P.exists_filling_or_strip hS hf (hfO₁.trans h₁O) hfS' with
    ⟨Q, h, hQ, hW⟩ | ⟨η, hη, hstrip⟩
  · obtain ⟨K, ψ, hK, hKO, hψ, hmeet, hC'⟩ := hQ.exists_push hS hO hX hO₁ (hW ▸ hfO₁)
    refine ⟨K, range f, ψ, hK, fun x hx => (hKO hx).1, hψ, hFc, ?_, hW ▸ hmeet, hC'⟩
    rintro _ ⟨u, rfl⟩
    have h1 : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
    have hu : circleDir (u : ℂ) = u := by simpa using circleDir_mul one_pos u
    show (P.fst.rim u : N) ∈ range f
    rw [← hu, ← P.fst.mem_rim_of_norm_eq_one h1]
    exact (hmid _ (mem_closedBall_zero_iff.2 h1.le)).1
  -- the component of the second set would be a compact simply connected one in the ball
  exfalso
  set Y : Set N := T ∩ O₁
  set ι : Y → (T ∩ O : Set N) := inclusion (inter_subset_inter_right T h₁O)
  have hι : IsOpenEmbedding ι := by
    refine IsOpenEmbedding.inclusion _ ?_
    convert hO₁.preimage (continuous_subtype_val (p := (· ∈ T ∩ O))) using 1
    ext y
    exact ⟨fun hy => hy.2, fun hy => ⟨y.2.1, hy⟩⟩
  have h1m : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  let y₀ : Y := ⟨P.snd.disc 1, (P.snd.disc 1).2.1, (h₁ 1 h1m).2⟩
  let A : Set Y := Subtype.val ⁻¹' range f
  have hA : IsClopen A := by
    refine ⟨hFc.preimage continuous_subtype_val, isOpen_iff_forall_mem_open.2 fun y hy => ?_⟩
    by_cases hy1 : (y : N) ∈ f '' {p | ‖(p : E3)‖ = 1}
    swap
    · exact ⟨Subtype.val ⁻¹' (range f \ f '' {p | ‖(p : E3)‖ = 1}), fun z hz => hz.1,
        (isOpen_range_sdiff_of_ball hf).preimage continuous_subtype_val, hy, hy1⟩
    obtain ⟨v, hv, hvy⟩ : ∃ v ∈ closedBall (0 : ℂ) 1, P.snd.disc v = ι y := by
      rw [hfS', P.range_bicollar_zero] at hy1
      rcases hy1 with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
      · simp only at e
        have h1 : ‖v‖ = 1 := (mem_closedBall_zero_iff.1 hv).eq_or_lt.resolve_right fun hlt =>
          P.disc_notMem v (mem_ball_zero_iff.2 hlt) (e ▸ y.2.1)
        exact ⟨v, hv, Subtype.ext ((P.disc_eq_of_norm_eq_one h1).symm.trans e)⟩
      · exact ⟨v, hv, Subtype.ext e⟩
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
    · -- inside the disc of the second set
      have hmem : ∀ w ∈ closedBall (0 : ℂ) 1, (P.snd.disc w : N) ∈ Y := fun w hw =>
        ⟨(P.snd.disc w).2.1, (h₁ w hw).2⟩
      let d : ℂ → Y := fun w =>
        if hw : w ∈ closedBall (0 : ℂ) 1 then ⟨_, hmem w hw⟩ else y₀
      have hdeq : ∀ w ∈ closedBall (0 : ℂ) 1, (d w : N) = P.snd.disc w := fun w hw =>
        congrArg Subtype.val (dif_pos hw)
      have hd : IsDiscMap d := ⟨IsInducing.subtypeVal.continuousOn_iff.2
          ((continuous_subtype_val.comp_continuousOn P.snd.isDiscMap.continuousOn).congr hdeq),
        fun a ha b hb e => P.snd.isDiscMap.injOn ha hb (Subtype.ext (by
          rw [← hdeq a ha, ← hdeq b hb, e]))⟩
      refine ⟨d '' ball 0 1, ?_, hd.isOpen_image_ball hT, v, mem_ball_zero_iff.2 hlt,
        Subtype.ext ((hdeq v hv).trans (congrArg Subtype.val hvy))⟩
      rintro _ ⟨w, hw, rfl⟩
      show (d w : N) ∈ range f
      rw [hdeq w (ball_subset_closedBall hw)]
      exact (hmid w (ball_subset_closedBall hw)).2
    · -- at the rim, in the strip
      set V := C.swap.crossLeft ''
        (range P.snd.rim ×ˢ {a : Ioo (-1 : ℝ) 1 | |(a : ℝ)| < η})
      have hrimo : IsOpen (range P.snd.rim) := by
        have e : range P.snd.rim =
            (fun q : (T ∩ S ∩ O : Set N) => (⟨q, q.2.1.symm, q.2.2⟩ : (S ∩ T ∩ O : Set N))) ⁻¹'
              range P.fst.rim := by
          ext q
          exact ⟨fun ⟨u, hu⟩ => ⟨u, Subtype.ext (by rw [← hu]; exact (P.rim_eq u).symm)⟩,
            fun ⟨u, hu⟩ => ⟨u, Subtype.ext ((P.rim_eq u).trans (congrArg Subtype.val hu :))⟩⟩
        rw [e]
        exact (C.isClopen_range_circle hS P.fst.continuous_rim
          P.fst.injective_rim).isOpen.preimage (continuous_subtype_val.subtype_mk _)
      refine ⟨ι ⁻¹' V, ?_, (C.swap.isOpenEmbedding_crossLeft.isOpenMap _
        (hrimo.prod (isOpen_lt (by fun_prop) continuous_const))).preimage hι.continuous,
        (P.snd.rim (circleDir v), ⟨0, by simp⟩), ⟨mem_range_self _, by simpa using hη⟩, ?_⟩
      · rintro z ⟨⟨q, a⟩, ⟨⟨u, rfl⟩, ha⟩, e⟩
        show (z : N) ∈ range f
        rw [show (z : N) = C.crossRight (P.fst.rim u, a) from
          (congrArg Subtype.val e).symm.trans (P.crossRight_rim u a).symm]
        exact hstrip u a ha
      · rw [← hvy, P.snd.disc_eq ⟨by rw [heq]; norm_num, heq.le⟩, heq, sub_self, halfClamp_zero]
  have hsub : connectedComponentIn Y y₀ ⊆ range f := by
    rw [connectedComponentIn_eq_image y₀.2]
    rintro _ ⟨z, hz, rfl⟩
    exact hA.connectedComponent_subset (show y₀ ∈ A from (hmid 1 h1m).2) hz
  have hK : IsClosed (connectedComponentIn Y y₀) := closure_subset_iff_isClosed.1 <|
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn y₀.2)) fun z hz =>
        have hz₁ : z ∈ O₁ := hfO₁ (closure_minimal hsub hFc hz)
        ⟨hTc ⟨closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_left) hz, hz₁⟩,
          hz₁⟩
  have hcpt : IsCompact (connectedComponentIn Y y₀) := by
    have : CompactSpace (closedBall (0 : E3) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact (isCompact_range hf.continuous).of_isClosed_subset hK hsub
  exact hns y₀ y₀.2 hcpt (hr.isSimplyConnected_component hT y₀.2 hf hfO₁ hsub)

/-- Circles of the common part that bound singular discs in the first set inside an open part in
which spheres bound balls are removed by an isotopy supported there, when discs retreat from it
into the second set and this has no compact simply connected component in it. -/
theorem exists_push_circles (o : ManifoldOrientation (𝓡 3) N) (C : Crossing S T O) (hO : IsOpen O)
    (hO₁ : IsOpen O₁) (h₁O : O₁ ⊆ O) (hb : Chartwise.SpheresBoundBalls O₁)
    (hS : HasPlaneCharts (S ∩ O : Set N)) (hT : HasPlaneCharts (T ∩ O₁ : Set N))
    (hTc : closure T ∩ O₁ ⊆ T)
    (hcirc : ∀ p ∈ S ∩ T ∩ O,
      ∃ γ : C(Circle, N), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ T ∩ O)
    (hr : Chartwise.DiscsRetreat O₁ (T ∩ O₁))
    (hns : ∀ x ∈ T ∩ O₁, IsCompact (connectedComponentIn (T ∩ O₁) x) →
      ¬ IsSimplyConnected (connectedComponentIn (T ∩ O₁) x)) :
    ∃ (K : Set N) (ψ : N ≃ₜ N), IsCompact K ∧ K ⊆ O₁ ∧ IsIsotopicToIdRel Kᶜ ψ ∧
      (∃ C₁ : Crossing S (ψ '' T) O, C₁.IsShrunk C) ∧
      (∀ p ∈ S ∩ ψ '' T ∩ O,
        ∃ γ : C(Circle, N), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ ψ '' T ∩ O) ∧
      ¬ ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) (S ∩ O₁) ∧
        InjOn F (sphere 0 1) ∧ F '' sphere 0 1 ⊆ ψ '' T := by
  classical
  induction hn : (circlesIn (S ∩ T ∩ O)).ncard using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hbad : ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
        MapsTo F (closedBall 0 1) (S ∩ O₁) ∧ InjOn F (sphere 0 1) ∧ F '' sphere 0 1 ⊆ T
    swap
    · refine ⟨∅, Homeomorph.refl N, isCompact_empty, empty_subset _, isIsotopicToIdRel_refl _, ?_⟩
      rw [show ⇑(Homeomorph.refl N) '' T = T from image_id T]
      exact ⟨⟨C, C.isShrunk_refl⟩, hcirc, hbad⟩
    obtain ⟨F, hF, hFm, hFi, hFT⟩ := hbad
    have h1m : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have hcov : ∀ p ∈ S ∩ T ∩ O, ∃ c ∈ circlesIn (S ∩ T ∩ O), p ∈ c := fun p hp =>
      let ⟨γ, hγ, hpγ, hγM⟩ := hcirc p hp
      ⟨_, ⟨γ, hγ, rfl, hγM⟩, hpγ⟩
    -- an embedded disc
    set Z : Set N := S ∩ O₁
    have hιS : IsOpenEmbedding (inclusion (inter_subset_inter_right S h₁O) : Z → _) := by
      refine IsOpenEmbedding.inclusion _ ?_
      convert hO₁.preimage (continuous_subtype_val (p := (· ∈ S ∩ O))) using 1
      ext y
      exact ⟨fun hy => hy.2, fun hy => ⟨y.2.1, hy⟩⟩
    have hZ : HasPlaneCharts Z := fun z => by
      obtain ⟨c, hc⟩ := hS (inclusion (inter_subset_inter_right S h₁O) z)
      have : Nonempty Z := ⟨z⟩
      exact ⟨hιS.toOpenPartialHomeomorph.trans c, by simpa using hc⟩
    let F' : ℂ → Z := fun z =>
      if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨F z, hFm hz⟩ else ⟨F 1, hFm h1m⟩
    have hF' : ∀ z ∈ closedBall (0 : ℂ) 1, (F' z : N) = F z := fun z hz =>
      congrArg Subtype.val (dif_pos hz)
    obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hZ
      (IsInducing.subtypeVal.continuousOn_iff.2 (hF.congr hF')) fun a ha b hb e => hFi ha hb (by
        rw [← hF' a (sphere_subset_closedBall ha), ← hF' b (sphere_subset_closedBall hb), e])
    let g : ℂ → (S ∩ O : Set N) := fun z => inclusion (inter_subset_inter_right S h₁O) (G z)
    have hg : IsDiscMap g := ⟨hιS.continuous.comp_continuousOn hG.continuousOn,
      hιS.injective.comp_injOn hG.injOn⟩
    have hgT : ∀ z ∈ sphere (0 : ℂ) 1, (g z : N) ∈ T := fun z hz => by
      obtain ⟨w, hw, e⟩ := hGs.subset ⟨z, hz, rfl⟩
      show ((G z : Z) : N) ∈ T
      rw [← e, hF' w (sphere_subset_closedBall hw)]
      exact hFT ⟨w, hw, rfl⟩
    obtain ⟨g', hg', hgg, hg'T, hclean⟩ := C.exists_disc_notMem hS hcov hg hgT
    have hg'O : ∀ z ∈ closedBall (0 : ℂ) 1, (g' z : N) ∈ O₁ := fun z hz => by
      obtain ⟨w, -, e⟩ := hgg ⟨z, hz, rfl⟩
      exact congrArg Subtype.val e ▸ (G w).2.2
    -- a disc in the second set
    obtain ⟨f', hf', hf'm, hf'e⟩ := hr (fun z => (g' z : N))
      (continuous_subtype_val.comp_continuousOn hg'.continuousOn) hg'O
      fun z hz => ⟨hg'T z hz, hg'O z (sphere_subset_closedBall hz)⟩
    let Φ : ℂ → (T ∩ O₁ : Set N) := fun z =>
      if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨f' z, hf'm hz⟩ else ⟨f' 1, hf'm h1m⟩
    have hΦ : ∀ z ∈ closedBall (0 : ℂ) 1, (Φ z : N) = f' z := fun z hz =>
      congrArg Subtype.val (dif_pos hz)
    have hΦs : ∀ z ∈ sphere (0 : ℂ) 1, (Φ z : N) = g' z := fun z hz =>
      (hΦ z (sphere_subset_closedBall hz)).trans (hf'e hz)
    obtain ⟨d, hd, hds⟩ := exists_isDiscMap_of_injOn_sphere hT
      (IsInducing.subtypeVal.continuousOn_iff.2 (hf'.congr hΦ)) fun a ha b hb e =>
        hg'.injOn (sphere_subset_closedBall ha) (sphere_subset_closedBall hb)
          (Subtype.ext (by rw [← hΦs a ha, ← hΦs b hb, e]))
    set ιT : (T ∩ O₁ : Set N) → (T ∩ O : Set N) := inclusion (inter_subset_inter_right T h₁O)
    have hιT : IsOpenEmbedding ιT := by
      refine IsOpenEmbedding.inclusion _ ?_
      convert hO₁.preimage (continuous_subtype_val (p := (· ∈ T ∩ O))) using 1
      ext y
      exact ⟨fun hy => hy.2, fun hy => ⟨y.2.1, hy⟩⟩
    obtain ⟨C₀, hback, P, hP, hP'⟩ := C.exists_discPair hS hg' hg'T hclean hT hιT hd (by
      rw [← image_image (fun y => (ιT y : N)) d, hds, image_image]
      exact image_congr fun z hz => hΦs z hz)
    obtain ⟨K, W, ψ, hK, hKO, hψ, hW, hrimW, hmeet, C', hC'⟩ :=
      exists_push_pair o hO hO₁ h₁O hb hS hT hTc hr hns P fun v hv => by
        obtain ⟨w, hw, e⟩ := hP.subset ⟨v, hv, rfl⟩
        obtain ⟨w', -, e'⟩ := hP'.subset ⟨v, hv, rfl⟩
        exact ⟨e ▸ hg'O w hw, e' ▸ (d w').2.2⟩
    obtain ⟨C₁, hC₁⟩ := hback C' hC'
    -- the circles that are left
    have hsubM : S ∩ ψ '' T ∩ O ⊆ S ∩ T ∩ O := hmeet.subset.trans sdiff_subset
    have hcirc' : ∀ p ∈ S ∩ ψ '' T ∩ O,
        ∃ γ : C(Circle, N), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ ψ '' T ∩ O := fun p hp => by
      obtain ⟨γ, hγ, hpγ, hγM⟩ := hcirc p (hsubM hp)
      refine ⟨γ, hγ, hpγ, fun x hx => by_contra fun hx' => ?_⟩
      have hxW : x ∈ W := by_contra fun h => hx' (hmeet.superset ⟨hγM hx, h⟩)
      obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1
        (isPreconnected_of_mem_circlesIn ⟨γ, hγ, rfl, hγM⟩) _ _ C'.isCompact_inter.isClosed hW
        (fun y hy => or_iff_not_imp_right.2 fun h => hmeet.superset ⟨hγM hy, h⟩)
        ⟨p, hpγ, hp⟩ ⟨x, hx, hxW⟩
      exact (hmeet.subset hz1).2 hz2
    have hlt : (circlesIn (S ∩ ψ '' T ∩ O)).ncard < n := by
      rw [← hn]
      refine ncard_lt_ncard ⟨fun c ⟨γ, h1, h2, h3⟩ => ⟨γ, h1, h2, h3.trans hsubM⟩, fun h => ?_⟩
        (C.finite_circlesIn hS hcov)
      have hmem : range (fun u => (P.fst.rim u : N)) ∈ circlesIn (S ∩ T ∩ O) :=
        ⟨⟨_, continuous_subtype_val.comp P.fst.continuous_rim⟩,
          fun u v e => P.fst.injective_rim (Subtype.ext e), rfl,
          range_subset_iff.2 fun u => (P.fst.rim u).2⟩
      obtain ⟨-, -, -, hsub⟩ := h hmem
      exact (hmeet.subset (hsub (mem_range_self (1 : Circle)))).2 (hrimW (mem_range_self 1))
    -- the hypotheses for the moved set
    have hfix : ∀ x ∉ K, ψ x = x := fun x hx => by
      obtain ⟨H, -, -, h1, hA⟩ := hψ
      exact congrArg Prod.snd ((h1 x).symm.trans (hA 1 x hx))
    have hmem₁ : ∀ x, ψ x ∈ O₁ ↔ x ∈ O₁ := fun x => by
      by_cases hx : x ∈ K
      · refine iff_of_true (hKO (by_contra fun h => h ?_)) (hKO hx)
        exact (ψ.injective (hfix _ h)).symm ▸ hx
      · rw [hfix x hx]
    have himg : ψ '' T ∩ O₁ = ψ '' (T ∩ O₁) := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, ⟨hx, (hmem₁ x).1 hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx₁⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (hmem₁ x).2 hx₁⟩
    have hT' : HasPlaneCharts (ψ '' T ∩ O₁ : Set N) := fun y => by
      let Ψ : (T ∩ O₁ : Set N) ≃ₜ (ψ '' T ∩ O₁ : Set N) :=
        (ψ.image (T ∩ O₁)).trans (Homeomorph.setCongr himg.symm)
      obtain ⟨c, hc⟩ := hT (Ψ.symm y)
      exact ⟨Ψ.symm.toOpenPartialHomeomorph.trans c, by simpa using hc⟩
    have hTc' : closure (ψ '' T) ∩ O₁ ⊆ ψ '' T := by
      rw [← ψ.image_closure]
      rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, hTc ⟨hx, (hmem₁ x).1 hy⟩, rfl⟩
    have hr' : Chartwise.DiscsRetreat O₁ (ψ '' T ∩ O₁) := fun f hfc hfO hfT => by
      rw [himg] at hfT
      obtain ⟨f₀, h1, h2, h3⟩ := hr (ψ.symm ∘ f) (ψ.symm.continuous.comp_continuousOn hfc)
        (fun z hz => (hmem₁ _).1 (by rw [comp_apply, ψ.apply_symm_apply]; exact hfO hz))
        fun z hz => by
          obtain ⟨x, hx, e⟩ := hfT hz
          rw [comp_apply, ← e, ψ.symm_apply_apply]
          exact hx
      refine ⟨ψ ∘ f₀, ψ.continuous.comp_continuousOn h1, fun z hz => ?_, fun z hz => ?_⟩
      · rw [himg]
        exact mem_image_of_mem ψ (h2 hz)
      · rw [comp_apply, h3 hz, comp_apply, ψ.apply_symm_apply]
    have hns' : ∀ x ∈ ψ '' T ∩ O₁, IsCompact (connectedComponentIn (ψ '' T ∩ O₁) x) →
        ¬ IsSimplyConnected (connectedComponentIn (ψ '' T ∩ O₁) x) := by
      rw [himg]
      rintro _ ⟨x, hx, rfl⟩ hc hsc
      rw [← ψ.image_connectedComponentIn hx] at hc hsc
      exact hns x hx (ψ.isCompact_image.1 hc) ((ψ.isSimplyConnected_image.1 hsc))
    obtain ⟨K', ψ', hK', hK'O, hψ', ⟨C₂, hC₂⟩, hcirc₂, hgood⟩ :=
      ih _ hlt C₁ hT' hTc' hcirc' hr' hns' rfl
    have himage : ψ' '' (ψ '' T) = (ψ.trans ψ') '' T := by
      rw [← image_comp]
      rfl
    refine ⟨K ∪ K', ψ.trans ψ', hK.union hK', union_subset hKO hK'O,
      (hψ.mono (compl_subset_compl.2 subset_union_left)).trans
        (hψ'.mono (compl_subset_compl.2 subset_union_right)), ?_⟩
    rw [← himage]
    exact ⟨⟨C₂, hC₂.trans hC₁⟩, hcirc₂, hgood⟩

end Crossing

end Canon

end
