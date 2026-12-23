import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.BallUnion
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SidePi1
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.TubeCut

/-!
# Spheres below height one bound balls

Let every star of a thickened graph lie in a chart and every tube have tube discs. A level sphere
below height one is made vertical over one disc of each tube; an innermost circle cuts it into
two spheres with fewer circles, and the sphere bounds a ball when both do. A sphere without
circles lies in one star, as the discs separate the ends of the tubes, so in a chart, where it
bounds a ball by Alexander's theorem; the connected points of greater height are outside it.

The separation is kept through the cuts: a connected set through a cap is exchanged for one
through the rim of the cap, which lies on the sphere before the cut.

## Main results

* `Canon.GraphThickening.boundsSmoothBallIn_of_tubeCuts`
* `Canon.GraphThickening.boundsSmoothBallIn_of_tubeDiscs`
* `Canon.IsLevelProduct.isPreconnected_lt`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A connected set through a cap stays connected when the cap is replaced by its rim. -/
theorem isPreconnected_inter_union_rim {X : Type*} [TopologicalSpace X] {W P K R : Set X}
    (hP : IsClosed P) (hK : IsClosed K) (hW : IsPreconnected W) (hWs : W ⊆ P ∪ K)
    (hR : IsPreconnected R) (hPK : P ∩ K ⊆ R) (hne : (W ∩ K).Nonempty) :
    IsPreconnected (W ∩ P ∪ R) := by
  refine isPreconnected_closed_iff.2 fun A B hA hB hsub hsA hsB => ?_
  by_contra hcon
  have hd : ∀ y ∈ W ∩ P ∪ R, y ∈ A → y ∉ B := fun y hy h1 h2 => hcon ⟨y, hy, h1, h2⟩
  suffices key : ∀ A B : Set X, IsClosed A → IsClosed B → W ∩ P ∪ R ⊆ A ∪ B →
      (∀ y ∈ W ∩ P ∪ R, y ∈ A → y ∉ B) → ((W ∩ P ∪ R) ∩ B).Nonempty → R ⊆ A → False by
    have hRd : R ⊆ A ∨ R ⊆ B := by
      refine isPreconnected_iff_subset_of_disjoint_closed.1 hR A B hA hB
        (subset_union_right.trans hsub) (eq_empty_iff_forall_notMem.2 ?_)
      rintro y ⟨hy, h1, h2⟩
      exact hd y (Or.inr hy) h1 h2
    rcases hRd with h | h
    · exact key A B hA hB hsub hd hsB h
    · exact key B A hB hA (union_comm A B ▸ hsub) (fun y hy h1 h2 => hd y hy h2 h1) hsA h
  intro A B hA hB hsub hd hsB hRA
  obtain ⟨y, hy, hyB⟩ := hsB
  have hyW : y ∈ W ∩ P := hy.resolve_right fun h => hd y (Or.inr h) (hRA h) hyB
  obtain ⟨k, hkW, hkK⟩ := hne
  obtain ⟨z, hzW, hz1, hzB, hzP⟩ := isPreconnected_closed_iff.1 hW (A ∪ K) (B ∩ P)
    (hA.union hK) (hB.inter hP) (fun v hv => (hWs hv).elim (fun h => (hsub (Or.inl ⟨hv, h⟩)).elim
      (fun h' => Or.inl (Or.inl h')) fun h' => Or.inr ⟨h', h⟩) fun h => Or.inl (Or.inr h))
    ⟨k, hkW, Or.inr hkK⟩ ⟨y, hyW.1, hyB, hyW.2⟩
  exact hd z (Or.inl ⟨hzW, hzP⟩) (hz1.elim id fun h => hRA (hPK ⟨hzP, h⟩)) hzB

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

namespace GraphThickening

variable {T : GraphThickening N}

namespace TubeCut

variable {i : Fin T.edgeCount} {C : TubeCut T i} {Z S K R : Set N}

/-- Adding a set outside the tube keeps the separation. -/
theorem Separates.union_of_disjoint (hC : C.Separates Z) (hS : S ⊆ Z)
    (hK : Disjoint K (T.tube i).target) : C.Separates (S ∪ K) := fun W hW hWs hWD =>
  hC W hW (fun _ hy => ⟨hS ((hWs hy).1.resolve_right
    fun h => disjoint_left.1 hK h (hWs hy).2), (hWs hy).2⟩) hWD

/-- Adding a cap in the box whose rim is on the set keeps the separation. -/
theorem Separates.union_cap (hC : C.Separates Z) (hS : S ⊆ Z) (hSc : IsClosed S) (hKc : IsClosed K)
    (hKb : K ⊆ C.chart '' closedBall 0 1 ×ˢ Icc (-C.width) C.width)
    (hR : IsPreconnected R) (hRK : R ⊆ K) (hRS : R ⊆ S)
    (hRD : Disjoint R (C.chart '' closedBall 0 1 ×ˢ {0})) (hSK : S ∩ K ⊆ R) :
    C.Separates (S ∪ K) := by
  intro W hW hWs hWD x hx hxm y hy
  rcases (W ∩ K).eq_empty_or_nonempty with he | hne
  · exact hC W hW (fun z hz => ⟨hS ((hWs hz).1.resolve_right
      fun h => eq_empty_iff_forall_notMem.1 he z ⟨hz, h⟩), (hWs hz).2⟩) hWD x hx hxm y hy
  have hprog : ∀ z ∈ K, C.margin < T.progress i z ∧ T.progress i z < 1 - C.margin := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := hKb hz
    exact C.progress_mem p hp
  by_cases hyK : y ∈ K
  · exact (hprog y hyK).2
  have hxK : x ∉ K := fun h => not_lt.2 hxm (hprog x h).1
  refine hC (W ∩ S ∪ R)
    (isPreconnected_inter_union_rim hSc hKc hW (fun z hz => (hWs hz).1) hR hSK hne) ?_
    ((hWD.mono_left inter_subset_left).union_left hRD)
    x (Or.inl ⟨hx, (hWs hx).1.resolve_right hxK⟩) hxm
    y (Or.inl ⟨hy, (hWs hy).1.resolve_right hyK⟩)
  rintro z (hz | hz)
  · exact ⟨hS hz.2, (hWs hz.1).2⟩
  · obtain ⟨p, hp, rfl⟩ := hKb (hRK hz)
    exact ⟨hS (hRS hz), C.target_subset (C.chart.map_source (C.box_subset hp))⟩

end TubeCut

/-- A level sphere off the discs of separating cuts lies in the star of one node. -/
theorem exists_subset_star (C : ∀ i, TubeCut T i) {Z : Set N} (hZ : IsLevelSphere Z)
    (hZ1 : Z ⊆ T.height ⁻¹' Iio 1) (hsep : ∀ i, (C i).Separates Z)
    (hD : ∀ i, Disjoint Z ((C i).chart '' closedBall 0 1 ×ˢ {0})) : ∃ v, Z ⊆ T.star v := by
  classical
  have : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.1 hZ.isConnected.isPreconnected
  obtain ⟨eZ⟩ := hZ.nonempty_homeomorph
  have : LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    inferInstanceAs (LocallyConnectedSpace Sphere2)
  have : LocallyConnectedSpace Z := eZ.isOpenEmbedding.locallyConnectedSpace
  choose star hstar using fun x : Z => T.exists_mem_star (hZ1 x.2)
  let A : ∀ i, Set Z := fun i => Subtype.val ⁻¹' (T.tube i).target
  let low : Fin T.edgeCount → Z → Prop := fun i x =>
    ∃ y ∈ connectedComponentIn (A i) x, T.progress i y ≤ (C i).margin
  let label : Z → Fin T.nodeCount := fun x =>
    if h : ∃ i, (x : N) ∈ (T.tube i).target then
      if low h.choose x then T.src h.choose else T.tgt h.choose
    else star x
  have hlabel : ∀ (x : Z) (i), (x : N) ∈ (T.tube i).target →
      label x = if low i x then T.src i else T.tgt i := fun x i hi => by
    have h : ∃ i, (x : N) ∈ (T.tube i).target := ⟨i, hi⟩
    have e : h.choose = i := by
      by_contra hne
      exact (T.disjoint_tube hne).notMem_of_mem_left h.choose_spec hi
    simp only [label, dif_pos h, e]
  have hmem : ∀ x : Z, (x : N) ∈ T.star (label x) := fun x => by
    by_cases h : ∃ i, (x : N) ∈ (T.tube i).target
    · obtain ⟨i, hi⟩ := h
      rw [hlabel x i hi]
      split_ifs
      exacts [(T.target_subset_star i hi).1, (T.target_subset_star i hi).2]
    · simp only [label, dif_neg h]
      exact hstar x
  have hloc : IsLocallyConstant label := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    by_cases h : ∃ i, (x : N) ∈ (T.tube i).target
    · obtain ⟨i, hi⟩ := h
      have hAo : IsOpen (A i) := (T.tube i).open_target.preimage continuous_subtype_val
      filter_upwards [hAo.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn (show x ∈ A i from hi))] with y hy
      rw [hlabel x i hi, hlabel y i (connectedComponentIn_subset (A i) _ hy)]
      simp only [low, connectedComponentIn_eq hy]
    · set v := label x
      have hv : (x : N) ∈ T.star v := hmem x
      have hev : ∀ᶠ y : Z in 𝓝 x, ∀ i, (T.src i = v → T.progress i y < (C i).margin) ∧
          (T.tgt i = v → 1 - (C i).margin < T.progress i y) := by
        refine eventually_all.2 fun i => ?_
        have hc : v = T.src i ∨ v = T.tgt i → ContinuousAt (fun y : Z => T.progress i y) x := by
          intro hor
          refine ContinuousAt.comp (g := T.progress i) ((T.continuousOn_progress i).continuousAt
            (((T.isOpen_star _).union (T.isOpen_star _)).mem_nhds ?_)) continuousAt_subtype_val
          rcases hor with h' | h'
          exacts [Or.inl (h' ▸ hv), Or.inr (h' ▸ hv)]
        refine Eventually.and ?_ ?_
        · by_cases h' : T.src i = v
          · have h0 : T.progress i x = 0 :=
              T.progress_src i x ⟨h'.symm ▸ hv, fun hh => h ⟨i, hh⟩⟩
            filter_upwards [(hc (Or.inl h'.symm)).preimage_mem_nhds
              (Iio_mem_nhds (h0 ▸ (C i).margin_pos))] with y hy _ using hy
          · exact Eventually.of_forall fun y hy => absurd hy h'
        · by_cases h' : T.tgt i = v
          · have h0 : T.progress i x = 1 :=
              T.progress_tgt i x ⟨h'.symm ▸ hv, fun hh => h ⟨i, hh⟩⟩
            filter_upwards [(hc (Or.inr h'.symm)).preimage_mem_nhds
              (Ioi_mem_nhds (show 1 - (C i).margin < T.progress i x by
                rw [h0]; linarith [(C i).margin_pos]))] with y hy _ using hy
          · exact Eventually.of_forall fun y hy => absurd hy h'
      filter_upwards [hev, continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((T.isOpen_star v).mem_nhds hv)] with y hy hyv
      by_cases h' : ∃ i, (y : N) ∈ (T.tube i).target
      · obtain ⟨i, hi⟩ := h'
        have hyc : y ∈ connectedComponentIn (A i) y :=
          mem_connectedComponentIn (show y ∈ A i from hi)
        rw [hlabel y i hi]
        rcases T.mem_ends_of_mem_target hi hyv with hv' | hv'
        · rw [if_pos ⟨y, hyc, ((hy i).1 hv'.symm).le⟩, hv']
        · rw [if_neg ?_, hv']
          rintro ⟨z, hz, hzm⟩
          refine ((hy i).2 hv'.symm).not_gt (hsep i (Subtype.val '' connectedComponentIn (A i) y)
            (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn)
            (fun w ⟨w', hw', e⟩ => e ▸ ⟨w'.2, connectedComponentIn_subset (A i) _ hw'⟩)
            ((hD i).mono_left ?_) z (mem_image_of_mem _ hz) hzm y (mem_image_of_mem _ hyc))
          rintro _ ⟨w, -, rfl⟩
          exact w.2
      · simp only [label, dif_neg h']
        by_contra hne
        obtain ⟨i, -, hi⟩ := (T.star_inter _ _ hne y).1 ⟨hstar y, hyv⟩
        exact h' ⟨i, hi⟩
  obtain ⟨x₀, hx₀⟩ := hZ.isConnected.nonempty
  exact ⟨label ⟨x₀, hx₀⟩,
    fun x hx => hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₀, hx₀⟩ ▸ hmem ⟨x, hx⟩⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A sphere without circles bounds a ball below height one. -/
theorem boundsSmoothBallIn_of_noCircles (hT : T.IsSubordinate)
    (hout : ∀ c ∈ Ioo (0 : ℝ) 1, IsPreconnected {x | c < T.height x}) (C : ∀ i, TubeCut T i)
    {Z : Set N} (hZ : IsLevelSphere Z) (hZ1 : Z ⊆ T.height ⁻¹' Iio 1)
    (hsep : ∀ i, (C i).Separates Z)
    (hD : ∀ i, Disjoint Z ((C i).chart '' closedBall 0 1 ×ˢ {0})) :
    BoundsSmoothBallIn (T.height ⁻¹' Iio 1) Z := by
  obtain ⟨v, hv⟩ := exists_subset_star C hZ hZ1 hsep hD
  obtain ⟨φ, hφ, ht, hφv, x₁, hx₁, hx₁h⟩ := hT v
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := hZ.exists_chart (contMDiffOn_of_mem_maximalAtlas hφ)
    (contMDiffOn_symm_of_mem_maximalAtlas hφ) ht (hv.trans hφv)
  obtain ⟨x₀, hx₀, hmax⟩ :=
    hZ.isCompact.exists_isMaxOn hZ.isConnected.nonempty T.height.continuous.continuousOn
  have hx₀1 : T.height x₀ < 1 := hZ1 hx₀
  set c := max (T.height x₀) (1 / 2)
  have hc : c ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [le_max_right (T.height x₀) (1 / 2)], max_lt hx₀1 (by norm_num)⟩
  have hdisj : Disjoint (Φ.symm '' closedBall 0 1) {x | c < T.height x} :=
    disjoint_closedBall_of_notMem h3 (hout c hc) (h5 ▸ disjoint_left.2 fun y hy hy' =>
      (show c < T.height y from hy).not_ge ((hmax hy').trans (le_max_left _ _)))
      (show x₁ ∈ {x | c < T.height x} by change c < T.height x₁; rw [hx₁h]; exact hc.2)
      (h4.symm ▸ hx₁)
  exact ⟨Φ, h1, h2, h3, h5, fun y hy =>
    (not_lt.1 fun h => disjoint_left.1 hdisj hy h).trans_lt hc.2⟩

/-- A level sphere which is vertical over circles of separating cuts bounds a ball below height
one. -/
theorem boundsSmoothBallIn_of_tubeCuts (hT : T.IsSubordinate)
    (hout : ∀ c ∈ Ioo (0 : ℝ) 1, IsPreconnected {x | c < T.height x}) (C : ∀ i, TubeCut T i)
    {Z : Set N} (J : ∀ i, Finset (Fin (C i).numCircles)) (w : Fin T.edgeCount → ℝ)
    (hZ : IsLevelSphere Z) (hZ1 : Z ⊆ T.height ⁻¹' Iio 1)
    (hV : ∀ i, (C i).IsVertical Z (J i) (w i)) (hsep : ∀ i, (C i).Separates Z) :
    BoundsSmoothBallIn (T.height ⁻¹' Iio 1) Z := by
  classical
  induction hm : ∑ i, (J i).card using Nat.strong_induction_on generalizing Z J w with
  | _ m ih =>
  subst hm
  by_cases hJ : ∀ i, J i = ∅
  · refine boundsSmoothBallIn_of_noCircles hT hout C hZ hZ1 hsep fun i => disjoint_left.2 ?_
    rintro _ hy ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    obtain rfl : z = 0 := hz
    obtain ⟨h1, -, h2⟩ := hV i
    obtain ⟨k, hk, -⟩ := (h2 x hx 0 ⟨by linarith, h1.le⟩).1 hy
    simp [hJ i] at hk
  push Not at hJ
  obtain ⟨i, hi⟩ := hJ
  set ψ := (C i).circle
  -- an innermost circle
  let inside : Fin (C i).numCircles → Finset (Fin (C i).numCircles) := fun j =>
    (J i).filter fun k => ψ k '' sphere 0 1 ⊆ ψ j '' ball 0 1
  obtain ⟨j, hj, hmin⟩ := (J i).exists_min_image (fun j => (inside j).card) hi
  have hinner : ∀ k ∈ J i, ¬ ψ k '' sphere 0 1 ⊆ ψ j '' ball 0 1 := by
    intro k hk hkj
    refine (hmin k hk).not_gt
      (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨k, ?_, ?_⟩))
    · intro l hl
      simp only [inside, Finset.mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans ((image_mono ball_subset_closedBall).trans
        (Alexander.closedDisc_subset_disc hkj))⟩
    · simp only [inside, Finset.mem_filter]
      exact ⟨hk, hkj⟩
    · simp only [inside, Finset.mem_filter, not_and]
      exact fun _ h => Alexander.not_subset_disc_both h h
  have hoff : ∀ k ∈ J i, k ≠ j → Disjoint (ψ k '' sphere 0 1) (ψ j '' closedBall 0 1) :=
    fun k hk hkj => by
    rcases Alexander.subset_disc_or_compl (ψ j)
      ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image (ψ k)
        (ψ k).continuous.continuousOn) ((C i).disjoint_circle hkj) with h | h
    · exact absurd h (hinner k hk)
    · exact ((disjoint_image_iff (ψ j).injective).2 disjoint_compl_left).mono_left h
  -- the box of the circle
  set O : Set ℂ := ψ j ⁻¹' (ball 0 1 \ ⋃ k ∈ (J i).erase j, ψ k '' sphere 0 1)
  have hO : IsOpen O := (isOpen_ball.sdiff ((Finset.finite_toSet _).isClosed_biUnion fun k _ =>
    ((isCompact_sphere 0 1).image (ψ k).continuous).isClosed)).preimage (ψ j).continuous
  have hBO : closedBall (0 : ℂ) 1 ⊆ O := fun x hx => by
    refine ⟨(C i).circle_subset j (mem_image_of_mem _ hx), ?_⟩
    simp only [mem_iUnion, Finset.mem_erase, exists_prop, not_exists, not_and, and_imp]
    exact fun k hkj hk h => disjoint_left.1 (hoff k hk hkj) h (mem_image_of_mem _ hx)
  obtain ⟨ε, hε, hεO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hO hBO
  rw [cthickening_closedBall hε.le zero_le_one, add_comm] at hεO
  obtain ⟨hw, hwC, hVi⟩ := hV i
  set τ := w i / 5
  have hτ : 0 < τ := by simp only [τ]; linarith
  let σ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun p => (ψ j p.1, τ * p.2), fun p => ((ψ j).symm p.1, p.2 / τ),
      fun p => by simp [hτ.ne'], fun p => by simp [mul_div_cancel₀ _ hτ.ne']⟩,
      (((ψ j).contDiff.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contMDiff,
      (((ψ j).symm.contDiff.comp contDiff_fst).prodMk (contDiff_snd.div_const _)).contMDiff⟩
  let κ : OpenPartialHomeomorph (ℂ × ℝ) N :=
    σ.toHomeomorph.toOpenPartialHomeomorph.trans (C i).chart
  have hσ : ∀ p ∈ Alexander.cutBox ε,
      σ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-w i) (w i) := fun p hp => by
    refine ⟨ball_subset_closedBall (hεO hp.1).1, ?_⟩
    change τ * p.2 ∈ Icc (-w i) (w i)
    constructor <;> simp only [τ] <;> nlinarith [hp.2.1, hp.2.2]
  have hσC : ∀ p ∈ Alexander.cutBox ε, σ p ∈ (C i).chart.source := fun p hp =>
    (C i).box_subset ⟨(hσ p hp).1, by linarith [(hσ p hp).2.1], by linarith [(hσ p hp).2.2]⟩
  have hbox : Alexander.cutBox ε ⊆ κ.source := fun p hp => ⟨mem_univ _, hσC p hp⟩
  have hκ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ κ.source :=
    ((C i).smooth.comp σ.contDiff.contMDiff.contMDiffOn fun p hp => hp.2).congr fun p _ => rfl
  have hκ' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ κ.symm κ.target :=
    (σ.symm.contDiff.contMDiff.comp_contMDiffOn ((C i).smooth_symm.mono fun y hy => hy.1)).congr
      fun p _ => rfl
  have hκt : κ '' Alexander.cutBox ε ⊆ (T.tube i).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (C i).target_subset ((C i).chart.map_source (hσC p hp))
  have hκO : κ '' Alexander.cutBox ε ⊆ T.height ⁻¹' Iio 1 :=
    fun y hy => T.height_lt_one (hκt hy)
  have hcyl : ∀ p ∈ Alexander.cutBox ε, κ p ∈ Z ↔ ‖p.1‖ = 1 := fun p hp => by
    refine (hVi (σ p).1 (hσ p hp).1 (σ p).2 (hσ p hp).2).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨k, hk, hkx⟩
      rcases eq_or_ne k j with rfl | hkj
      · exact mem_sphere_zero_iff_norm.1 ((ψ k).injective.mem_set_image.1 hkx)
      · exact absurd (mem_iUnion₂.2 ⟨k, Finset.mem_erase.2 ⟨hkj, hk⟩, hkx⟩) (hεO hp.1).2
    · exact ⟨j, hj, mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h)⟩
  obtain ⟨P, Q, hP, hQ, hPQ, hZe, hPb, hQb, hPL, hQL⟩ :=
    hZ.exists_cappedHalves hε hκ hκ' hbox hcyl
  have hPZ : P ⊆ Z := hZe ▸ subset_union_left.trans subset_union_left
  have hQZ : Q ⊆ Z := hZe ▸ subset_union_right
  -- connected parts of the sphere off the box are on one side
  have hsplit : ∀ B, IsPreconnected B → B ⊆ Z → Disjoint B (κ '' Alexander.cutBox ε) →
      B ⊆ P ∨ B ⊆ Q := fun B hB hBZ hBb => by
    refine isPreconnected_iff_subset_of_disjoint_closed.1 hB P Q hP.isClosed hQ.isClosed
      (fun y hy => ?_) (by rw [hPQ.inter_eq, inter_empty])
    have hyZ := hBZ hy
    rw [hZe] at hyZ
    rcases hyZ with (h | ⟨p, hp, rfl⟩) | h
    · exact Or.inl h
    · exact absurd (mem_image_of_mem κ (Alexander.mem_cutBox hε.le hp.1.le (by linarith [hp.2.1])
        (by linarith [hp.2.2]))) (disjoint_left.1 hBb hy)
    · exact Or.inr h
  -- each capped half has fewer circles
  have key : ∀ (S : Set N) (K R : Set (ℂ × ℝ)), IsCompact S → S ⊆ Z →
      IsLevelSphere (S ∪ κ '' K) → IsClosed (κ '' K) →
      (∀ p ∈ K, p ∈ Alexander.cutBox ε ∧ ‖p.1‖ ≤ 1 ∧ 1 ≤ |p.2|) →
      IsPreconnected R → R ⊆ K → κ '' R ⊆ S → (∀ p ∈ K, κ p ∈ S → p ∈ R) →
      (∀ p ∈ Alexander.cutBox ε, |p.2| < 2 → κ p ∉ S) →
      (∀ B, IsPreconnected B → B ⊆ Z → Disjoint B (κ '' Alexander.cutBox ε) →
        (B ∩ S).Nonempty → B ⊆ S) →
      BoundsSmoothBallIn (T.height ⁻¹' Iio 1) (S ∪ κ '' K) := by
    intro S K R hS hSZ hL hKc hK hR hRK hRS hSK hmid hone
    set w' := Function.update w i (τ / 2)
    let band : ∀ l, Fin (C l).numCircles → Set N := fun l k =>
      (C l).chart '' ((C l).circle k '' sphere 0 1) ×ˢ Icc (-w' l) (w' l)
    let J'' := Function.update J i ((J i).erase j)
    let J' : ∀ l, Finset (Fin (C l).numCircles) := fun l => (J'' l).filter fun k => band l k ⊆ S
    have hlt : ∑ l, (J' l).card < ∑ l, (J l).card := by
      refine Finset.sum_lt_sum (fun l _ => (Finset.card_filter_le _ _).trans ?_)
        ⟨i, Finset.mem_univ _, (Finset.card_filter_le _ _).trans_lt ?_⟩
      · rcases eq_or_ne l i with rfl | hl
        · simp only [J'', Function.update_self]
          exact Finset.card_erase_le
        · simp [J'', Function.update_of_ne hl]
      · simp only [J'', Function.update_self]
        exact Finset.card_erase_lt_of_mem hj
    have hw' : ∀ l, 0 < w' l ∧ w' l ≤ w l ∧ w' l ≤ (C l).width := fun l => by
      rcases eq_or_ne l i with rfl | hl
      · simp only [w', Function.update_self]
        exact ⟨by linarith, by simp only [τ]; linarith, by simp only [τ]; linarith⟩
      · simp only [w', Function.update_of_ne hl]
        exact ⟨(hV l).1, le_rfl, (hV l).2.1⟩
    refine ih _ hlt (Z := S ∪ κ '' K) J' w' hL ?_ (fun l => ?_) (fun l => ?_) rfl
    · exact union_subset (hSZ.trans hZ1) ((image_mono fun p hp => (hK p hp).1).trans hκO)
    · obtain ⟨hwl, hwlw, hwlC⟩ := hw' l
      refine ⟨hwl, hwlC, fun x hx z hz => ?_⟩
      have hzl : z ∈ Icc (-w l) (w l) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hVl := (hV l).2.2
      have hsrc : ((x, z) : ℂ × ℝ) ∈ (C l).chart.source :=
        (C l).box_subset ⟨hx, by linarith [hz.1], by linarith [hz.2]⟩
      have hband : ∀ k ∈ J'' l, (band l k ∩ S).Nonempty → band l k ⊆ S := fun k hk hne => by
        refine hone _ ((((isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).image _
          ((C l).circle k).continuous.continuousOn).prod isPreconnected_Icc).image _
            ((C l).chart.continuousOn.mono ?_)) ?_ ?_ hne
        · rintro ⟨a, b⟩ ⟨ha, hb⟩
          exact (C l).box_subset ⟨ball_subset_closedBall ((C l).circle_subset k
            (image_mono sphere_subset_closedBall ha)), by linarith [hb.1], by linarith [hb.2]⟩
        · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          refine (hVl a (ball_subset_closedBall ((C l).circle_subset k
            (image_mono sphere_subset_closedBall ha))) b
              ⟨by linarith [hb.1], by linarith [hb.2]⟩).2 ⟨k, ?_, ha⟩
          rcases eq_or_ne l i with rfl | hl
          · simp only [J'', Function.update_self] at hk
            exact Finset.mem_of_mem_erase hk
          · simpa [J'', Function.update_of_ne hl] using hk
        · refine disjoint_left.2 ?_
          rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ ⟨p, hp, hpe⟩
          have hab : ((a, b) : ℂ × ℝ) ∈ (C l).chart.source := (C l).box_subset
            ⟨ball_subset_closedBall ((C l).circle_subset k
              (image_mono sphere_subset_closedBall ha)), by linarith [hb.1], by linarith [hb.2]⟩
          rcases eq_or_ne l i with rfl | hl
          · have e : σ p = (a, b) := (C l).chart.injOn (hσC p hp) hab hpe
            simp only [J'', Function.update_self] at hk
            refine (hεO hp.1).2 (mem_iUnion₂.2 ⟨k, hk, ?_⟩)
            rwa [show ψ j p.1 = a from congrArg Prod.fst e]
          · exact (T.disjoint_tube hl).notMem_of_mem_left
              ((C l).target_subset ((C l).chart.map_source hab))
              (hpe ▸ hκt (mem_image_of_mem κ hp))
      constructor
      · rintro (hS' | ⟨p, hp, hpe⟩)
        · obtain ⟨k, hk, hkx⟩ := (hVl x hx z hzl).1 (hSZ hS')
          have hk'' : k ∈ J'' l := by
            rcases eq_or_ne l i with rfl | hl
            · simp only [J'', Function.update_self]
              refine Finset.mem_erase.2 ⟨fun hkj => ?_, hk⟩
              subst hkj
              obtain ⟨a, ha, rfl⟩ := hkx
              simp only [w', Function.update_self] at hz
              have hb : ((a, z / τ) : ℂ × ℝ) ∈ Alexander.cutBox ε :=
                Alexander.mem_cutBox hε.le (mem_sphere_zero_iff_norm.1 ha).le
                  (by change -5 ≤ z / τ; rw [le_div_iff₀ hτ]; linarith [hz.1])
                  (by change z / τ ≤ 5; rw [div_le_iff₀ hτ]; linarith [hz.2])
              refine hmid _ hb ?_ (show (C l).chart (ψ k a, τ * (z / τ)) ∈ S by
                rw [mul_div_cancel₀ _ hτ.ne']; exact hS')
              rw [abs_div, abs_of_pos hτ, div_lt_iff₀ hτ, abs_lt]
              exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
            · simpa [J'', Function.update_of_ne hl] using hk
          exact ⟨k, Finset.mem_filter.2 ⟨hk'', hband k hk'' ⟨_, ⟨_, ⟨hkx, hz⟩, rfl⟩, hS'⟩⟩, hkx⟩
        · exfalso
          rcases eq_or_ne l i with rfl | hl
          · have e : σ p = (x, z) := (C l).chart.injOn (hσC p (hK p hp).1) hsrc hpe
            simp only [w', Function.update_self] at hz
            have h2 : τ * p.2 = z := congrArg Prod.snd e
            rcases le_abs.1 (hK p hp).2.2 with h | h <;> nlinarith [hz.1, hz.2]
          · exact (T.disjoint_tube hl).notMem_of_mem_left
              ((C l).target_subset ((C l).chart.map_source hsrc))
              (hpe ▸ hκt (mem_image_of_mem κ (hK p hp).1))
      · rintro ⟨k, hk, hkx⟩
        exact Or.inl ((Finset.mem_filter.1 hk).2 ⟨_, ⟨hkx, hz⟩, rfl⟩)
    · rcases eq_or_ne l i with rfl | hl
      · refine (hsep l).union_cap hSZ hS.isClosed hKc ?_
          (hR.image κ (κ.continuousOn.mono fun p hp => hbox (hK p (hRK hp)).1)) (image_mono hRK)
          hRS ?_ ?_
        · rintro _ ⟨p, hp, rfl⟩
          obtain ⟨h1, h2⟩ := hσ p (hK p hp).1
          exact ⟨σ p, ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩, rfl⟩
        · refine disjoint_left.2 ?_
          rintro _ ⟨p, hp, rfl⟩ ⟨⟨a, b⟩, ⟨ha, hb⟩, hq⟩
          obtain rfl : b = 0 := hb
          have e : σ p = (a, 0) := (C l).chart.injOn (hσC p (hK p (hRK hp)).1)
            ((C l).box_subset ⟨ha, by linarith [(C l).width_pos], (C l).width_pos.le⟩) hq.symm
          have h2 : τ * p.2 = 0 := congrArg Prod.snd e
          have h3 := (hK p (hRK hp)).2.2
          rw [(mul_eq_zero.1 h2).resolve_left hτ.ne', abs_zero] at h3
          linarith
        · rintro _ ⟨h, p, hp, rfl⟩
          exact mem_image_of_mem κ (hSK p hp h)
      · exact (hsep l).union_of_disjoint hSZ (disjoint_left.2 fun y hy hy' =>
          (T.disjoint_tube hl).notMem_of_mem_left hy'
            (hκt (image_mono (fun p hp => (hK p hp).1) hy)))
  have hsphere : ∀ a : ℝ, IsPreconnected (Alexander.cylinder {a}) := fun a => by
    have e : Alexander.cylinder {a} = sphere (0 : ℂ) 1 ×ˢ ({a} : Set ℝ) := by
      ext p; simp [Alexander.cylinder]
    rw [e]
    exact (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).prod
      isPreconnected_singleton
  have hKbelow : ∀ p ∈ Alexander.capBelow 2,
      p ∈ Alexander.cutBox ε ∧ ‖p.1‖ ≤ 1 ∧ 1 ≤ |p.2| := fun p hp => by
    obtain ⟨hz, hn⟩ := Alexander.mem_capBelow_bounds hp
    exact ⟨Alexander.mem_cutBox hε.le hn (by linarith [hz.1]) (by linarith [hz.2]), hn,
      le_abs.2 (Or.inl (by linarith [hz.1]))⟩
  have hKabove : ∀ p ∈ Alexander.capAbove (-2),
      p ∈ Alexander.cutBox ε ∧ ‖p.1‖ ≤ 1 ∧ 1 ≤ |p.2| := fun p hp => by
    obtain ⟨hz, hn⟩ := Alexander.mem_capAbove_bounds hp
    exact ⟨Alexander.mem_cutBox hε.le hn (by linarith [hz.1]) (by linarith [hz.2]), hn,
      le_abs.2 (Or.inr (by linarith [hz.2]))⟩
  have hclosed : ∀ {K : Set (ℂ × ℝ)}, IsClosed K → K ⊆ Alexander.cutBox ε → IsClosed (κ '' K) :=
    fun hK hKb => (((Alexander.isCompact_cutBox ε).of_isClosed_subset hK hKb).image_of_continuousOn
      (κ.continuousOn.mono (hKb.trans hbox))).isClosed
  have hcapc : IsClosed (Alexander.capBelow 2) ∧ IsClosed (Alexander.capAbove (-2)) :=
    ⟨(isClosed_le continuous_snd continuous_const).inter (isClosed_eq (by fun_prop)
      (Alexander.contDiff_capProfile.continuous.comp (continuous_const.sub continuous_snd))),
      (isClosed_le continuous_const continuous_snd).inter (isClosed_eq (by fun_prop)
      (Alexander.contDiff_capProfile.continuous.comp (continuous_snd.sub continuous_const)))⟩
  have hone1 : ∀ p : ℂ × ℝ, p.2 = 2 ∨ p.2 = -2 → ‖p.1‖ = 1 →
      (p.2 = 2 → p ∈ Alexander.capBelow 2) ∧ (p.2 = -2 → p ∈ Alexander.capAbove (-2)) :=
    fun p _ hn => ⟨fun h => ⟨h.le, by
      rw [h, sub_self, Alexander.capProfile_of_nonpos le_rfl, hn, one_pow]⟩, fun h => ⟨h.ge, by
      rw [h, sub_self, Alexander.capProfile_of_nonpos le_rfl, hn, one_pow]⟩⟩
  refine hZ.boundsSmoothBallIn_of_cappedHalves (isOpen_Iio.preimage T.height.continuous) hε hbox
    hκ hκ' hκO hZe hP hPQ hPb hQb ?_ ?_
  · refine key P _ (Alexander.cylinder {2}) hP hPZ hPL
      (hclosed hcapc.1 fun p hp => (hKbelow p hp).1) hKbelow (hsphere 2) ?_ ?_ ?_ ?_ ?_
    · exact fun p hp => (hone1 p (Or.inl hp.2) hp.1).1 hp.2
    · rintro _ ⟨p, hp, rfl⟩
      have hz : p.2 = 2 := hp.2
      exact (hPb p (Alexander.mem_cutBox hε.le hp.1.le (by linarith) (by linarith))).2
        ⟨hp.1, hz.ge, by linarith⟩
    · intro p hp h
      obtain ⟨hn, hz⟩ := (hPb p (hKbelow p hp).1).1 h
      exact ⟨hn, le_antisymm hp.1 hz.1⟩
    · intro p hp hz h
      linarith [((hPb p hp).1 h).2.1, (abs_lt.1 hz).2]
    · intro B hB hBZ hBb ⟨y, hyB, hyP⟩
      exact (hsplit B hB hBZ hBb).resolve_right fun h => disjoint_left.1 hPQ hyP (h hyB)
  · refine key Q _ (Alexander.cylinder {-2}) hQ hQZ hQL
      (hclosed hcapc.2 fun p hp => (hKabove p hp).1) hKabove (hsphere (-2)) ?_ ?_ ?_ ?_ ?_
    · exact fun p hp => (hone1 p (Or.inr hp.2) hp.1).2 hp.2
    · rintro _ ⟨p, hp, rfl⟩
      have hz : p.2 = -2 := hp.2
      exact (hQb p (Alexander.mem_cutBox hε.le hp.1.le (by linarith) (by linarith))).2
        ⟨hp.1, by linarith, hz.le⟩
    · intro p hp h
      obtain ⟨hn, hz⟩ := (hQb p (hKabove p hp).1).1 h
      exact ⟨hn, le_antisymm hz.2 hp.1⟩
    · intro p hp hz h
      linarith [((hQb p hp).1 h).2.2, (abs_lt.1 hz).1]
    · intro B hB hBZ hBb ⟨y, hyB, hyQ⟩
      exact (hsplit B hB hBZ hBb).resolve_left fun h => disjoint_left.1 hPQ (h hyB) hyQ

/-- If every tube has discs at every height, spheres below height one bound balls there. -/
theorem boundsSmoothBallIn_of_tubeDiscs (hT : T.IsSubordinate)
    (hout : ∀ c ∈ Ioo (0 : ℝ) 1, IsPreconnected {x | c < T.height x})
    (hdisc : ∀ (i : Fin T.edgeCount), ∀ c < 1, ∃ ι δ, T.IsTubeDisc i c ι δ) {Z : Set N}
    (hZ : IsLevelSphere Z) (hZ1 : Z ⊆ T.height ⁻¹' Iio 1) :
    BoundsSmoothBallIn (T.height ⁻¹' Iio 1) Z := by
  obtain ⟨x₀, hx₀, hmax⟩ :=
    hZ.isCompact.exists_isMaxOn hZ.isConnected.nonempty T.height.continuous.continuousOn
  have hx₀1 : T.height x₀ < 1 := hZ1 hx₀
  choose ι δ hι using fun i => hdisc i ((T.height x₀ + 1) / 2) (by linarith)
  choose C w hV hsep using fun i => (hι i).exists_tubeCut hZ fun x hx =>
    (hmax hx).trans_lt (by linarith)
  exact boundsSmoothBallIn_of_tubeCuts hT hout C (fun i => Finset.univ) w hZ hZ1 hV hsep

end GraphThickening

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- In a connected space the points above a level of a product are connected. -/
theorem IsLevelProduct.isPreconnected_lt {Sig : Type*} [TopologicalSpace Sig] [ConnectedSpace Sig]
    [PreconnectedSpace N] {f : C(N, ℝ)} {e : Sig × ℝ → N} (hl : IsLevelProduct f e) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) : IsPreconnected {x | c < f x} := by
  obtain ⟨k, hk, hek⟩ := hl.exists_level
  set U : Set N := {x | c < f x}
  have hU : IsOpen U := isOpen_lt continuous_const f.continuous
  set B : Set N := e '' (univ ×ˢ {t | c < k t})
  have hB : IsPreconnected B := by
    refine (isPreconnected_univ.prod (OrdConnected.isPreconnected ?_)).image _
      hl.isOpenEmbedding.continuous.continuousOn
    exact ⟨fun a ha b _ t ht => show c < k t from lt_of_lt_of_le ha (hk.monotone ht.1)⟩
  have hrest : ∀ x ∈ U, x ∈ B ∨ f x = 1 := fun x hx => by
    rcases hl.cases x with h | h | ⟨⟨a, t⟩, rfl⟩
    · exact absurd (show c < f x from hx) (by rw [h]; exact hc.1.not_gt)
    · exact Or.inr h
    · exact Or.inl ⟨(a, t), ⟨mem_univ _, by change c < k t; rw [← hek a t]; exact hx⟩, rfl⟩
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hsub hd => ?_
  by_contra! hcon
  obtain ⟨y₁, hy₁, hy₁u⟩ := not_subset.1 hcon.1
  obtain ⟨y₂, hy₂, hy₂v⟩ := not_subset.1 hcon.2
  have hBU : B ⊆ U := by
    rintro _ ⟨⟨a, t⟩, ⟨-, ht⟩, rfl⟩
    change c < f (e (a, t))
    rwa [hek]
  -- the side without the product is open and closed
  have hclopen : ∀ u v : Set N, IsOpen u → IsOpen v → U ⊆ u ∪ v → U ∩ (u ∩ v) = ∅ →
      B ⊆ u → U ∩ v ≠ ∅ → False := by
    intro u v hu hv hsub hd hBu hne
    have hv1 : ∀ y ∈ U ∩ v, f y = 1 := fun y hy => (hrest y hy.1).resolve_left fun hyB =>
      eq_empty_iff_forall_notMem.1 hd y ⟨hy.1, hBu hyB, hy.2⟩
    have hcl : IsClosed (U ∩ v) := by
      refine isClosed_of_closure_subset fun y hy => ?_
      have h1 : f y = 1 := closure_minimal (fun z hz => hv1 z hz)
        (isClosed_eq f.continuous continuous_const) hy
      have hyU : y ∈ U := by change c < f y; rw [h1]; exact hc.2
      refine ⟨hyU, (hsub hyU).resolve_left fun hyu => ?_⟩
      obtain ⟨z, hzu, hz⟩ := mem_closure_iff.1 hy u hu hyu
      exact eq_empty_iff_forall_notMem.1 hd z ⟨hz.1, hzu, hz.2⟩
    have huniv := IsClopen.eq_univ ⟨hcl, hU.inter hv⟩ (nonempty_iff_ne_empty.2 hne)
    obtain ⟨a⟩ := (inferInstance : Nonempty Sig)
    have h1 := hv1 (e (a, 0)) (huniv ▸ mem_univ _)
    have h2 : e (a, 0) ∈ f ⁻¹' Ioo 0 1 := hl.range_eq ▸ mem_range_self _
    linarith [h2.2]
  rcases isPreconnected_iff_subset_of_disjoint.1 hB u v hu hv (hBU.trans hsub)
    (subset_eq_empty (inter_subset_inter_left _ hBU) hd) with h | h
  · exact hclopen u v hu hv hsub hd h
      (nonempty_iff_ne_empty.1 ⟨y₁, hy₁, (hsub hy₁).resolve_left hy₁u⟩)
  · exact hclopen v u hv hu (union_comm u v ▸ hsub) (inter_comm u v ▸ hd) h
      (nonempty_iff_ne_empty.1 ⟨y₂, hy₂, (hsub hy₂).resolve_right hy₂v⟩)

end Canon

end
