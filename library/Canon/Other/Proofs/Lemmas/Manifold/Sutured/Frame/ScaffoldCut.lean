import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Components
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CayleyBlend
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CutEssential
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Scaffold
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A scaffold passed back along a disc cut

A scaffold of a cut side whose cores and sheet miss the handle gives one of the side: the same
cores, and the sheet with the disc of the cut added.

## Main results

* `Canon.Sutured.Scaffold.exists_of_handleCut`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.Sutured

/-- Components carried along a homeomorphism of two parts stay simply connected. -/
theorem simplyConnectedSpace_component_of_homeomorph {X : Type*} [TopologicalSpace X] {A B : Set X}
    (Θ : A ≃ₜ B) (hB : ∀ y ∈ B, SimplyConnectedSpace (connectedComponentIn B y)) {x : X}
    (hx : x ∈ A) : SimplyConnectedSpace (connectedComponentIn A x) := by
  have key : ∀ {S : Set X} (a : S), Nonempty (connectedComponent a ≃ₜ connectedComponentIn S a) :=
    fun {S} a => by
      rw [connectedComponentIn_eq_image a.2]
      exact ⟨IsEmbedding.subtypeVal.homeomorphImage _⟩
  obtain ⟨eA⟩ := key (⟨x, hx⟩ : A)
  obtain ⟨eB⟩ := key (Θ ⟨x, hx⟩)
  have := hB _ (Θ ⟨x, hx⟩).2
  have himg : Θ '' connectedComponent ⟨x, hx⟩ = connectedComponent (Θ ⟨x, hx⟩) := by
    simpa only [connectedComponentIn_univ, image_univ, Θ.surjective.range_eq] using
      Θ.image_connectedComponentIn (mem_univ (⟨x, hx⟩ : A))
  exact (eA.symm.trans ((Θ.image _).trans ((Homeomorph.setCongr himg).trans
    eB))).toHomotopyEquiv.simplyConnectedSpace

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h h₁ : N → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A submersion of the coordinates of a smooth chart is one of the manifold. -/
private theorem surjective_mfderiv_comp_chart_symm
    (hes : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (hes' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : ℂ × ℝ → V} {p : ℂ × ℝ} (hp : p ∈ e.source) {L : ℂ × ℝ →L[ℝ] V}
    (hG : HasFDerivAt G L p) (hL : Surjective L) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y => G (e.symm y)) (e p)) := by
  have hem : e.symm.MDifferentiable (𝓡 3) 𝓘(ℝ, ℂ × ℝ) :=
    ⟨hes'.mdifferentiableOn (by simp), hes.mdifferentiableOn (by simp)⟩
  have h₂ := (hem.mdifferentiableAt (e.map_source hp)).hasMFDerivAt
  have h₁ : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, V) G (e.symm (e p)) L := by
    rw [e.left_inv hp]
    exact hG.hasMFDerivAt
  rw [show (fun y => G (e.symm y)) = G ∘ e.symm from rfl, (h₁.comp (e p) h₂).mfderiv]
  exact hL.comp (hem.mfderiv_bijective (e.map_source hp)).2

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Transversality to the edge passes back along a handle cut off the handle. -/
theorem surjective_mfderiv_of_handleCut (hh : Chartwise.IsCompactSide h)
    (hh₁ : Chartwise.IsCompactSide h₁) (he : Chartwise.IsMeridianChart h e)
    (hc : Chartwise.IsHandleCut h e τ h₁) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : N → V} {x : N} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G)
    (hx : x ∉ e '' Chartwise.handleRegion τ) (h0 : h x = 0)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (h₁ y, G y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (h y, G y)) x) :=
  surjective_mfderiv_prodMk_congr
    ((hh₁.contMDiff _).mdifferentiableAt (by simp)) ((hh.contMDiff _).mdifferentiableAt (by simp))
    ((hG _).mdifferentiableAt (by simp)) ((hc.sign_iff_of_notMem he hx).2.2 h0) h0 (hh.regular _ h0)
    (eventually_of_mem (hc.isClosed_image_handleRegion.isOpen_compl.mem_nhds hx)
      fun y hy hy0 => ((hc.sign_iff_of_notMem he hy).1.1 hy0).le) hs

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A finger off the handle passes back along a handle cut. -/
theorem exists_finger_of_handleCut (he : Chartwise.IsMeridianChart h e)
    (hc : Chartwise.IsHandleCut h e τ h₁) {k : N → ℝ}
    (hk : ∀ x ∈ e '' Chartwise.handleRegion τ, k x < 0)
    (hf : ∃ (c : OpenPartialHomeomorph (ℂ × ℝ) N) (C : Set (ℂ × ℝ)), IsLevelChart h₁ c ∧
      IsCompact C ∧ Convex ℝ C ∧ C ⊆ c.source ∧ (∃ p ∈ C, p.2 = 0) ∧
      c '' C = {x | 0 ≤ k x ∧ h₁ x ≤ 0}) :
    ∃ (c : OpenPartialHomeomorph (ℂ × ℝ) N) (C : Set (ℂ × ℝ)), IsLevelChart h c ∧
      IsCompact C ∧ Convex ℝ C ∧ C ⊆ c.source ∧ (∃ p ∈ C, p.2 = 0) ∧
      c '' C = {x | 0 ≤ k x ∧ h x ≤ 0} := by
  set H := e '' Chartwise.handleRegion τ
  have hcore : ∀ {x}, 0 ≤ k x → x ∉ H := fun hx hxH => (hk _ hxH).not_ge hx
  have hpos : ∀ x ∉ H, 0 < h₁ x ↔ 0 < h x := fun x hx => (hc.sign_iff_of_notMem he hx).1
  obtain ⟨c, C, hcl, hC, hCv, hCs, hpt, heq⟩ := hf
  have hsub : C ⊆ c.source ∩ c ⁻¹' Hᶜ := fun p hp =>
    ⟨hCs hp, hcore (heq.subset (mem_image_of_mem c hp)).1⟩
  refine ⟨c.restrOpen (c.source ∩ c ⁻¹' Hᶜ)
    (c.isOpen_inter_preimage hc.isClosed_image_handleRegion.isOpen_compl), C,
    ⟨hcl.contMDiffOn.mono inter_subset_left, hcl.contMDiffOn_symm.mono inter_subset_left,
      fun p hp => ?_, fun p hp => ?_⟩, hC, hCv, subset_inter hCs hsub, hpt, ?_⟩
  · exact (hpos _ hp.2.2).symm.trans (hcl.pos_iff p hp.1)
  · exact (hc.sign_iff_of_notMem he hp.2.2).2.symm.trans (hcl.eq_zero_iff p hp.1)
  · show c '' C = _
    rw [heq]
    ext x
    refine and_congr_right fun hx => ?_
    rw [← not_lt, ← not_lt, hpos x (hcore hx)]

namespace Scaffold

/-- A scaffold of a cut side whose cores and sheet miss the handle gives one of the side, with the
same cores. -/
theorem exists_of_handleCut (S : Scaffold h₁) (hh : Chartwise.IsCompactSide h)
    (hh₁ : Chartwise.IsCompactSide h₁) (he : Chartwise.IsMeridianChart h e)
    (hc : Chartwise.IsHandleCut h e τ h₁)
    (hno : ¬ BoundsDiscIn {x | h x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1))
    (hcores : ∀ i, ∀ x ∈ e '' Chartwise.handleRegion τ, S.core i x < 0)
    (hsheet : Disjoint S.sheet (e '' Chartwise.handleRegion τ)) :
    ∃ S' : Scaffold h, ∀ i, ∃ j, S'.core i = S.core j := by
  classical
  set HR := Chartwise.handleRegion τ
  set H := e '' HR
  set D := e '' (closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)})
  have hτ := hc.pos
  have hsrc : HR ⊆ e.source := hc.handleRegion_subset
  have hDsub : closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ HR := fun p ⟨hp1, hp2⟩ => by
    rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl hp2]
    exact Chartwise.mem_handleRegion_zero hτ (mem_closedBall_zero_iff.1 hp1)
  have hDH : D ⊆ H := image_mono hDsub
  have hpos : ∀ x ∉ H, 0 < h₁ x ↔ 0 < h x := fun x hx => (hc.sign_iff_of_notMem he hx).1
  have hzero : ∀ x ∉ H, h₁ x = 0 ↔ h x = 0 := fun x hx => (hc.sign_iff_of_notMem he hx).2
  have hnn : ∀ x ∉ H, 0 ≤ h₁ x ↔ 0 ≤ h x := fun x hx => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, hpos x hx, hzero x hx, @eq_comm _ (0 : ℝ)]
  have hcore : ∀ {i x}, 0 ≤ S.core i x → x ∉ H := fun hk hx => (hcores _ _ hx).not_ge hk
  have hcont : ∀ i, Continuous (S.core i) := fun i => (S.contMDiff_core i).continuous
  have hcores' : IsClosed {x | ∀ i, S.core i x ≤ 0} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hcont i) continuous_const
  have hold : IsClosed S.sheet := IsClosed.inter
    ((isClosed_le continuous_const hh₁.contMDiff.continuous).inter hcores')
    (isClosed_singleton.preimage S.contMDiff.continuous)
  set B := S.sheet ∪ ⋃ i, {x | 0 ≤ S.core i x}
  have hB : IsClosed B :=
    hold.union (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (hcont i))
  have hBH : Disjoint B H := hsheet.union_left
    (disjoint_iUnion_left.2 fun i => disjoint_left.2 fun x hx => hcore hx)
  -- the cut off
  obtain ⟨χ, hχ, hχ1, hχc, hχs⟩ := exists_contDiff_bump (Chartwise.isCompact_handleRegion τ)
    (e.isOpen_inter_preimage hB.isOpen_compl) fun p hp =>
      ⟨hsrc hp, disjoint_right.1 hBH (mem_image_of_mem e hp)⟩
  set C := e '' tsupport χ
  have hχsrc : tsupport χ ⊆ e.source := hχs.trans inter_subset_left
  have hC : IsClosed C :=
    (hχc.isCompact.image_of_continuousOn (e.continuousOn.mono hχsrc)).isClosed
  have hCB : Disjoint C B := disjoint_left.2 fun x ⟨p, hp, hpx⟩ => hpx ▸ (hχs hp).2
  let χN : N → ℝ := fun x => if x ∈ e.target then χ (e.symm x) else 0
  have hχN0 : ∀ x ∉ C, χN x = 0 := fun x hx => by
    by_cases hxe : x ∈ e.target
    · simp only [χN, if_pos hxe]
      exact image_eq_zero_of_notMem_tsupport fun h' => hx ⟨_, h', e.right_inv hxe⟩
    · exact if_neg hxe
  have hχNH : ∀ x ∈ H, ∀ᶠ y in 𝓝 x, χN y = 1 ∧ y ∈ e.target := fun x ⟨p, hp, hpx⟩ => by
    have hxe : x ∈ e.target := hpx ▸ e.map_source (hsrc hp)
    have hev : ∀ᶠ y in 𝓝 x, χ (e.symm y) = 1 :=
      (e.continuousAt_symm hxe).tendsto.eventually (p := fun q => χ q = 1) (by
      rw [← hpx, e.left_inv (hsrc hp)]
      exact hχ1.filter_mono (nhds_le_nhdsSet hp))
    filter_upwards [hev, e.open_target.mem_nhds hxe] with y hy hye
    exact ⟨by simp only [χN, if_pos hye, hy], hye⟩
  have hχNs : ∀ x ∈ e.target, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ χN x := fun x hx =>
    (hχ.contMDiff.contMDiffAt.comp x
      (he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hx))).congr_of_eventuallyEq
      (eventually_of_mem (e.open_target.mem_nhds hx) fun y hy => if_pos hy)
  let tN : N → ℝ := fun x => (e.symm x).2
  have htN : ∀ x ∈ e.target, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ tN x := fun x hx =>
    contDiff_snd.contMDiff.contMDiffAt.comp x
      (he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hx))
  let ψ₁ := S.disc
  let F : N → ℂ := fun x =>
    if χN x = 1 then cayleyChart (tN x) else
      if χN x = 0 then ψ₁ x else cayleyBlend (χN x) (tN x) (ψ₁ x)
  have hFH : ∀ x ∈ H, F =ᶠ[𝓝 x] fun y => cayleyChart (tN y) := fun x hx =>
    (hχNH x hx).mono fun y hy => if_pos hy.1
  have hFout : ∀ x ∉ C, F =ᶠ[𝓝 x] ψ₁ := fun x hx =>
    eventually_of_mem (hC.isOpen_compl.mem_nhds hx) fun y hy => by
      simp only [F, hχN0 y hy, zero_ne_one, if_false, if_true]
  -- the side off the cores and off the handle
  set Sn := offCoresOf h S.core
  have hoff : ∀ {x}, x ∈ Sn → x ∉ H → x ∈ offCoresOf h₁ S.core := fun hx hxH =>
    ⟨(hnn _ hxH).2 hx.1, hx.2⟩
  have hmid : ∀ x ∈ Sn, x ∈ C → x ∉ H → ψ₁ x ≠ 1 ∧ ‖ψ₁ x‖ = 1 ∧ tN x ≠ 0 ∧ x ∈ e.target ∧
      F =ᶠ[𝓝 x] fun y => cayleyBlend (χN y) (tN y) (ψ₁ y) := fun x hx hxC hxH => by
    have hne : ψ₁ x ≠ 1 := fun h1 => disjoint_left.1 hCB hxC (.inl ⟨hoff hx hxH, h1⟩)
    obtain ⟨p, hp, rfl⟩ := hxC
    have hps := hχsrc hp
    have ht : tN (e p) ≠ 0 := fun ht => hxH (mem_image_of_mem e (by
      simp only [tN, e.left_inv hps] at ht
      have hp0 : p = (p.1, (0 : ℝ)) := Prod.ext rfl ht
      rw [hp0]
      refine Chartwise.mem_handleRegion_zero hτ (not_lt.1 fun hlt => ?_)
      have hlt0 : h (e p) < 0 := (not_lt.1 fun h0 => hlt.not_gt
        ((he.pos_iff p hps).1 h0)).lt_of_ne fun h0 => hlt.ne' ((he.eq_zero_iff p hps).1 h0)
      exact hlt0.not_ge hx.1))
    refine ⟨hne, S.norm_eq_one _ (hoff hx hxH), ht, e.map_source hps, ?_⟩
    filter_upwards [(htN _ (e.map_source hps)).continuousAt.eventually_ne ht,
      S.contMDiff.continuous.continuousAt.eventually_ne hne] with y hyt hy1
    simp only [F]
    split_ifs with h1 h0
    · rw [h1, cayleyBlend_one hyt]
    · rw [h0, cayleyBlend_zero hy1]
    · rfl
  -- the map is smooth near the side off the cores
  have hsmooth : ∀ x ∈ Sn, ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ F y := fun x hx => by
    by_cases hxH : x ∈ H
    · filter_upwards [(hFH x hxH).eventuallyEq_nhds, hχNH x hxH] with y hy hy'
      exact (contDiff_cayleyChart.contMDiff.contMDiffAt.comp y
        (htN y hy'.2)).congr_of_eventuallyEq hy
    by_cases hxC : x ∈ C
    · obtain ⟨hne, hnorm, ht, hxe, hev⟩ := hmid x hx hxC hxH
      have hu := (norm_cayleyBlend (a := χN x) (t := tN x) hnorm).2
      have hne' : ∀ᶠ y in 𝓝 x, (1 - (χN y : ℂ)) * cayleyLine (ψ₁ y) + χN y / tN y ≠ Complex.I := by
        refine ContinuousAt.eventually_ne ?_ hu
        have hl : ContinuousAt (fun y => cayleyLine (ψ₁ y)) x :=
          (continuousAt_const.mul (S.contMDiff.continuous.continuousAt.add continuousAt_const)).div
            (S.contMDiff.continuous.continuousAt.sub continuousAt_const) (sub_ne_zero.2 hne)
        have ha : ContinuousAt (fun y => (χN y : ℂ)) x :=
          Complex.continuous_ofReal.continuousAt.comp (hχNs x hxe).continuousAt
        exact ((continuousAt_const.sub ha).mul hl).add (ha.div
          (Complex.continuous_ofReal.continuousAt.comp (htN x hxe).continuousAt)
          (Complex.ofReal_ne_zero.2 ht))
      filter_upwards [hev.eventuallyEq_nhds, e.open_target.mem_nhds hxe,
        (htN x hxe).continuousAt.eventually_ne ht,
        S.contMDiff.continuous.continuousAt.eventually_ne hne, hne'] with y hy hye hyt hy1 hyu
      exact (ContMDiffAt.comp y (g := fun q : ℝ × ℝ × ℂ => cayleyBlend q.1 q.2.1 q.2.2)
        (f := fun z => (χN z, tN z, ψ₁ z)) (contDiffAt_cayleyBlend hy1 hyt hyu).contMDiffAt
        ((hχNs y hye).prodMk_space ((htN y hye).prodMk_space
          S.contMDiff.contMDiffAt))).congr_of_eventuallyEq hy
    · filter_upwards [(hFout x hxC).eventuallyEq_nhds] with y hy
      exact S.contMDiff.contMDiffAt.congr_of_eventuallyEq hy
  have hside : IsClosed Sn := (isClosed_le continuous_const hh.contMDiff.continuous).inter hcores'
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨μ, hμ0, hμ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (isOpen_interior (s := {x | ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ F x})).isClosed_compl hside
    (disjoint_left.2 fun x hx hxS => hx (mem_interior_iff_mem_nhds.2 (hsmooth x hxS)))
  let ψ : N → ℂ := fun x => μ x • F x
  have hψs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := fun x => by
    by_cases hx : x ∈ interior {x | ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ F x}
    · exact μ.contMDiff.contMDiffAt.smul
        (interior_subset (s := {x | ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ F x}) hx)
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hμ0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [ψ, hy]
  have hψF : ∀ x ∈ Sn, ψ =ᶠ[𝓝 x] F := fun x hx =>
    (hμ1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by simp [ψ, hy]
  have hval : ∀ x ∈ Sn, ‖ψ x‖ = 1 ∧ (ψ x = 1 ↔ x ∈ S.sheet ∪ D) := fun x hx => by
    rw [(hψF x hx).eq_of_nhds]
    by_cases hxH : x ∈ H
    · rw [(hFH x hxH).eq_of_nhds]
      refine ⟨norm_cayleyChart _, cayleyChart_eq_one_iff.trans ?_⟩
      obtain ⟨p, hp, rfl⟩ := hxH
      simp only [tN, e.left_inv (hsrc hp), mem_union,
        disjoint_right.1 hsheet (mem_image_of_mem e hp), false_or]
      refine ⟨fun h0 => ⟨p, ⟨mem_closedBall_zero_iff.2 hp.1, h0⟩, rfl⟩, fun ⟨q, hq, hqp⟩ => ?_⟩
      rw [← e.injOn (hsrc (hDsub hq)) (hsrc hp) hqp]
      exact hq.2
    have hD : x ∉ D := fun h' => hxH (hDH h')
    by_cases hxC : x ∈ C
    · obtain ⟨hne, hnorm, ht, -, hev⟩ := hmid x hx hxC hxH
      rw [hev.eq_of_nhds]
      exact ⟨(norm_cayleyBlend hnorm).1.1, iff_of_false (norm_cayleyBlend hnorm).1.2
        fun h' => h'.elim (fun hs => disjoint_left.1 hCB hxC (.inl hs)) hD⟩
    · rw [(hFout x hxC).eq_of_nhds]
      exact ⟨S.norm_eq_one x (hoff hx hxH), fun h1 => .inl ⟨hoff hx hxH, h1⟩,
        fun h' => h'.elim (fun hs => hs.2) fun hd => absurd hd hD⟩
  have hDS : D ⊆ Sn := fun x hx =>
    ⟨(hc.nonneg_and_nonpos_of_mem he (hDH hx)).1, fun i => (hcores i x (hDH hx)).le⟩
  have holdS : S.sheet ⊆ Sn := fun x hx =>
    ⟨(hnn x (disjoint_left.1 hsheet hx)).1 hx.1.1, hx.1.2⟩
  have hsheetEq : sheetOf h S.core ψ = S.sheet ∪ D := Set.ext fun x =>
    ⟨fun hx => (hval x hx.1).2.1 hx.2, fun hx =>
      ⟨hx.elim (fun h' => holdS h') (fun h' => hDS h'),
        (hval x (hx.elim (fun h' => holdS h') fun h' => hDS h')).2.2 hx⟩⟩
  -- near the old sheet nothing changes
  have hψold : ∀ x ∈ S.sheet, ψ =ᶠ[𝓝 x] ψ₁ := fun x hx =>
    (hψF x (holdS hx)).trans (hFout x fun hxC => disjoint_left.1 hCB hxC (.inl hx))
  have hψcore : ∀ x ∈ Sn, ∀ i, S.core i x = 0 → ψ x = ψ₁ x := fun x hx i hk => by
    rw [(hψF x hx).eq_of_nhds, (hFout x fun hxC => disjoint_left.1 hCB hxC
      (.inr (mem_iUnion.2 ⟨i, hk.ge⟩))).eq_of_nhds]
  have himold : ∀ x ∈ S.sheet, (fun y => (ψ y).im) =ᶠ[𝓝 x] fun y => (ψ₁ y).im := fun x hx =>
    (hψold x hx).mono fun y hy => congrArg Complex.im hy
  have hDcl : IsClosed D := (((isCompact_closedBall (0 : ℂ) 1).prod
    isCompact_singleton).image_of_continuousOn (e.continuousOn.mono (hDsub.trans hsrc))).isClosed
  have hDpre : IsPreconnected D := ((convex_closedBall (0 : ℂ) 1).isPreconnected.prod
    isPreconnected_singleton).image _ (e.continuousOn.mono (hDsub.trans hsrc))
  have hDd : Disjoint D S.sheet := (hsheet.symm.mono_left hDH)
  have hcompD : ∀ x ∈ D, connectedComponentIn (sheetOf h S.core ψ) x = D := fun x hx => by
    rw [hsheetEq, union_comm]
    exact connectedComponentIn_union_left hDcl hold hDd hDpre hx
  have hcompOld : ∀ x ∈ S.sheet, connectedComponentIn (sheetOf h S.core ψ) x =
      connectedComponentIn S.sheet x := fun x hx => by
    rw [hsheetEq]
    refine subset_antisymm ?_ (connectedComponentIn_mono x subset_union_left)
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (Or.inl hx)) fun y hy => ?_
    refine (connectedComponentIn_subset _ _ hy).resolve_right fun hyD => ?_
    obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponentIn (x := x) (F := S.sheet ∪ D)) S.sheet D hold hDcl
      (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩ ⟨y, hy, hyD⟩
    exact disjoint_left.1 hDd hz₂ hz₁
  let eD : closedBall (0 : ℂ) 1 ≃ₜ D := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun z => (⟨e (z, 0), mem_image_of_mem e ⟨z.2, mem_singleton _⟩⟩ : D))
      ⟨fun a b hab => ?_, ?_⟩) ?_
    · exact Subtype.ext (congrArg Prod.fst (e.injOn (hsrc (hDsub ⟨a.2, mem_singleton _⟩))
        (hsrc (hDsub ⟨b.2, mem_singleton _⟩)) (congrArg Subtype.val hab)))
    · rintro ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩⟩
      exact ⟨⟨p.1, hp1⟩, Subtype.ext (congrArg e (Prod.ext rfl (Eq.symm hp2)))⟩
    · exact (e.continuousOn.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun z => hsrc (hDsub ⟨z.2, rfl⟩)).subtype_mk _
  have heDval : ∀ z, (eD z : N) = e (z, 0) := fun z => rfl
  have heDzero : ∀ z, h (eD z) = 0 ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    rw [heDval]
    exact he.eq_zero_iff _ (hsrc (hDsub ⟨z.2, rfl⟩))
  have him : ∀ x ∈ D, (fun y => (ψ y).im) =ᶠ[𝓝 x] fun y => (cayleyChart (tN y)).im := fun x hx =>
    ((hψF x (hDS hx)).trans (hFH x (hDH hx))).mono fun y hy => congrArg Complex.im hy
  have him₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ₁ y).im :=
    Complex.imCLM.contMDiff.comp S.contMDiff
  have hd : ∀ w : ℂ, HasFDerivAt (fun p : ℂ × ℝ => (cayleyChart p.2).im)
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ) (w, (0 : ℝ)) := fun w =>
    hasDerivAt_im_cayleyChart.comp_hasFDerivAt (w, (0 : ℝ))
      (f := Prod.snd) (f' := ContinuousLinearMap.snd ℝ ℂ ℝ) hasFDerivAt_snd
  have hreg₀ : regionsOf h S.core ψ =
      {x | 0 < h x} \ (B ∪ e '' (closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)})) := by
    ext x
    constructor
    · rintro ⟨h0, hk, h1⟩
      refine ⟨h0, ?_⟩
      rintro ((hs | hk') | hd')
      · exact h1 ((hval x ⟨h0.le, fun i => (hk i).le⟩).2.2 (.inl hs))
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hk'
        exact (hk i).not_ge hi
      · exact h1 ((hval x ⟨h0.le, fun i => (hk i).le⟩).2.2 (.inr hd'))
    · rintro ⟨h0, hn⟩
      have hk : ∀ i, S.core i x < 0 := fun i => not_le.1 fun hi =>
        hn (.inl (.inr (mem_iUnion.2 ⟨i, hi⟩)))
      exact ⟨h0, hk, fun h1 => hn (((hval x ⟨(show 0 < h x from h0).le, fun i => (hk i).le⟩).2.1
        h1).imp (fun hs => .inl hs) id)⟩
  have hreg₁ : {x | 0 < h₁ x} \ B = regionsOf h₁ S.core S.disc := by
    ext x
    constructor
    · rintro ⟨h0, hn⟩
      have hk : ∀ i, S.core i x < 0 := fun i => not_le.1 fun hi =>
        hn (.inr (mem_iUnion.2 ⟨i, hi⟩))
      exact ⟨h0, hk, fun h1 => hn (.inl ⟨⟨(show 0 < h₁ x from h0).le, fun i => (hk i).le⟩, h1⟩)⟩
    · rintro ⟨h0, hk, h1⟩
      refine ⟨h0, ?_⟩
      rintro (hs | hk')
      exacts [h1 hs.2, (mem_iUnion.1 hk').elim fun i hi => (hk i).not_ge hi]
  obtain ⟨Θ⟩ := hc.nonempty_homeomorph_pos_diff he hB hBH
  exact ⟨{
    card := S.card
    core := S.core
    disc := ψ
    isStage := S.isStage
    disjoint := S.disjoint
    core_transverse := fun i x h0 hk => surjective_mfderiv_of_handleCut hh hh₁ he hc
      (S.contMDiff_core i) (hcore hk.ge) h0
      (S.core_transverse i x ((hzero x (hcore hk.ge)).2 h0) hk)
    mouth := fun i => by
      obtain ⟨f⟩ := S.mouth i
      refine ⟨(Homeomorph.setCongr ?_).trans f⟩
      ext x
      exact ⟨fun hx => ⟨(hzero x (hcore hx.2)).2 hx.1, hx.2⟩,
        fun hx => ⟨(hzero x (hcore hx.2)).1 hx.1, hx.2⟩⟩
    finger := fun i => exists_finger_of_handleCut he hc (hcores i) (S.finger i)
    discsRetreat := fun i => by
      have hset : {x | 0 ≤ h x ∧ 0 ≤ S.core i x} = {x | 0 ≤ h₁ x ∧ 0 ≤ S.core i x} :=
        Set.ext fun x => and_congr_left fun hk => (hnn x (hcore hk)).symm
      rw [hset]
      exact (hc.discsRetreat_side he hh hh₁).trans (S.discsRetreat i) fun x hx => hx.1
    contMDiff := hψs
    norm_eq_one := fun x hx => (hval x hx).1
    regular := fun x hx => by
      rcases hsheetEq.subset hx with h' | h'
      · rw [(himold x h').mfderiv_eq]
        exact S.regular x h'
      · rw [(him x h').mfderiv_eq]
        obtain ⟨⟨w, t⟩, ⟨hp1, hp2⟩, rfl⟩ := h'
        obtain rfl : t = 0 := hp2
        intro h0
        have hs := surjective_mfderiv_comp_chart_symm he.contMDiffOn he.contMDiffOn_symm
          (hsrc (hDsub ⟨hp1, mem_singleton _⟩)) (hd w) fun r => ⟨(0, r / 2), by simp; ring⟩
        rw [h0] at hs
        obtain ⟨v, hv⟩ := hs (1 : ℝ)
        exact one_ne_zero (α := ℝ) hv.symm
    transverse_edge := fun x hx h0 => by
      rcases hsheetEq.subset hx with h' | h'
      · have hxH := disjoint_left.1 hsheet h'
        rw [((EventuallyEq.refl (𝓝 x) h).prodMk (himold x h')).mfderiv_eq]
        exact surjective_mfderiv_of_handleCut hh hh₁ he hc him₁ hxH h0
          (S.transverse_edge x h' ((hzero x hxH).2 h0))
      · have hcongr : (fun y => (h y, (ψ y).im)) =ᶠ[𝓝 x]
            fun y => (h y, (cayleyChart (tN y)).im) :=
          (EventuallyEq.refl (𝓝 x) h).prodMk (him x h')
        rw [hcongr.mfderiv_eq]
        obtain ⟨⟨w, t⟩, ⟨hp1, hp2⟩, rfl⟩ := h'
        obtain rfl : t = 0 := hp2
        have hp := hsrc (hDsub ⟨hp1, mem_singleton _⟩)
        have hw : ‖w‖ = 1 := (he.eq_zero_iff _ hp).1 h0
        have hg : HasFDerivAt (fun q : ℂ × ℝ => 1 - ‖q.1‖ ^ 2)
            (-(2 • (innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ ℂ ℝ))) (w, (0 : ℝ)) :=
          ((hasFDerivAt_fst (p := (w, (0 : ℝ)))).norm_sq).const_sub 1
        have hxe := e.map_source hp
        have hes := he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hxe)
        refine surjective_mfderiv_prodMk_congr (f := fun y => 1 - ‖(e.symm y).1‖ ^ 2)
          (((contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)).contMDiff.contMDiffAt.comp
            _ hes).mdifferentiableAt (by simp))
          ((hh.contMDiff _).mdifferentiableAt (by simp))
          (((Complex.imCLM.contDiff.comp contDiff_cayleyChart).contMDiff.contMDiffAt.comp _
            (htN _ hxe)).mdifferentiableAt (by simp))
          (by simp [e.left_inv hp, hw]) h0 (hh.regular _ h0)
          (eventually_of_mem (e.open_target.mem_nhds hxe) fun y hy hy0 => ?_)
          (surjective_mfderiv_comp_chart_symm he.contMDiffOn he.contMDiffOn_symm
            (G := fun q : ℂ × ℝ => (1 - ‖q.1‖ ^ 2, (cayleyChart q.2).im)) hp
            (hg.prodMk (hd w)) fun r => ⟨((-(r.1 / 2)) • w, r.2 / 2), ?_⟩)
        · rw [← e.right_inv hy]
          refine ((he.pos_iff _ (e.map_target hy)).2 ?_).le
          nlinarith [norm_nonneg (e.symm y).1]
        · refine Prod.ext ?_ ?_
          · simp only [ContinuousLinearMap.prod_apply, _root_.neg_apply, _root_.smul_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply,
              real_inner_smul_right, real_inner_self_eq_norm_sq, hw, nsmul_eq_mul, Nat.cast_ofNat]
            ring
          · simp
            ring
    transverse_core := fun i x hx hk => by
      have h' : x ∈ S.sheet := (hsheetEq.subset hx).resolve_right fun hd' =>
        hcore hk.ge (hDH hd')
      rw [((EventuallyEq.refl (𝓝 x) (S.core i)).prodMk (himold x h')).mfderiv_eq]
      exact S.transverse_core i x h' hk
    transverse_mouth := fun i x hx h0 hk => by
      have hxH := hcore hk.ge
      have h' : x ∈ S.sheet := (hsheetEq.subset hx).resolve_right fun hd' => hxH (hDH hd')
      rw [((EventuallyEq.refl (𝓝 x) h).prodMk ((EventuallyEq.refl (𝓝 x) (S.core i)).prodMk
        (himold x h'))).mfderiv_eq]
      exact surjective_mfderiv_of_handleCut hh hh₁ he hc
        ((S.contMDiff_core i).prodMk_space him₁) hxH h0
        (S.transverse_mouth i x h' ((hzero x hxH).2 h0) hk)
    isDisc := fun x hx => by
      rcases hsheetEq.subset hx with h' | h'
      · rw [hcompOld x h']
        exact S.isDisc x h'
      · rw [hcompD x h']
        exact ⟨eD.symm⟩
    simplyConnected := fun x hx => by
      rw [hreg₀] at hx ⊢
      exact simplyConnectedSpace_component_of_homeomorph Θ
        (fun y hy => hreg₁ ▸ S.simplyConnected y (hreg₁ ▸ hy)) hx
    isPreconnected_collar := fun i => by
      have key : ∀ x, 0 < h x → S.core i x = 0 → ψ x = S.disc x := fun x h0 hk =>
        hψcore x ⟨h0.le, fun j => by
          by_cases hji : j = i
          · exact (hji ▸ hk).le
          · exact (not_le.1 fun hj => disjoint_left.1 (S.disjoint hji) hj hk.ge).le⟩ i hk
      have heq : {x | 0 < h x ∧ S.core i x = 0 ∧ ψ x ≠ 1} =
          {x | 0 < h₁ x ∧ S.core i x = 0 ∧ S.disc x ≠ 1} := by
        ext x
        refine ⟨fun ⟨h0, hk, h1⟩ => ⟨(hpos x (hcore hk.ge)).2 h0, hk, key x h0 hk ▸ h1⟩,
          fun ⟨h0, hk, h1⟩ => ?_⟩
        have h0' := (hpos x (hcore hk.ge)).1 h0
        exact ⟨h0', hk, (key x h0' hk).symm ▸ h1⟩
      exact heq ▸ S.isPreconnected_collar i
    isPreconnected_bottom := fun x hx => by
      rcases hsheetEq.subset hx with h' | h'
      · rw [hcompOld x h']
        exact S.isPreconnected_bottom x h'
      · rw [hcompD x h', show D ∩ {y | ∃ i, S.core i y = 0} = ∅ from
          eq_empty_of_forall_notMem fun y ⟨hy, i, hk⟩ => hcore hk.ge (hDH hy)]
        exact isPreconnected_empty
    essential := fun x hx hfree => by
      rcases hsheetEq.subset hx with h' | h'
      · rw [hcompOld x h'] at hfree ⊢
        obtain ⟨⟨f, hf⟩, hno'⟩ := S.essential x h' hfree
        have hH : ∀ y ∈ connectedComponentIn S.sheet x, y ∉ H := fun y hy =>
          disjoint_left.1 hsheet (connectedComponentIn_subset _ _ hy)
        refine ⟨⟨f, fun z => (hzero _ (hH _ (f z).2)).symm.trans (hf z)⟩, ?_⟩
        have hrim : connectedComponentIn S.sheet x ∩ {y | h y = 0} =
            connectedComponentIn S.sheet x ∩ {y | h₁ y = 0} :=
          Set.ext fun y => and_congr_right fun hy => (hzero y (hH y hy)).symm
        rw [hrim]
        exact hc.not_boundsDiscIn he hh hno
          (disjoint_left.2 fun y hy => hH y hy.1) hno'
      · rw [hcompD x h']
        refine ⟨⟨eD, heDzero⟩, ?_⟩
        have hrim : D ∩ {y | h y = 0} = (fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1 := by
          ext y
          constructor
          · rintro ⟨hy, h0⟩
            refine ⟨(eD.symm ⟨y, hy⟩ : ℂ), mem_sphere_zero_iff_norm.2 ((heDzero _).1 ?_),
              (heDval _).symm.trans (congrArg Subtype.val (eD.apply_symm_apply _))⟩
            rw [eD.apply_symm_apply]
            exact h0
          · rintro ⟨z, hz, rfl⟩
            have hzb : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
            exact ⟨mem_image_of_mem e ⟨hzb, mem_singleton _⟩,
              (he.eq_zero_iff _ (hsrc (hDsub ⟨hzb, mem_singleton _⟩))).2
                (mem_sphere_zero_iff_norm.1 hz)⟩
        rw [hrim]
        exact hno }, fun i => ⟨i, rfl⟩⟩

end Scaffold

end Canon.Sutured

end
