import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscStep
import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CapPush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldPrune

/-!
# Clearing the handle of a disc cut of a scaffold

By diffeomorphisms keeping the sides of the cut side the mouths of the cores and the sheet of a
scaffold are moved off the two caps of the handle, and then the fingers of the cores out of the
handle. So a scaffold of the cut side gives one of the side.

## Main results

* `Canon.Sutured.Scaffold.exists_squeeze_fingers`
* `Canon.Sutured.Scaffold.exists_notMem_sheet`
* `Canon.Sutured.Scaffold.exists_of_cut`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

namespace Chartwise

/-- A chart followed after the reflection of the axis. -/
def flipChart {N : Type*} [TopologicalSpace N] (e : OpenPartialHomeomorph (ℂ × ℝ) N) :
    OpenPartialHomeomorph (ℂ × ℝ) N :=
  ((Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)).toOpenPartialHomeomorph.trans e

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The flipped chart reads the reflected point. -/
theorem flipChart_apply (p : ℂ × ℝ) : flipChart e p = e (p.1, -p.2) := rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The source of the flipped chart is the reflected one. -/
theorem mem_flipChart_source {p : ℂ × ℝ} : p ∈ (flipChart e).source ↔ (p.1, -p.2) ∈ e.source := by
  simp [flipChart, Prod.map, Homeomorph.prodCongr]

/-- The flip of a meridian chart is one. -/
theorem IsMeridianChart.flip (he : IsMeridianChart h e) : IsMeridianChart h (flipChart e) where
  contMDiffOn := he.contMDiffOn.comp
    ((contDiff_fst.prodMk contDiff_snd.neg).contMDiff.contMDiffOn) fun _ hp =>
      mem_flipChart_source.1 hp
  contMDiffOn_symm := ((contDiff_fst.prodMk contDiff_snd.neg).contMDiff.comp_contMDiffOn
    he.contMDiffOn_symm).mono fun _ hy => hy.1
  disc_subset := fun p hp => mem_flipChart_source.2 (he.disc_subset
    ⟨hp.1, by simp [show p.2 = 0 from hp.2]⟩)
  pos_iff := fun _ hp => he.pos_iff _ (mem_flipChart_source.1 hp)
  eq_zero_iff := fun _ hp => he.eq_zero_iff _ (mem_flipChart_source.1 hp)

/-- A handle cut is one in the flipped chart too. -/
theorem IsHandleCut.flip (hc : IsHandleCut h e τ h₁) : IsHandleCut h (flipChart e) τ h₁ := by
  have hflip : ∀ p ∈ slab τ, (p.1, -p.2) ∈ slab τ := fun p hp =>
    ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have himage : flipChart e '' slab τ = e '' slab τ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact mem_image_of_mem e (hflip p hp)
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hflip p hp, by simp [flipChart_apply]⟩
  exact
  { pos := hc.pos
    slab_subset := fun p hp => mem_flipChart_source.2 (hc.slab_subset (hflip p hp))
    contMDiff := hc.contMDiff
    regular := hc.regular
    pos_iff_chart := fun p hp => by
      rw [flipChart_apply, hc.pos_iff_chart _ (mem_flipChart_source.1 hp), handleModel_neg_snd]
    eq_zero_iff_chart := fun p hp => by
      rw [flipChart_apply, hc.eq_zero_iff_chart _ (mem_flipChart_source.1 hp), handleModel_neg_snd]
    pos_iff := himage.symm ▸ hc.pos_iff
    eq_zero_iff := himage.symm ▸ hc.eq_zero_iff }

/-- The upper cap has a point over the centre, below the thickness. -/
theorem exists_handleCap_center (hτ : 0 < τ) :
    ∃ t ∈ Ioo 0 τ, ((0 : ℂ), t) ∈ handleCap τ := by
  have hc : ContinuousOn (fun t => handleModel τ ((0 : ℂ), t)) (Icc 0 τ) :=
    ((contDiff_handleModel τ).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hτ1 : handleModel τ ((0 : ℂ), τ) = 1 := by
    rw [handleModel_of_le hτ (p := ((0 : ℂ), τ)) (le_abs_self τ)]
    simp
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo hτ.le hc
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨handleModel_neg (τ := τ) 0, hτ1.symm ▸ one_pos⟩)
  exact ⟨t, ht, ht0, Ioo_subset_Icc_self ht⟩

end Chartwise

namespace Sutured.Scaffold

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h h₁ : N → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- The fingers of a scaffold are squeezed, keeping the sides, into any neighbourhoods of points of
their mouths. -/
theorem exists_squeeze_fingers (S : Scaffold h) {U : Set N} (hU : IsOpen U)
    (hfU : ∀ i, {y | 0 ≤ S.core i y ∧ h y ≤ 0} ⊆ U) (x : Fin S.card → N)
    (hx : ∀ i, 0 ≤ S.core i (x i) ∧ h (x i) = 0) (W : Fin S.card → Set N)
    (hW : ∀ i, W i ∈ 𝓝 (x i)) :
    ∃ G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ y, (0 < h (G y) ↔ 0 < h y) ∧ (h (G y) = 0 ↔ h y = 0)) ∧
      (∀ y ∉ U, G y = y) ∧ ∀ i, G '' {y | 0 ≤ S.core i y ∧ h y ≤ 0} ⊆ W i := by
  classical
  let Z : Fin S.card → Set N := fun i => {y | 0 ≤ S.core i y ∧ h y ≤ 0}
  have hZ : Pairwise fun i j => Disjoint (Z i) (Z j) := fun i j hij =>
    (S.disjoint hij).mono (fun y hy => hy.1) fun y hy => hy.1
  have hZc : ∀ i, IsCompact (Z i) := fun i => by
    obtain ⟨c, C, -, hC, -, hCs, -, heq⟩ := S.finger i
    show IsCompact {y | 0 ≤ S.core i y ∧ h y ≤ 0}
    exact heq ▸ hC.image_of_continuousOn (c.continuousOn.mono hCs)
  suffices key : ∀ s : Finset (Fin S.card), ∃ G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      (∀ y, (0 < h (G y) ↔ 0 < h y) ∧ (h (G y) = 0 ↔ h y = 0)) ∧ (∀ y ∉ U, G y = y) ∧
      (∀ i ∈ s, G '' Z i ⊆ W i) ∧ ∀ i ∉ s, ∀ y ∈ Z i, G y = y by
    obtain ⟨G, hG, hfix, hGW, -⟩ := key Finset.univ
    exact ⟨G, hG, hfix, fun i => hGW i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨Diffeomorph.refl _ _ _, fun y => ⟨Iff.rfl, Iff.rfl⟩, fun y _ => rfl,
      fun i hi => absurd hi (Finset.notMem_empty i), fun i _ y _ => rfl⟩
  | insert i s his ih =>
    obtain ⟨G, hG, hfix, hGW, hGid⟩ := ih
    obtain ⟨c, C, hc, hC, hCv, hCs, -, heq⟩ := S.finger i
    have hxZ : x i ∈ Z i := ⟨(hx i).1, (hx i).2.le⟩
    obtain ⟨p, hp, hpx⟩ := heq.superset hxZ
    have hGi : G '' Z i = Z i :=
      (image_congr (g := id) (hGid i his)).trans (image_id _)
    set B := ⋃ j ∈ {j | j ≠ i}, G '' Z j
    have hB : IsClosed B := (toFinite _).isClosed_biUnion fun j _ =>
      ((hZc j).image G.continuous).isClosed
    have hCU : c '' C ⊆ U \ B := fun y hy => by
      replace hy : y ∈ Z i := heq.subset hy
      refine ⟨hfU i hy, fun hyB => ?_⟩
      obtain ⟨j, hj, z, hz, rfl⟩ := mem_iUnion₂.1 hyB
      obtain ⟨w, hw, hwz⟩ := hGi.superset hy
      exact disjoint_left.1 (hZ hj) hz (G.injective hwz ▸ hw)
    obtain ⟨g, hg, hgfix, hgW⟩ := hc.exists_squeeze hC hCv hCs hp
      ((hc.eq_zero_iff p (hCs hp)).1 (hpx ▸ (hx i).2)) (hU.sdiff hB) hCU (hpx ▸ hW i)
    refine ⟨G.trans g, fun y => ⟨(hg _).1.trans (hG y).1, (hg _).2.trans (hG y).2⟩,
      fun y hy => ?_, fun j hj => ?_, fun j hj y hy => ?_⟩
    · show g (G y) = y
      rw [hfix y hy, hgfix y fun h => hy h.1]
    · rw [show ⇑(G.trans g) = g ∘ G from rfl, image_comp]
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · rw [hGi, show Z j = c '' C from heq.symm]
        exact hgW
      · rintro _ ⟨z, hz, rfl⟩
        rw [hgfix z fun h => h.2 (mem_iUnion₂.2 ⟨j, fun h' => his (h' ▸ hjs), hz⟩)]
        exact hGW j hjs hz
    · obtain ⟨hji, hjs⟩ := not_or.1 (fun h' => hj (Finset.mem_insert.2 h'))
      show g (G y) = y
      have hyB : G y ∈ B := mem_iUnion₂.2 ⟨j, hji, mem_image_of_mem G hy⟩
      rw [hgfix _ fun h => h.2 hyB, hGid j hjs y hy]

omit [T2Space N] in
/-- Next to each point of the edge there are points of the edge off the sheet. -/
theorem exists_notMem_sheet [IsManifold (𝓡 3) ∞ N] (S : Scaffold h)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {x : N} (hx : h x = 0) {U : Set N} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, h y = 0 ∧ y ∉ S.sheet := by
  by_cases hxs : x ∈ S.sheet
  · obtain ⟨V, -, hxV, hVU, hopen, -⟩ := exists_submersion_box
      (hh.prodMk_space (Complex.imCLM.contMDiff.comp S.contMDiff))
      (S.transverse_edge x hxs hx) hU
    have hmem : ((0 : ℝ), (0 : ℝ)) ∈ (fun y => (h y, (S.disc y).im)) '' V :=
      ⟨x, hxV, Prod.ext hx (by simp [show S.disc x = 1 from hxs.2])⟩
    have ht : Tendsto (fun η : ℝ => ((0 : ℝ), η)) (𝓝[≠] 0) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
      ((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨η, ⟨y, hy, hye⟩, hη⟩ :=
      ((ht.eventually_mem (hopen.mem_nhds hmem)).and self_mem_nhdsWithin).exists
    refine ⟨y, hVU hy, congrArg Prod.fst hye, fun hys => hη ?_⟩
    have h2 : (S.disc y).im = η := congrArg Prod.snd hye
    rw [mem_singleton_iff, ← h2]
    simp [show S.disc y = 1 from hys.2]
  · exact ⟨x, mem_of_mem_nhds hU, hx, hxs⟩

/-- A scaffold of a cut side in which spheres bound balls gives one of the side, whose cores are
images of cores. -/
theorem exists_of_cut [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] (S : Scaffold h₁)
    (hh : Chartwise.IsCompactSide h) (hb : Chartwise.SpheresBoundBalls {x | 0 < h₁ x})
    (he : Chartwise.IsMeridianChart h e) (hc : Chartwise.IsHandleCut h e τ h₁) :
    ∃ (S' : Scaffold h) (Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), ∀ i, ∃ j, S'.core i = S.core j ∘ Ψ.symm := by
  classical
  have hh₁ : Chartwise.IsCompactSide h₁ := hc.isCompactSide he hh
  have hτ := hc.pos
  set e' := Chartwise.flipChart e
  have hc' := hc.flip
  have he' := he.flip
  set Zp := e '' Chartwise.handleCap τ
  set Zm := e' '' Chartwise.handleCap τ
  set H := e '' Chartwise.handleRegion τ
  have hcap : ∀ {p}, p ∈ Chartwise.handleCap τ →
      p ∈ Chartwise.slab τ ∧ (p.1, -p.2) ∈ Chartwise.slab τ := fun {p} hp => by
    have hball := mem_closedBall_zero_iff.2 ((Chartwise.norm_le_one_of_mem_handleCap hp).trans
      (le_add_of_nonneg_right hτ.le))
    exact ⟨⟨hball, by constructor <;> linarith [hp.2.1, hp.2.2]⟩,
      ⟨hball, by constructor <;> linarith [hp.2.1, hp.2.2]⟩⟩
  have hsrc : ∀ {p}, p ∈ Chartwise.handleCap τ → p ∈ e.source ∧ p ∈ e'.source := fun hp =>
    ⟨hc.slab_subset (hcap hp).1, hc'.slab_subset (hcap hp).1⟩
  have hZc : IsCompact Zp ∧ IsCompact Zm :=
    ⟨(Chartwise.isCompact_handleCap τ).image_of_continuousOn
        (e.continuousOn.mono fun p hp => (hsrc hp).1),
      (Chartwise.isCompact_handleCap τ).image_of_continuousOn
        (e'.continuousOn.mono fun p hp => (hsrc hp).2)⟩
  have hZ : Disjoint Zp Zm := disjoint_left.2 fun y ⟨p, hp, hpy⟩ ⟨q, hq, hqy⟩ => by
    have heq := e.injOn (hsrc hp).1 (hc.slab_subset (hcap hq).2) (hpy.trans hqy.symm)
    have h2 : p.2 = -q.2 := congrArg Prod.snd heq
    linarith [Chartwise.pos_of_mem_handleCap hp, Chartwise.pos_of_mem_handleCap hq]
  have hHZ : ∀ y ∈ H, 0 ≤ h₁ y → y ∈ Zp ∪ Zm := fun y hy h0 => by
    obtain ⟨p, hp, rfl⟩ := hy
    have hm := (hc.eq_zero_iff_chart p (hc.handleRegion_subset hp)).1
      ((hc.nonneg_and_nonpos_of_mem he (mem_image_of_mem e hp)).2.antisymm h0)
    rcases le_total 0 p.2 with h2 | h2
    · exact .inl ⟨p, ⟨hm, h2, (le_abs_self _).trans hp.2.1⟩, rfl⟩
    · exact .inr ⟨(p.1, -p.2), ⟨by rw [Chartwise.handleModel_neg_snd]; exact hm, neg_nonneg.2 h2,
        (neg_le_abs _).trans hp.2.1⟩, by simp [e', Chartwise.flipChart_apply]⟩
  -- points of the caps over the centre
  obtain ⟨t, ht, ht0⟩ := Chartwise.exists_handleCap_center hτ
  set qp := e ((0 : ℂ), t)
  set qm := e' ((0 : ℂ), t)
  -- the mouths off these points
  have hpick : ∀ i, ∃ x, (0 ≤ S.core i x ∧ h₁ x = 0) ∧ x ∉ ({qp, qm} : Set N) := fun i => by
    obtain ⟨f⟩ := S.mouth i
    have : Infinite (closedBall (0 : ℂ) 1) := Set.infinite_coe_iff.2
      ((infinite_of_mem_nhds (0 : ℂ) (closedBall_mem_nhds _ one_pos)))
    have hinf : Infinite {x | h₁ x = 0 ∧ 0 ≤ S.core i x} := Infinite.of_injective _ f.symm.injective
    obtain ⟨x, hx, hxq⟩ := (Set.infinite_coe_iff.1 hinf).exists_notMem_finset {qp, qm}
    exact ⟨x, ⟨hx.2, hx.1⟩, by simpa using hxq⟩
  choose x hx hxq using hpick
  obtain ⟨G₁, hG₁, -, hG₁W⟩ := S.exists_squeeze_fingers isOpen_univ (fun i => subset_univ _) x hx
    (fun _ => ({qp, qm} : Set N)ᶜ)
    fun i => ((toFinite _).isClosed.isOpen_compl).mem_nhds (hxq i)
  set S₁ := S.map hh₁.contMDiff hh₁ G₁ hG₁
  set P := ⋃ i, {y | h₁ y = 0 ∧ 0 ≤ S.core i (G₁.symm y)}
  have hP : IsClosed P := isClosed_iUnion_of_finite fun i =>
    (isClosed_eq hh₁.contMDiff.continuous continuous_const).inter
      (isClosed_le continuous_const
        ((S.contMDiff_core i).continuous.comp G₁.symm.continuous))
  have hsheet : ∀ {h' : N → ℝ} (T : Scaffold h'), Chartwise.IsCompactSide h' → IsClosed T.sheet :=
    fun {h'} T hT => IsClosed.inter
      ((isClosed_le continuous_const hT.contMDiff.continuous).inter
        (show IsClosed {y | ∀ i, T.core i y ≤ 0} by
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun i =>
            isClosed_le (T.contMDiff_core i).continuous continuous_const))
      (isClosed_singleton.preimage T.contMDiff.continuous)
  have hqP : qp ∉ P ∧ qm ∉ P := by
    have key : ∀ y, y ∈ P → y ∉ ({qp, qm} : Set N) := fun y hy => by
      obtain ⟨i, h0, hk⟩ := mem_iUnion.1 hy
      refine hG₁W i ⟨G₁.symm y, ⟨hk, ?_⟩, G₁.apply_symm_apply y⟩
      exact ((hG₁ (G₁.symm y)).2.1 (by rwa [G₁.apply_symm_apply])).le
    exact ⟨fun hy => key _ hy (Or.inl rfl), fun hy => key _ hy (Or.inr rfl)⟩
  -- each cap goes into a neighbourhood of one of its points off sheet and mouths
  have htarget : ∀ c : OpenPartialHomeomorph (ℂ × ℝ) N, Chartwise.IsMeridianChart h c →
      Chartwise.IsHandleCut h c τ h₁ → c ((0 : ℂ), t) ∉ P →
      ∃ q ∈ Chartwise.handleCap τ, ‖q.1‖ < 1 ∧ (S₁.sheet ∪ P)ᶜ ∈ 𝓝 (c q) :=
    fun c hcm hcc hqP => by
    set O := ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) τ
    have hO : O ⊆ c.source := fun p hp => hcc.slab_subset
      ⟨mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hp.1).le.trans
        (le_add_of_nonneg_right hτ.le)), by constructor <;> linarith [hp.2.1, hp.2.2]⟩
    have h0 : ((0 : ℂ), t) ∈ O := ⟨mem_ball_self one_pos, ht⟩
    have hU : c '' O ∩ Pᶜ ∈ 𝓝 (c ((0 : ℂ), t)) :=
      ((c.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) hO).inter
        hP.isOpen_compl).mem_nhds ⟨mem_image_of_mem c h0, hqP⟩
    obtain ⟨_, ⟨⟨q, hq, rfl⟩, hyP⟩, hy0, hys⟩ := S₁.exists_notMem_sheet hh₁.contMDiff
      ((hcc.eq_zero_iff_chart _ (hO h0)).2 ht0.1) hU
    exact ⟨q, ⟨(hcc.eq_zero_iff_chart q (hO hq)).1 hy0, Ioo_subset_Icc_self hq.2⟩,
      mem_ball_zero_iff.1 hq.1,
      ((hsheet S₁ hh₁).union hP).isOpen_compl.mem_nhds fun h' => h'.elim hys hyP⟩
  obtain ⟨ap, hap, hap1, hWp⟩ := htarget e he hc hqP.1
  obtain ⟨am, ham, ham1, hWm⟩ := htarget e' he' hc' hqP.2
  obtain ⟨Gp, hGp, hGpfix, hGpW⟩ := hc.exists_capPush he hap hap1 hZc.2.isClosed.isOpen_compl
    (fun y hy => disjoint_left.1 hZ hy) hWp
  obtain ⟨Gm, hGm, hGmfix, hGmW⟩ := hc'.exists_capPush he' ham ham1
    (hZc.1.image Gp.continuous).isClosed.isOpen_compl
    (fun y hy ⟨z, hz, hzy⟩ => disjoint_left.1 hZ hz (Gp.injective
      (hzy.trans (hGpfix y fun h => h hy).symm) ▸ hy)) hWm
  have hcaps : ∀ y ∈ Zp ∪ Zm, Gm (Gp y) ∉ S₁.sheet ∪ P := fun y hy => by
    rcases hy with hy | hy
    · rw [hGmfix _ fun h => h (mem_image_of_mem Gp hy)]
      exact hGpW (mem_image_of_mem Gp hy)
    · rw [hGpfix y fun h => h hy]
      exact hGmW (mem_image_of_mem Gm hy)
  have hG₂ : ∀ y, (0 < h₁ (Gm (Gp y)) ↔ 0 < h₁ y) ∧ (h₁ (Gm (Gp y)) = 0 ↔ h₁ y = 0) := fun y =>
    ⟨(hGm _).1.trans (hGp y).1, (hGm _).2.trans (hGp y).2⟩
  set G₂ := Gp.trans Gm
  have hG₂' : ∀ y, (0 < h₁ (G₂.symm y) ↔ 0 < h₁ y) ∧ (h₁ (G₂.symm y) = 0 ↔ h₁ y = 0) := fun y => by
    have h' := hG₂ (G₂.symm y)
    rw [show Gm (Gp (G₂.symm y)) = y from G₂.apply_symm_apply y] at h'
    exact ⟨h'.1.symm, h'.2.symm⟩
  set S₂ := S₁.map hh₁.contMDiff hh₁ G₂.symm hG₂'
  have hS₂ : ∀ i y, S₂.core i y = S.core i (G₁.symm (Gm (Gp y))) := fun i y => rfl
  have hfree : ∀ y ∈ Zp ∪ Zm, y ∉ S₂.sheet ∧ ∀ i, h₁ y = 0 → S₂.core i y < 0 := fun y hy => by
    refine ⟨fun hys => ?_, fun i h0 => not_le.1 fun hk => hcaps y hy (.inr ?_)⟩
    · rw [Scaffold.sheet_map] at hys
      obtain ⟨z, hz, rfl⟩ := hys
      exact hcaps _ hy (.inl (by
        rwa [show Gm (Gp (G₂.symm z)) = z from G₂.apply_symm_apply z]))
    · exact mem_iUnion.2 ⟨i, (hG₂ y).2.2 h0, hS₂ i y ▸ hk⟩
  -- the fingers out of the handle
  have hmouth : ∀ i, ∃ y, 0 ≤ S₂.core i y ∧ h₁ y = 0 := fun i => by
    obtain ⟨f⟩ := S₂.mouth i
    exact ⟨_, (f.symm ⟨0, mem_closedBall_self zero_le_one⟩).2.2,
      (f.symm ⟨0, mem_closedBall_self zero_le_one⟩).2.1⟩
  choose y hy using hmouth
  obtain ⟨G₃, hG₃, hG₃fix, hG₃W⟩ := S₂.exists_squeeze_fingers
    (U := (Zp ∪ Zm)ᶜ) ((hZc.1.union hZc.2).isClosed.isOpen_compl)
    (fun i z hz hzZ => by
      have h0 : h₁ z = 0 := hzZ.elim
        (fun ⟨p, hp, hpz⟩ => hpz ▸ (hc.eq_zero_iff_chart p (hsrc hp).1).2 hp.1)
        fun ⟨p, hp, hpz⟩ => hpz ▸ (hc'.eq_zero_iff_chart p (hsrc hp).2).2 hp.1
      exact ((hfree z hzZ).2 i h0).not_ge hz.1)
    y hy (fun _ => Hᶜ) fun i => hc.isClosed_image_handleRegion.isOpen_compl.mem_nhds fun hH =>
      ((hfree _ (hHZ _ hH (hy i).2.ge)).2 i (hy i).2).not_ge (hy i).1
  suffices key : (∀ i, ∀ z ∈ H, (S₂.map hh₁.contMDiff hh₁ G₃ hG₃).core i z < 0) ∧
      Disjoint (S₂.map hh₁.contMDiff hh₁ G₃ hG₃).sheet H by
    obtain ⟨S', hS'⟩ : ∃ S' : Scaffold h, ∀ i, ∃ j,
        S'.core i = (S₂.map hh₁.contMDiff hh₁ G₃ hG₃).core j := by
      by_cases hrim : BoundsDiscIn {x | h x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1)
      · exact exists_of_trivialCut _ hh hh₁ hb he hc hrim key.1 key.2
      · exact exists_of_handleCut _ hh hh₁ he hc hrim key.1 key.2
    exact ⟨S', G₁.trans (G₂.symm.trans G₃), fun i => (hS' i).imp fun j hj => hj.trans rfl⟩
  refine ⟨fun i z hz => not_le.1 fun hk => ?_, disjoint_left.2 fun z hzs hz => ?_⟩
  · have h0 : ¬ 0 < h₁ (G₃.symm z) := fun h' => by
      have := (hG₃ (G₃.symm z)).1.2 h'
      rw [G₃.apply_symm_apply] at this
      exact this.not_ge (hc.nonneg_and_nonpos_of_mem he hz).2
    exact hG₃W i ⟨G₃.symm z, ⟨hk, not_lt.1 h0⟩, G₃.apply_symm_apply z⟩ hz
  · have h0 : 0 ≤ h₁ z := hzs.1.1
    rw [Scaffold.sheet_map] at hzs
    obtain ⟨w, hw, rfl⟩ := hzs
    have hZw := hHZ _ hz h0
    have hwZ : G₃ w = w := G₃.injective (hG₃fix (G₃ w) (not_not.2 hZw))
    exact (hfree w (hwZ ▸ hZw)).1 hw

end Sutured.Scaffold

end Canon

end
