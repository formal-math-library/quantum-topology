import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Bordered
import Canon.Other.Proofs.Lemmas.Topology.Plane.ExteriorRetraction
import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation

/-!
# The characteristic of a bordered region of a sphere

A connected bordered region of the plane has characteristic two less the number of its border
circles: filling in the disc of an innermost circle adds one and removes the circle. So a proper
bordered region of a sphere has twice as many components as its characteristic plus the number of
its border circles.

## Main results

* `Canon.Sutured.IsBorderedRegion.hasCircleEuler`
-/

noncomputable section

open Set Metric Function Topology Filter Complex

namespace Canon.Sutured

open CircleMaps

section Image

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z} {S : Set Z}

/-- An embedding carries components of the preimage to components. -/
theorem image_connectedComponentIn_preimage (hf : IsEmbedding f) (hS : S ⊆ range f) {y : Y}
    (hy : f y ∈ S) : f '' connectedComponentIn (f ⁻¹' S) y = connectedComponentIn S (f y) := by
  refine ((isPreconnected_connectedComponentIn.image f
    hf.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hy))
      (image_subset_iff.2 (connectedComponentIn_subset _ _))).antisymm fun z hz => ?_
  obtain ⟨u, rfl⟩ := hS (connectedComponentIn_subset _ _ hz)
  refine mem_image_of_mem f ?_
  have hpre : IsPreconnected (f ⁻¹' connectedComponentIn S (f y)) := by
    rw [← hf.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset ((connectedComponentIn_subset _ _).trans hS)]
    exact isPreconnected_connectedComponentIn
  exact hpre.subset_connectedComponentIn (mem_connectedComponentIn hy)
    (preimage_mono (connectedComponentIn_subset _ _)) hz

/-- An embedding keeps the number of components of a subset of its range. -/
theorem ncard_components_preimage (hf : IsEmbedding f) (hS : S ⊆ range f) :
    (connectedComponentIn (f ⁻¹' S) '' (f ⁻¹' S)).ncard =
      (connectedComponentIn S '' S).ncard := by
  rw [← ncard_image_of_injective _ hf.injective.image_injective, image_image]
  congr 1
  ext c
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨f y, hy, (image_connectedComponentIn_preimage hf hS hy).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, rfl⟩ := hS hz
    exact ⟨y, hz, image_connectedComponentIn_preimage hf hS hz⟩

end Image

namespace IsBorderedRegion

variable {N : Type*} [TopologicalSpace N] [T2Space N] {L X B U : Set N} {x : N}

omit [T2Space N] in
/-- The chart at a point of the border may be taken in any neighbourhood. -/
theorem exists_chart_subset (h : IsBorderedRegion L X B) (hx : x ∈ B) (hU : IsOpen U)
    (hxU : x ∈ U) : ∃ (g : ℂ → N) (O : Set N), IsEmbedding g ∧ IsOpen O ∧ range g = L ∩ O ∧
      g 0 = x ∧ (∀ w, (g w ∈ X ↔ 0 ≤ w.im) ∧ (g w ∈ B ↔ w.im = 0)) ∧ O ⊆ U := by
  obtain ⟨g, O, hg, hO, hrange, hg0, hiff⟩ := h.chart x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hg.continuous) 0
    (show g 0 ∈ U from hg0.symm ▸ hxU)
  let σ : ℂ → ℂ := fun w => (ε / (1 + ‖w‖)) • w
  have hpos : ∀ w : ℂ, 0 < ε / (1 + ‖w‖) := fun w => div_pos hε (by positivity)
  have hσball : ∀ w, σ w ∈ ball (0 : ℂ) ε := fun w => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos w), div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  let τ : ℂ → ℂ := fun v => (ε - ‖v‖)⁻¹ • v
  have hτσ : ∀ w, τ (σ w) = w := fun w => by
    have h1 : (0 : ℝ) < 1 + ‖w‖ := by positivity
    simp only [τ, σ, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos w), smul_smul]
    rw [show (ε - ε / (1 + ‖w‖) * ‖w‖)⁻¹ * (ε / (1 + ‖w‖)) = 1 by field_simp; ring, one_smul]
  have hστ : ∀ v ∈ ball (0 : ℂ) ε, σ (τ v) = v := fun v hv => by
    rw [mem_ball_zero_iff] at hv
    have h1 : 0 < ε - ‖v‖ := sub_pos.2 hv
    simp only [τ, σ, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h1, smul_smul]
    rw [show ε / (1 + (ε - ‖v‖)⁻¹ * ‖v‖) * (ε - ‖v‖)⁻¹ = 1 by field_simp; ring, one_smul]
  have hσ : IsEmbedding σ := by
    have hσc : Continuous σ :=
      (continuous_const.div (continuous_const.add continuous_norm) fun w =>
        (by positivity : (0 : ℝ) < 1 + ‖w‖).ne').smul
        continuous_id
    have hτc : ContinuousOn τ (ball 0 ε) :=
      ((continuousOn_const.sub continuous_norm.continuousOn).inv₀ fun v hv =>
        (sub_pos.2 (mem_ball_zero_iff.1 hv)).ne').smul continuousOn_id
    let e : ℂ ≃ₜ ball (0 : ℂ) ε :=
      { toFun := fun w => ⟨σ w, hσball w⟩
        invFun := fun v => τ v
        left_inv := hτσ
        right_inv := fun v => Subtype.ext (hστ v v.2)
        continuous_toFun := hσc.subtype_mk _
        continuous_invFun := hτc.domRestrict }
    exact IsEmbedding.subtypeVal.comp e.isEmbedding
  obtain ⟨W, hW, hWb⟩ := hg.isInducing.isOpen_iff.1 (isOpen_ball : IsOpen (ball (0 : ℂ) ε))
  refine ⟨g ∘ σ, O ∩ W ∩ U, hg.comp hσ, (hO.inter hW).inter hU, ?_, ?_, fun w => ?_,
    inter_subset_right⟩
  · ext y
    constructor
    · rintro ⟨w, rfl⟩
      have hLO : g (σ w) ∈ L ∩ O := hrange ▸ mem_range_self _
      exact ⟨hLO.1, ⟨hLO.2, (hWb.symm ▸ hσball w : σ w ∈ g ⁻¹' W)⟩, hball (hσball w)⟩
    · rintro ⟨hyL, ⟨hyO, hyW⟩, -⟩
      obtain ⟨v, rfl⟩ : y ∈ range g := hrange ▸ ⟨hyL, hyO⟩
      exact ⟨τ v, congrArg g (hστ v (hWb ▸ hyW))⟩
  · simp [σ, hg0]
  · have him : (σ w).im = ε / (1 + ‖w‖) * w.im := Complex.smul_im _ _
    show (g (σ w) ∈ X ↔ _) ∧ (g (σ w) ∈ B ↔ _)
    rw [(hiff (σ w)).1, (hiff (σ w)).2, him]
    exact ⟨⟨fun h => nonneg_of_mul_nonneg_right h (hpos w), fun h => mul_nonneg (hpos w).le h⟩,
      by simp [(hpos w).ne']⟩

omit [T2Space N] in
/-- A bordered region is one in any open embedded part of the level that holds it. -/
theorem preimage (h : IsBorderedRegion L X B) {Y : Type*} [TopologicalSpace Y] {f : Y → N}
    (hf : IsEmbedding f) {W : Set N} (hW : IsOpen W) (hrange : range f = L ∩ W) (hXW : X ⊆ W) :
    IsBorderedRegion univ (f ⁻¹' X) (f ⁻¹' B) where
  isCompact := by
    rw [hf.isInducing.isCompact_iff, image_preimage_eq_of_subset
      (hrange ▸ subset_inter h.subset hXW)]
    exact h.isCompact
  subset := subset_univ _
  border_subset := preimage_mono h.border_subset
  eventually_mem := fun y hy => by
    rw [nhdsWithin_univ]
    exact (tendsto_nhdsWithin_iff.2 ⟨hf.continuous.tendsto y, Eventually.of_forall fun u =>
      (hrange ▸ mem_range_self u : f u ∈ L ∩ W).1⟩).eventually (h.eventually_mem _ hy)
  chart := fun y hy => by
    obtain ⟨g, O, hg, hO, hgr, hg0, hiff, hOW⟩ :=
      h.exists_chart_subset hy hW (hXW (h.border_subset hy))
    choose k hk using fun w : ℂ => (hrange.symm ▸ ⟨(hgr ▸ mem_range_self w : g w ∈ L ∩ O).1,
      hOW (hgr ▸ mem_range_self w : g w ∈ L ∩ O).2⟩ : g w ∈ range f)
    have hfk : f ∘ k = g := funext hk
    refine ⟨k, f ⁻¹' O, .of_comp (hf.isInducing.continuous_iff.2 (hfk ▸ hg.continuous))
      hf.continuous (hfk ▸ hg), hO.preimage hf.continuous, ?_, hf.injective ((hk 0).trans hg0),
      fun w => ?_⟩
    · rw [univ_inter]
      ext u
      constructor
      · rintro ⟨w, rfl⟩
        show f (k w) ∈ O
        rw [hk]
        exact (hgr ▸ mem_range_self w : g w ∈ L ∩ O).2
      · intro hu
        obtain ⟨w, hw⟩ : f u ∈ range g :=
          hgr.symm ▸ ⟨(hrange ▸ mem_range_self u : f u ∈ L ∩ W).1, hu⟩
        exact ⟨w, hf.injective ((hk w).trans hw)⟩
    · show (f (k w) ∈ X ↔ _) ∧ (f (k w) ∈ B ↔ _)
      rw [hk]
      exact hiff w

/-- A component, when there are finitely many, is a bordered region. -/
theorem component (h : IsBorderedRegion L X B) (hfin : (connectedComponentIn X '' X).Finite)
    {K : Set N} (hK : K ∈ connectedComponentIn X '' X) : IsBorderedRegion L K (B ∩ K) := by
  obtain ⟨a, ha, rfl⟩ := hK
  set K := connectedComponentIn X a
  have hclosed : ∀ C ∈ connectedComponentIn X '' X, IsClosed C := by
    rintro _ ⟨b, hb, rfl⟩
    exact isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hb))
      (h.isCompact.isClosed.closure_subset_iff.2 (connectedComponentIn_subset _ _)))
  -- the other components make a closed set
  set R := ⋃₀ (connectedComponentIn X '' X \ {K})
  have hRc : IsClosed R := by
    rw [show R = ⋃ C ∈ connectedComponentIn X '' X \ {K}, C from sUnion_eq_biUnion]
    exact (hfin.subset sdiff_subset).isClosed_biUnion fun C hC => hclosed C hC.1
  have hKR : ∀ y ∈ K, y ∉ R := fun y hy ⟨C, ⟨⟨b, hb, hCb⟩, hne⟩, hyC⟩ => hne (by
    subst hCb
    exact (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hy).symm)
  have hXK : ∀ y ∈ X, y ∉ R → y ∈ K := fun y hy hyR => by
    by_contra hyK
    exact hyR ⟨_, ⟨mem_image_of_mem _ hy, fun e => hyK (e ▸ mem_connectedComponentIn hy)⟩,
      mem_connectedComponentIn hy⟩
  refine ⟨h.isCompact.of_isClosed_subset (hclosed K (mem_image_of_mem _ ha))
    (connectedComponentIn_subset _ _), (connectedComponentIn_subset _ _).trans h.subset,
    inter_subset_right, fun y hy => ?_, fun y hy => ?_⟩
  · filter_upwards [h.eventually_mem y ⟨connectedComponentIn_subset _ _ hy.1,
      fun hb => hy.2 ⟨hb, hy.1⟩⟩, mem_nhdsWithin_of_mem_nhds (hRc.isOpen_compl.mem_nhds
      (hKR y hy.1))] with u hu hu'
    exact hXK u hu hu'
  · obtain ⟨g, O, hg, hO, hgr, hg0, hiff, hOR⟩ :=
      h.exists_chart_subset hy.1 hRc.isOpen_compl (hKR y hy.2)
    refine ⟨g, O, hg, hO, hgr, hg0, fun w => ?_⟩
    have hwR : g w ∉ R := hOR (hgr ▸ mem_range_self w : g w ∈ L ∩ O).2
    have hiffK : g w ∈ K ↔ g w ∈ X :=
      ⟨fun hw => connectedComponentIn_subset _ _ hw, fun hw => hXK _ hw hwR⟩
    refine ⟨hiffK.trans (hiff w).1, ?_⟩
    rw [← (hiff w).2]
    exact ⟨fun hw => hw.1, fun hw => ⟨hw, hiffK.2 (h.border_subset hw)⟩⟩

end IsBorderedRegion

/-- A continuous injective image of a compact set has its characteristic. -/
theorem hasCircleEuler_image {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {f : Y → Z} {s : Set Y} (hs : IsCompact s) (hc : ContinuousOn f s) (hi : InjOn f s) {χ : ℤ}
    (h : HasCircleEuler s χ) : HasCircleEuler (f '' s) χ :=
  have := isCompact_iff_compactSpace.1 hs
  h.of_homeomorph (Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn f s hi)
    (hc.domRestrict.subtype_mk _))

/-- An embedded circle has characteristic zero. -/
theorem hasCircleEuler_range_circle {Z : Type} [TopologicalSpace Z] [T2Space Z] {γ : Circle → Z}
    (hc : Continuous γ) (hi : Injective γ) : HasCircleEuler (range γ) 0 :=
  hasCircleEuler_circle.of_homeomorph (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph

namespace IsBorderedRegion

/-- A connected bordered region of the plane has characteristic two less the number of its border
circles. -/
theorem hasCircleEuler_plane {K B : Set ℂ} (h : IsBorderedRegion univ K B) (hK : IsConnected K) :
    HasCircleEuler K (2 - ((connectedComponentIn B '' B).ncard : ℤ)) := by
  induction hn : (connectedComponentIn B '' B).ncard using Nat.strong_induction_on generalizing K B
    with | _ n ih => ?_
  have hne : K ≠ univ := fun e => noncompact_univ ℂ (e ▸ h.isCompact)
  obtain ⟨b₁, -, hb₁⟩ :=
    h.inter_border_nonempty isPreconnected_univ hne hK.nonempty.some_mem
  have hcirc : ∀ C ∈ connectedComponentIn B '' B, ∃ F : ℂ → ℂ,
      ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧ F '' sphere 0 1 = C ∧
        IsOpen (F '' ball 0 1) ∧ Bornology.IsBounded (F '' ball 0 1) ∧
        IsPreconnected (F '' ball 0 1)ᶜ ∧ frontier (F '' ball 0 1) = C := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨γ, hγi, hγ⟩ := h.exists_circle hb
    rw [← hγ]
    exact exists_jordan_disc γ.continuous hγi
  choose! F hFc hFi hFS hFo hFb hFcc hFfr using hcirc
  -- an innermost circle
  obtain ⟨c, hc, hmin⟩ := h.finite_border.exists_minimalFor (fun C => F C '' closedBall 0 1) _
    ⟨_, mem_image_of_mem _ hb₁⟩
  set D := F c '' ball 0 1
  set Dc := F c '' closedBall 0 1
  have hDcl : Dc = D ∪ c := by rw [← hFS c hc, ← image_union, ball_union_sphere]
  have hDcc : IsCompact Dc := (isCompact_closedBall _ _).image_of_continuousOn (hFc c hc)
  have hDc : Disjoint D c := disjoint_left.2 fun y hy hyc => by
    rw [← hFfr c hc, (hFo c hc).frontier_eq] at hyc
    exact hyc.2 hy
  have hsides : ∀ s : Set ℂ, IsPreconnected s → Disjoint s c → (s ∩ D).Nonempty → s ⊆ D :=
    fun s hs hsc hne => hs.subset_left_of_subset_union (hFo c hc) hDcc.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (hDcl ▸ subset_union_left)) (fun y hy => by
        by_cases hyd : y ∈ Dc
        · rw [hDcl] at hyd
          exact Or.inl (hyd.resolve_right (disjoint_left.1 hsc hy))
        · exact Or.inr hyd) hne
  have hcB : c ⊆ B := by
    obtain ⟨b, -, rfl⟩ := hc
    exact connectedComponentIn_subset _ _
  have hcomp : ∀ b ∈ c, connectedComponentIn B b = c := fun b hb => by
    obtain ⟨b', -, rfl⟩ := hc
    exact (connectedComponentIn_eq hb).symm
  have hDB : Disjoint D B := disjoint_left.2 fun y hyD hyB => by
    set c' := connectedComponentIn B y
    have hc' : c' ∈ connectedComponentIn B '' B := mem_image_of_mem _ hyB
    have hcc : Disjoint c' c := disjoint_left.2 fun u hu hu' => by
      refine disjoint_left.1 hDc hyD ?_
      rw [← hcomp u hu', ← connectedComponentIn_eq hu]
      exact mem_connectedComponentIn hyB
    have hsub : c' ⊆ D :=
      hsides c' isPreconnected_connectedComponentIn hcc ⟨y, mem_connectedComponentIn hyB, hyD⟩
    have hcl : F c' '' closedBall 0 1 ⊆ D := by
      have hcl' := closure_subset_of_frontier_subset (hFb c hc) (hFcc c hc) (hFo c' hc')
        (hFb c' hc')
        ((hFfr c' hc').trans_subset hsub)
      rw [closure_eq_self_union_frontier, hFfr c' hc'] at hcl'
      rw [← ball_union_sphere, image_union, hFS c' hc']
      exact hcl'
    have hle : Dc ⊆ F c' '' closedBall 0 1 :=
      hmin hc' (hcl.trans (image_mono ball_subset_closedBall : D ⊆ Dc))
    obtain ⟨u, hu⟩ : c.Nonempty := ⟨F c 1, (hFS c hc).subset (mem_image_of_mem _ (by simp))⟩
    exact disjoint_left.1 hDc (hcl (hle (hDcl ▸ Or.inr hu))) hu
  have hKo : IsOpen (K \ B) := isOpen_iff_mem_nhds.2 fun y hy => by
    have he := h.eventually_mem y hy
    rw [nhdsWithin_univ] at he
    exact inter_mem he (h.isClosed_border.isOpen_compl.mem_nhds hy.2)
  have hDK : D ⊆ K \ B ∨ Disjoint D K := by
    rcases (D ∩ K).eq_empty_or_nonempty with he | ⟨y, hyD, hyK⟩
    · exact Or.inr (disjoint_iff_inter_eq_empty.2 he)
    · exact Or.inl (((convex_ball (0 : ℂ) 1).isPreconnected.image _
        ((hFc c hc).mono ball_subset_closedBall)).subset_left_of_subset_union hKo
        h.isCompact.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left sdiff_subset)
        (fun u hu => (em (u ∈ K)).imp (fun huK => ⟨huK, disjoint_left.1 hDB hu⟩) id)
        ⟨y, hyD, hyK, disjoint_left.1 hDB hyD⟩)
  -- at a point of the circle
  have hlocal : ∀ b ∈ c, ∃ O : Set ℂ, IsOpen O ∧ b ∈ O ∧
      ((D ⊆ K → O ∩ K ⊆ Dc) ∧ (Disjoint D K → O ⊆ K ∪ Dc)) := fun b hb => by
    obtain ⟨g, O, hg, hO, hgr, hg0, hiff⟩ := h.chart b (hcB hb)
    rw [univ_inter] at hgr
    have hbO : b ∈ O := hgr ▸ hg0 ▸ mem_range_self 0
    obtain ⟨_, huO, huD⟩ := mem_closure_iff.1
      (frontier_subset_closure (hFfr c hc ▸ hb : b ∈ frontier D)) O hO hbO
    obtain ⟨w₀, rfl⟩ := hgr.symm ▸ huO
    have hline : ∀ w, w.im = 0 → g w ∈ c := fun w hw => by
      rw [← hcomp b hb]
      refine ((convex_hyperplane Complex.imLm.isLinear 0).isPreconnected.image g
        hg.continuous.continuousOn).subset_connectedComponentIn ⟨0, by simp, hg0⟩ ?_
        (mem_image_of_mem g hw)
      rintro _ ⟨v, hv, rfl⟩
      exact (hiff v).2.2 hv
    have hhalf : ∀ s : Set ℂ, IsPreconnected s → (∀ w ∈ s, w.im ≠ 0) → w₀ ∈ s → g '' s ⊆ D :=
      fun s hs hs0 hw₀ => hsides _ (hs.image g hg.continuous.continuousOn)
        (disjoint_left.2 fun _ ⟨w, hw, he⟩ hwc => hs0 w hw ((hiff w).2.1 (he ▸ hcB hwc)))
        ⟨g w₀, mem_image_of_mem g hw₀, huD⟩
    refine ⟨O, hO, hbO, fun hsub => ?_, fun hdis => ?_⟩
    · have hw₀ : 0 < w₀.im := ((hiff w₀).1.1 (hsub huD)).lt_of_ne' fun e =>
        disjoint_left.1 hDB huD ((hiff w₀).2.2 e)
      rintro _ ⟨hyO, hyK⟩
      obtain ⟨w, rfl⟩ := hgr.symm ▸ hyO
      rw [hDcl]
      rcases ((hiff w).1.1 hyK).eq_or_lt with hw | hw
      · exact Or.inr (hline w hw.symm)
      · exact Or.inl (hhalf {v | 0 < v.im} (convex_halfSpace_im_gt 0).isPreconnected
          (fun v hv => hv.ne') hw₀ (mem_image_of_mem g hw))
    · have hw₀ : w₀.im < 0 := not_le.1 fun e => disjoint_left.1 hdis huD ((hiff w₀).1.2 e)
      intro y hy
      obtain ⟨w, rfl⟩ := hgr.symm ▸ hy
      rcases le_or_gt 0 w.im with hw | hw
      · exact Or.inl ((hiff w).1.2 hw)
      · refine Or.inr ?_
        rw [hDcl]
        exact Or.inl (hhalf {v | v.im < 0} (convex_halfSpace_im_lt 0).isPreconnected
          (fun v hv => hv.ne) hw₀ (mem_image_of_mem g hw))
  have hχD : HasCircleEuler Dc 1 := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    exact hasCircleEuler_image (isCompact_closedBall _ _) (hFc c hc) (hFi c hc)
      hasCircleEuler_of_contractibleSpace
  obtain ⟨u₀, hu₀⟩ : c.Nonempty :=
    ⟨F c 1, (hFS c hc).subset (mem_image_of_mem _ (by simp))⟩
  rcases hDK with hDK | hdis
  · -- the region is the disc
    have hDcK : Dc ⊆ K :=
      hDcl ▸ union_subset (fun y hy => (hDK hy).1) (hcB.trans h.border_subset)
    have hKeq : K = Dc := by
      refine Subset.antisymm (fun y hy => by_contra fun hyD => ?_) hDcK
      choose! O hOo hbO hO using hlocal
      obtain ⟨v, hvK, hvu, hvD⟩ := hK.isPreconnected (D ∪ ⋃ b ∈ c, O b) Dcᶜ
        ((hFo c hc).union (isOpen_biUnion hOo)) hDcc.isClosed.isOpen_compl (fun v _ => by
          by_cases hv : v ∈ Dc
          · rw [hDcl] at hv
            exact Or.inl (hv.imp id fun hv => mem_biUnion hv (hbO v hv))
          · exact Or.inr hv)
        ⟨u₀, h.border_subset (hcB hu₀), Or.inr (mem_biUnion hu₀ (hbO _ hu₀))⟩ ⟨y, hy, hyD⟩
      rcases hvu with hv | hv
      · exact hvD (hDcl ▸ Or.inl hv)
      · obtain ⟨b, hb, hvb⟩ := mem_iUnion₂.1 hv
        exact hvD ((hO b hb).1 (fun y hy => (hDK hy).1) ⟨hvb, hvK⟩)
    have hBc : B ⊆ c := fun y hy => by
      have : y ∈ D ∪ c := hDcl ▸ hKeq ▸ h.border_subset hy
      exact this.resolve_left fun hyD => disjoint_left.1 hDB hyD hy
    have hone : connectedComponentIn B '' B = {c} := eq_singleton_iff_unique_mem.2
      ⟨hc, by rintro _ ⟨y, hy, rfl⟩; exact hcomp y (hBc hy)⟩
    rw [← hn, hone, ncard_singleton]
    exact hKeq ▸ hχD
  · -- fill the hole
    have hKDc : K ∩ Dc = c := by
      refine Subset.antisymm (fun y hy => ?_) fun y hy =>
        ⟨h.border_subset (hcB hy), hDcl ▸ Or.inr hy⟩
      have : y ∈ D ∪ c := hDcl ▸ hy.2
      exact this.resolve_left fun hyD => disjoint_left.1 hdis hyD hy.1
    have hout : ∀ y ∈ B \ c, y ∉ Dc := fun y hy hyD => by
      have : y ∈ D ∪ c := hDcl ▸ hyD
      exact this.elim (fun hyD => disjoint_left.1 hDB hyD hy.1) hy.2
    have h' : IsBorderedRegion univ (K ∪ Dc) (B \ c) := by
      refine ⟨h.isCompact.union hDcc, subset_univ _,
        fun y hy => Or.inl (h.border_subset hy.1), fun y hy => ?_, fun y hy => ?_⟩
      · rw [nhdsWithin_univ]
        by_cases hyc : y ∈ c
        · obtain ⟨O, hO, hyO, -, hOK⟩ := hlocal y hyc
          exact mem_of_superset (hO.mem_nhds hyO) (hOK hdis)
        · by_cases hyD : y ∈ D
          · exact mem_of_superset ((hFo c hc).mem_nhds hyD)
              fun u hu => Or.inr (hDcl ▸ Or.inl hu)
          · refine mem_of_superset (hKo.mem_nhds ⟨hy.1.resolve_right fun hyDc => ?_,
              fun hyB => hy.2 ⟨hyB, hyc⟩⟩) fun u hu => Or.inl hu.1
            exact (hDcl ▸ hyDc : y ∈ D ∪ c).elim hyD hyc
      · obtain ⟨g, O, hg, hO, hgr, hg0, hiff, hOD⟩ :=
          h.exists_chart_subset hy.1 hDcc.isClosed.isOpen_compl (hout y hy)
        refine ⟨g, O, hg, hO, hgr, hg0, fun w => ?_⟩
        have hw : g w ∉ Dc := hOD (hgr ▸ mem_range_self w : g w ∈ univ ∩ O).2
        rw [← (hiff w).1, ← (hiff w).2]
        exact ⟨⟨fun h' => h'.resolve_right hw, Or.inl⟩,
          ⟨And.left, fun h' => ⟨h', fun hwc => hw (hDcl ▸ Or.inr hwc)⟩⟩⟩
    have hcompD : ∀ y ∈ B \ c, connectedComponentIn (B \ c) y = connectedComponentIn B y :=
      fun y hy => (connectedComponentIn_mono y sdiff_subset).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hy.1) fun u hu => ⟨connectedComponentIn_subset _ _ hu,
            fun huc => hy.2 (by
              rw [← hcomp u huc, ← connectedComponentIn_eq hu]
              exact mem_connectedComponentIn hy.1)⟩)
    have hB' : connectedComponentIn (B \ c) '' (B \ c) =
        (connectedComponentIn B '' B) \ {c} := by
      ext C
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hcompD y hy]
        exact ⟨mem_image_of_mem _ hy.1, fun e => hy.2 (mem_singleton_iff.1 e ▸
          mem_connectedComponentIn hy.1)⟩
      · rintro ⟨⟨y, hy, rfl⟩, hne⟩
        have hyc : y ∉ c := fun hyc => hne (hcomp y hyc)
        exact ⟨y, ⟨hy, hyc⟩, hcompD y ⟨hy, hyc⟩⟩
    have hcard : (connectedComponentIn (B \ c) '' (B \ c)).ncard + 1 = n := by
      rw [hB', ncard_sdiff_singleton_add_one hc h.finite_border, hn]
    have hu := ih _ (by omega) h' ⟨⟨u₀, Or.inl (h.border_subset (hcB hu₀))⟩,
      hK.isPreconnected.union u₀ (h.border_subset (hcB hu₀)) (hDcl ▸ Or.inr hu₀)
        ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (hFc c hc))⟩ rfl
    have hcχ : HasCircleEuler (K ∩ Dc : Set ℂ) 0 := by
      obtain ⟨b, hb, hbc⟩ := hc
      obtain ⟨γ, hγi, hγ⟩ := h.exists_circle hb
      rw [hKDc, ← hbc, ← hγ]
      exact hasCircleEuler_range_circle γ.continuous hγi
    obtain ⟨a, -, -, ha, -, -⟩ :=
      exists_of_union h.isCompact.isClosed hDcc.isClosed hcχ (.inl ⟨_, hu⟩)
    obtain ⟨r, hrc, hrm, hrf⟩ := exists_retraction_compl_disc (hFc c hc) (hFi c hc) (hFo c hc)
    rw [hFS c hc] at hrm hrf
    have hKout : K ⊆ Dᶜ := fun y hy hyD => disjoint_left.1 hdis hyD hy
    have hsurj := surjective_classesPullback_of_leftInverse
      (i := (⟨inclusion inter_subset_left, continuous_inclusion _⟩ : C((K ∩ Dc : Set ℂ), K)))
      (r := ⟨fun y => ⟨r y, hKDc.symm.subset (hrm (hKout y.2))⟩,
        (hrc.comp_continuous continuous_subtype_val fun y => hKout y.2).subtype_mk _⟩)
      fun y => Subtype.ext (hrf y (hKDc.subset y.2))
    have he := hu.eq
      (HasCircleEuler.union_of_surjective h.isCompact.isClosed hDcc.isClosed hcχ hsurj ha hχD)
    obtain rfl : a = 2 - (n : ℤ) := by omega
    exact ha

variable {N : Type} [TopologicalSpace N] [T2Space N] {L X B : Set N}

omit [T2Space N] in
/-- A sphere without one of its points is a plane. -/
theorem exists_isEmbedding_plane (hL : Nonempty (L ≃ₜ Sphere2)) {v : N} (hv : v ∈ L) :
    ∃ ψ : ℂ → N, IsEmbedding ψ ∧ range ψ = L ∩ {v}ᶜ := by
  obtain ⟨e⟩ := hL
  set χ := Sphere2.complexChart (e ⟨v, hv⟩)
  have hs : χ.symm.source = univ := by rw [χ.symm_source, Sphere2.complexChart_target]
  let ψ : ℂ → N := fun w => (e.symm (χ.symm w) : N)
  have hψ : IsEmbedding ψ := IsEmbedding.subtypeVal.comp
    (e.symm.isEmbedding.comp (χ.symm.isOpenEmbedding hs).isEmbedding)
  have hrange : range ψ = L ∩ {v}ᶜ := by
    have hr : range χ.symm = {e ⟨v, hv⟩}ᶜ := by
      rw [← image_univ, ← hs, χ.symm.image_source_eq_target, χ.symm_target,
        Sphere2.complexChart_source]
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨(e.symm _).2, fun he => hr.subset (mem_range_self w) (mem_singleton_iff.2
        (e.symm.injective ((Subtype.ext (mem_singleton_iff.1 he) :
          e.symm (χ.symm w) = ⟨v, hv⟩).trans (e.symm_apply_apply _).symm)))⟩
    · rintro ⟨hy, hyv⟩
      obtain ⟨w, hw⟩ : e ⟨y, hy⟩ ∈ range χ.symm :=
        hr.symm.subset fun h' => hyv (congrArg Subtype.val (e.injective h'))
      exact ⟨w, show (e.symm (χ.symm w) : N) = y by rw [hw, e.symm_apply_apply]⟩
  exact ⟨ψ, hψ, hrange⟩

/-- A connected bordered region that misses a point of a sphere has characteristic two less the
number of its border circles. -/
theorem hasCircleEuler_of_isConnected (h : IsBorderedRegion L X B) (hL : Nonempty (L ≃ₜ Sphere2))
    (hne : X ≠ L) (hX : IsConnected X) :
    HasCircleEuler X (2 - ((connectedComponentIn B '' B).ncard : ℤ)) := by
  obtain ⟨v, hv, hvX⟩ := not_subset.1 fun hsub => hne (h.subset.antisymm hsub)
  obtain ⟨ψ, hψ, hrange⟩ := exists_isEmbedding_plane hL hv
  have hXr : X ⊆ range ψ := hrange ▸ fun y hy => ⟨h.subset hy, fun hyv => hvX (hyv ▸ hy)⟩
  have h' := h.preimage hψ isOpen_compl_singleton hrange (hXr.trans hrange.subset |>.trans
    inter_subset_right)
  have hX' : IsConnected (ψ ⁻¹' X) := by
    refine ⟨(hX.nonempty.mono subset_rfl).elim fun y hy => ?_, ?_⟩
    · obtain ⟨w, rfl⟩ := hXr hy
      exact ⟨w, hy⟩
    · rw [← hψ.isInducing.isPreconnected_image, image_preimage_eq_of_subset hXr]
      exact hX.isPreconnected
  have hχ := h'.hasCircleEuler_plane hX'
  rw [ncard_components_preimage hψ (h.border_subset.trans hXr)] at hχ
  exact hχ.of_homeomorph ((hψ.homeomorphImage _).trans
    (Homeomorph.setCongr (image_preimage_eq_of_subset hXr)))

/-- A proper bordered region of a sphere has characteristic twice the number of its components
less the number of its border circles. -/
theorem hasCircleEuler (h : IsBorderedRegion L X B) (hL : Nonempty (L ≃ₜ Sphere2))
    (hne : X ≠ L) :
    HasCircleEuler X (2 * ((connectedComponentIn X '' X).ncard : ℤ) -
      (connectedComponentIn B '' B).ncard) := by
  classical
  obtain ⟨e⟩ := hL
  have hLc : IsPreconnected L := by
    have := isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
    rwa [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe] at this
  have hfin := h.finite_components hLc hne
  have hB := h.finite_border
  set S := hfin.toFinset
  set T := hB.toFinset
  -- each circle in its component
  let owner : Set N → Set N := fun C => ⋃ b ∈ C, connectedComponentIn X b
  have howner : ∀ C ∈ T, ∀ b ∈ C, owner C = connectedComponentIn X b := fun C hC b hb => by
    obtain ⟨b₀, hb₀, rfl⟩ := hB.mem_toFinset.1 hC
    have hsub : connectedComponentIn B b₀ ⊆ connectedComponentIn X b₀ :=
      connectedComponentIn_mono _ h.border_subset
    refine Subset.antisymm (iUnion₂_subset fun u hu => ?_) (subset_biUnion_of_mem (u := fun u =>
      connectedComponentIn X u) hb)
    rw [← connectedComponentIn_eq (hsub hu), connectedComponentIn_eq (hsub hb)]
  have hcompK : ∀ K ∈ S, ∀ b ∈ B ∩ K,
      connectedComponentIn (B ∩ K) b = connectedComponentIn B b := fun K hK b hb => by
    obtain ⟨a, -, rfl⟩ := hfin.mem_toFinset.1 hK
    refine (connectedComponentIn_mono b inter_subset_left).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hb.1) fun u hu => ⟨connectedComponentIn_subset _ _ hu, ?_⟩)
    rw [connectedComponentIn_eq hb.2]
    exact connectedComponentIn_mono _ h.border_subset hu
  have hcount : ∀ K ∈ S, (connectedComponentIn (B ∩ K) '' (B ∩ K)).ncard =
      (T.filter fun C => owner C = K).card := fun K hK => by
    rw [← ncard_coe_finset]
    congr 1
    ext C
    obtain ⟨a, ha, hKa⟩ := hfin.mem_toFinset.1 hK
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [hcompK K hK b hb]
      have hT : connectedComponentIn B b ∈ T := hB.mem_toFinset.2 (mem_image_of_mem _ hb.1)
      refine Finset.mem_filter.2 ⟨hT, ?_⟩
      rw [howner _ hT b (mem_connectedComponentIn hb.1), ← hKa]
      exact (connectedComponentIn_eq (hKa ▸ hb.2)).symm
    · intro hC
      obtain ⟨hT, hown⟩ := Finset.mem_filter.1 hC
      obtain ⟨b, hb, rfl⟩ := hB.mem_toFinset.1 hT
      rw [howner _ hT b (mem_connectedComponentIn hb)] at hown
      have hbK : b ∈ B ∩ K := ⟨hb, hown ▸ mem_connectedComponentIn (h.border_subset hb)⟩
      exact ⟨b, hbK, hcompK K hK b hbK⟩
  have hmaps : ∀ C ∈ T, owner C ∈ S := fun C hC => by
    obtain ⟨b, hb, rfl⟩ := hB.mem_toFinset.1 hC
    rw [howner _ hC b (mem_connectedComponentIn hb)]
    exact hfin.mem_toFinset.2 (mem_image_of_mem _ (h.border_subset hb))
  -- the components on the round sphere
  let ψ : Sphere2 → N := fun w => (e.symm w : N)
  have hψ : IsEmbedding ψ := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hrange : range ψ = L := by
    show range (Subtype.val ∘ e.symm) = L
    rw [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hKsub : ∀ K ∈ S, K ⊆ X := fun K hK => by
    obtain ⟨a, -, rfl⟩ := hfin.mem_toFinset.1 hK
    exact connectedComponentIn_subset _ _
  have hK : ∀ K ∈ S, HasCircleEuler (ψ ⁻¹' K)
      (2 - ((T.filter fun C => owner C = K).card : ℤ)) := fun K hK => by
    have hKX := hfin.mem_toFinset.1 hK
    have hKne : K ≠ L := fun he => hne (h.subset.antisymm (he ▸ hKsub K hK))
    have hKc : IsConnected K := by
      obtain ⟨a, ha, rfl⟩ := hKX
      exact isConnected_connectedComponentIn_iff.2 ha
    rw [← hcount K hK]
    refine ((h.component hfin hKX).hasCircleEuler_of_isConnected ⟨e⟩ hKne hKc).of_homeomorph
      (Homeomorph.trans ?_ (hψ.homeomorphImage (ψ ⁻¹' K)).symm)
    exact Homeomorph.setCongr (image_preimage_eq_of_subset
      (hrange.symm ▸ (hKsub K hK).trans h.subset)).symm
  have hclosed : ∀ K ∈ S, IsClosed (ψ ⁻¹' K) := fun K hK =>
    ((h.component hfin (hfin.mem_toFinset.1 hK)).isCompact.isClosed).preimage hψ.continuous
  have hdis : (S : Set (Set N)).PairwiseDisjoint fun K => ψ ⁻¹' K := fun K hK K' hK' hne' => by
    refine (disjoint_left.2 fun y hy hy' => hne' ?_).preimage ψ
    obtain ⟨a, -, rfl⟩ := hfin.mem_toFinset.1 hK
    obtain ⟨a', -, rfl⟩ := hfin.mem_toFinset.1 hK'
    exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm
  have hu := HasCircleEuler.iUnion S (fun K => ψ ⁻¹' K) hclosed hdis _ hK
  have hU : ψ '' (⋃ K ∈ S, ψ ⁻¹' K) = X := by
    rw [← preimage_iUnion₂, image_preimage_eq_inter_range, hrange]
    refine Subset.antisymm (fun y hy => ?_) fun y hy =>
      ⟨mem_biUnion (hfin.mem_toFinset.2 (mem_image_of_mem _ hy)) (mem_connectedComponentIn hy),
        h.subset hy⟩
    obtain ⟨K, hK', hyK⟩ := mem_iUnion₂.1 hy.1
    exact hKsub K hK' hyK
  have := hu.of_homeomorph ((hψ.homeomorphImage _).trans (Homeomorph.setCongr hU))
  convert this using 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise hmaps, ncard_eq_toFinset_card _ hfin,
    ncard_eq_toFinset_card _ hB]
  simp [S, T, mul_comm]

end IsBorderedRegion

end Canon.Sutured

end
