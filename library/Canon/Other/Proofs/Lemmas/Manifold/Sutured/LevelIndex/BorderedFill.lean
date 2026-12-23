import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.BorderedEuler
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Analysis.Complex.Tietze

/-!
# Filling a bordered region

A connected region of the plane lies inside or outside the disc of each circle of its border. So
inside the outermost circle it is filled up by the discs of the others, and a map that caps off the
other circles caps off the outermost. On a sphere every circle is outermost from a point just
beyond it.

## Main results

* `Canon.Sutured.IsBorderedRegion.exists_disc_of_caps`,
  `Canon.Sutured.IsBorderedRegion.exists_disc_of_caps_map`
-/

noncomputable section

open Set Metric Function Topology Filter Bornology

namespace Canon.Sutured

open Chartwise

/-- A map of a closed part of the plane into the disc extends to the plane. -/
theorem exists_extension_mem_closedBall {s : Set ℂ} (hs : IsClosed s) {w : ℂ → ℂ}
    (hw : ContinuousOn w s) (hm : MapsTo w s (closedBall 0 1)) :
    ∃ e : ℂ → ℂ, Continuous e ∧ (∀ z, e z ∈ closedBall (0 : ℂ) 1) ∧ EqOn e w s := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hs ⟨s.domRestrict w, hw.domRestrict⟩
  refine ⟨fun z => discRetraction (g z), continuous_discRetraction.comp g.continuous,
    fun z => discRetraction_mem _, fun z hz => ?_⟩
  have he : g z = w z := congrArg (fun u : C(s, ℂ) => u ⟨z, hz⟩) hg
  show discRetraction (g z) = w z
  rw [he, discRetraction_of_mem (hm hz)]

namespace IsBorderedRegion

variable {K B C D : Set ℂ}

/-- A connected region of the plane lies in the closed disc of a circle of its border, or off the
open disc, and then it fills a neighbourhood of the circle with the disc. -/
theorem subset_closure_or_disjoint (h : IsBorderedRegion univ K B) (hK : IsPreconnected K)
    (hC : C ∈ connectedComponentIn B '' B) (hD : IsOpen D) (hfr : frontier D = C) :
    K ⊆ closure D ∨ Disjoint K D ∧ ∀ b ∈ C, K ∪ closure D ∈ 𝓝 b := by
  obtain ⟨b₀, hb₀, rfl⟩ := hC
  set C := connectedComponentIn B b₀
  have hCB : C ⊆ B := connectedComponentIn_subset _ _
  have hcl : closure D = D ∪ C := hfr ▸ closure_eq_self_union_frontier D
  have hDC : Disjoint D C := disjoint_left.2 fun y hy hyC => by
    rw [← hfr, hD.frontier_eq] at hyC
    exact hyC.2 hy
  -- the halves of the chart at a point of the circle
  have hloc : ∀ b ∈ C, ∃ O U V : Set ℂ, IsOpen O ∧ b ∈ O ∧ O ⊆ U ∪ C ∪ V ∧ U ⊆ K \ B ∧
      Disjoint V K ∧ b ∈ closure U ∧ (U ⊆ D ∨ V ⊆ D) ∧ (U ⊆ D ∨ Disjoint U D) := by
    intro b hb
    obtain ⟨g, O, hg, hO, hgr, hg0, hiff⟩ := h.chart b (hCB hb)
    rw [univ_inter] at hgr
    have hbO : b ∈ O := hgr ▸ hg0 ▸ mem_range_self 0
    have hline : ∀ w, w.im = 0 → g w ∈ C := fun w hw => by
      rw [show C = connectedComponentIn B b from connectedComponentIn_eq hb]
      refine ((convex_hyperplane Complex.imLm.isLinear 0).isPreconnected.image g
        hg.continuous.continuousOn).subset_connectedComponentIn ⟨0, by simp, hg0⟩ ?_
        (mem_image_of_mem g hw)
      rintro _ ⟨v, hv, rfl⟩
      exact (hiff v).2.2 hv
    have hside : ∀ s : Set ℂ, IsPreconnected s → (∀ w ∈ s, w.im ≠ 0) →
        g '' s ⊆ D ∨ Disjoint (g '' s) D := fun s hs hs0 => by
      rcases (g '' s ∩ D).eq_empty_or_nonempty with he | hne
      · exact Or.inr (disjoint_iff_inter_eq_empty.2 he)
      refine Or.inl ((hs.image g hg.continuous.continuousOn).subset_left_of_subset_union hD
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_ hne)
      rintro _ ⟨w, hw, rfl⟩
      refine (em (g w ∈ closure D)).imp (fun hwc => ?_) id
      rw [hcl] at hwc
      exact hwc.resolve_right fun hC' => hs0 w hw ((hiff w).2.1 (hCB hC'))
    have hU := hside {v | 0 < v.im} (convex_halfSpace_im_gt 0).isPreconnected fun v hv => hv.ne'
    have hV := hside {v | v.im < 0} (convex_halfSpace_im_lt 0).isPreconnected fun v hv => hv.ne
    refine ⟨O, g '' {v | 0 < v.im}, g '' {v | v.im < 0}, hO, hbO, ?_, ?_, ?_, ?_, ?_, hU⟩
    · intro y hy
      obtain ⟨w, rfl⟩ := hgr.symm ▸ hy
      rcases lt_trichotomy w.im 0 with hw | hw | hw
      · exact Or.inr (mem_image_of_mem g hw)
      · exact Or.inl (Or.inr (hline w hw))
      · exact Or.inl (Or.inl (mem_image_of_mem g hw))
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨(hiff w).1.2 hw.le, fun hB => hw.ne' ((hiff w).2.1 hB)⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ hK'
      exact hw.not_ge ((hiff w).1.1 hK')
    · refine hg0 ▸ image_closure_subset_closure_image hg.continuous (mem_image_of_mem g ?_)
      rw [Complex.closure_setOfPred_lt_im]
      simp
    · obtain ⟨_, hyO, hyD⟩ := mem_closure_iff.1
        (frontier_subset_closure (hfr.symm ▸ hb : b ∈ frontier D)) O hO hbO
      obtain ⟨w, rfl⟩ := hgr.symm ▸ hyO
      rcases lt_trichotomy w.im 0 with hw | hw | hw
      · exact Or.inr (hV.resolve_right fun hd => disjoint_left.1 hd (mem_image_of_mem g hw) hyD)
      · exact absurd (hline w hw) (disjoint_left.1 hDC hyD)
      · exact Or.inl (hU.resolve_right fun hd => disjoint_left.1 hd (mem_image_of_mem g hw) hyD)
  -- the points near which the region is inside, and those near which it is outside
  set T₁ : Set ℂ := {b | ∀ᶠ y in 𝓝 b, y ∈ K → y ∈ closure D}
  set T₂ : Set ℂ := {b | ∀ᶠ y in 𝓝 b, y ∈ K → y ∉ D}
  have hT : C ⊆ T₁ ∪ T₂ := fun b hb => by
    obtain ⟨O, U, V, hO, hbO, hOs, hUK, hVK, -, -, hU⟩ := hloc b hb
    refine hU.imp (fun hU => ?_) fun hU => ?_ <;> filter_upwards [hO.mem_nhds hbO] with y hy hyK
    · rcases hOs hy with (hy | hy) | hy
      · exact subset_closure (hU hy)
      · exact hcl ▸ Or.inr hy
      · exact absurd hyK (disjoint_left.1 hVK hy)
    · rcases hOs hy with (hy | hy) | hy
      · exact disjoint_left.1 hU hy
      · exact fun hyD => disjoint_left.1 hDC hyD hy
      · exact absurd hyK (disjoint_left.1 hVK hy)
  have hT12 : C ∩ (T₁ ∩ T₂) = ∅ := eq_empty_iff_forall_notMem.2 fun b ⟨hb, h1, h2⟩ => by
    obtain ⟨O, U, V, -, -, -, hUK, -, hbU, -⟩ := hloc b hb
    obtain ⟨y, ⟨hy1, hy2⟩, hyU⟩ := mem_closure_iff_nhds.1 hbU _ (inter_mem h1 h2)
    have hy : y ∈ D ∪ C := hcl ▸ hy1 (hUK hyU).1
    exact (hUK hyU).2 (hCB (hy.resolve_left (hy2 (hUK hyU).1)))
  have hT₁ : IsOpen T₁ := isOpen_setOfPred_eventually_nhds
  have hT₂ : IsOpen T₂ := isOpen_setOfPred_eventually_nhds
  have hb₀C : b₀ ∈ C := mem_connectedComponentIn hb₀
  have hb₀K : b₀ ∈ K := h.border_subset hb₀
  rcases em (C ⊆ T₁) with hC₁ | hC₁
  · refine Or.inl fun y hy => by_contra fun hyD => ?_
    obtain ⟨v, hvK, hv, hvD⟩ := hK (D ∪ T₁) (closure D)ᶜ (hD.union hT₁)
      isClosed_closure.isOpen_compl (fun v _ => (em (v ∈ closure D)).imp (fun hv => by
        rw [hcl] at hv
        exact hv.imp id fun hv => hC₁ hv) id)
      ⟨b₀, hb₀K, Or.inr (hC₁ hb₀C)⟩ ⟨y, hy, hyD⟩
    exact hv.elim (fun hv => hvD (subset_closure hv)) fun hv => hvD (hv.self_of_nhds hvK)
  obtain ⟨b₁, hb₁, hb₁'⟩ := not_subset.1 hC₁
  have hC₂ : C ⊆ T₂ := fun b hb => (hT hb).resolve_left fun hb' =>
    (isPreconnected_connectedComponentIn T₁ T₂ hT₁ hT₂ hT ⟨b, hb, hb'⟩
      ⟨b₁, hb₁, (hT hb₁).resolve_left hb₁'⟩).ne_empty hT12
  have hdis : Disjoint K D := disjoint_left.2 fun y hy hyD => by
    obtain ⟨v, hvK, hv, hvD⟩ := hK ((closure D)ᶜ ∪ T₂) D
      (isClosed_closure.isOpen_compl.union hT₂) hD
      (fun v _ => (em (v ∈ closure D)).elim (fun hv => by
        rw [hcl] at hv
        exact hv.elim Or.inr fun hv => Or.inl (Or.inr (hC₂ hv))) fun hv => Or.inl (Or.inl hv))
      ⟨b₀, hb₀K, Or.inr (hC₂ hb₀C)⟩ ⟨y, hy, hyD⟩
    exact hv.elim (fun hv => hv (subset_closure hvD)) fun hv => hv.self_of_nhds hvK hvD
  refine Or.inr ⟨hdis, fun b hb => ?_⟩
  obtain ⟨O, U, V, hO, hbO, hOs, hUK, -, hbU, hUV, -⟩ := hloc b hb
  have hVD : V ⊆ D := hUV.resolve_left fun hU => by
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨b, hbU⟩
    exact disjoint_left.1 hdis (hUK hy).1 (hU hy)
  refine mem_of_superset (hO.mem_nhds hbO) fun y hy => ?_
  rcases hOs hy with (hy | hy) | hy
  · exact Or.inl (hUK hy).1
  · exact Or.inl (h.border_subset (hCB hy))
  · exact Or.inr (subset_closure (hVD hy))

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ψ : ℂ → Y} {Z : Set Y}

/-- A map of a connected plane region that caps off all circles of the border but one caps off
that one, when a connected set off the region runs from it to infinity. -/
theorem exists_disc_of_caps_plane (h : IsBorderedRegion univ K B) (hK : IsPreconnected K)
    (hC : C ∈ connectedComponentIn B '' B)
    (hout : ∃ s : Set ℂ, IsPreconnected s ∧ Disjoint s K ∧ ¬ IsBounded s ∧
      ∃ b ∈ C, b ∈ closure s)
    (hψ : ContinuousOn ψ K) (hψZ : MapsTo ψ K Z)
    (hcap : ∀ C' ∈ connectedComponentIn B '' B, C' ≠ C → ∃ g : ℂ → Y,
      ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      MapsTo g (closedBall 0 1) Z ∧ ψ '' C' ⊆ g '' closedBall 0 1)
    (γ : C(Circle, ℂ)) (hγ : range γ ⊆ C) :
    ∃ f : ℂ → Y, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) Z ∧
      ∀ θ : Circle, f θ = ψ (γ θ) := by
  classical
  have hcirc : ∀ C' ∈ connectedComponentIn B '' B, ∃ F : ℂ → ℂ,
      ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧ F '' sphere 0 1 = C' ∧
        IsOpen (F '' ball 0 1) ∧ IsBounded (F '' ball 0 1) ∧
        IsPreconnected (F '' ball 0 1)ᶜ ∧ frontier (F '' ball 0 1) = C' := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨δ, hδi, hδ⟩ := h.exists_circle hb
    rw [← hδ]
    exact exists_jordan_disc δ.continuous hδi
  choose! F hFc hFi hFS hFo hFb hFcc hFfr using hcirc
  set D : Set ℂ → Set ℂ := fun C' => F C' '' ball 0 1
  have hDpre : ∀ C' ∈ connectedComponentIn B '' B, IsPreconnected (D C') := fun C' hC' =>
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ ((hFc C' hC').mono ball_subset_closedBall)
  have hcl : ∀ C' ∈ connectedComponentIn B '' B, closure (D C') = D C' ∪ C' := fun C' hC' => by
    rw [closure_eq_self_union_frontier, hFfr C' hC']
  have hDC : ∀ C' ∈ connectedComponentIn B '' B, Disjoint (D C') C' := fun C' hC' =>
    disjoint_left.2 fun y hy hyC => by
      rw [← hFfr C' hC', (hFo C' hC').frontier_eq] at hyC
      exact hyC.2 hy
  have hCK : ∀ C' ∈ connectedComponentIn B '' B, C' ⊆ K := by
    rintro _ ⟨b, -, rfl⟩
    exact (connectedComponentIn_subset _ _).trans h.border_subset
  have hne : ∀ C' ∈ connectedComponentIn B '' B, C'.Nonempty := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b, mem_connectedComponentIn hb⟩
  have hdisj : ∀ C₁ ∈ connectedComponentIn B '' B, ∀ C₂ ∈ connectedComponentIn B '' B,
      ∀ y ∈ C₁, y ∈ C₂ → C₁ = C₂ := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ y ha hb
    rw [connectedComponentIn_eq ha, connectedComponentIn_eq hb]
  -- the region is inside the outer circle and off the other discs
  have hin : K ⊆ closure (D C) := by
    refine (h.subset_closure_or_disjoint hK hC (hFo C hC) (hFfr C hC)).resolve_right fun hK' => ?_
    obtain ⟨s, hs, hsK, hsu, b, hb, hbs⟩ := hout
    obtain ⟨y, hy, hys⟩ := mem_closure_iff_nhds.1 hbs _ (hK'.2 b hb)
    have hy' : y ∈ D C ∪ C := hcl C hC ▸ hy.resolve_left (disjoint_left.1 hsK hys)
    refine hsu ((hFb C hC).subset (hs.subset_left_of_subset_union (hFo C hC)
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun v hv => (em (v ∈ closure (D C))).imp (fun hvc => ?_) id)
      ⟨y, hys, hy'.resolve_right fun hyC => disjoint_left.1 hsK hys (hCK C hC hyC)⟩))
    rw [hcl C hC] at hvc
    exact hvc.resolve_right fun hvC => disjoint_left.1 hsK hv (hCK C hC hvC)
  have hoff : ∀ C' ∈ connectedComponentIn B '' B, C' ≠ C →
      Disjoint K (D C') ∧ ∀ b ∈ C', K ∪ closure (D C') ∈ 𝓝 b := fun C' hC' hne' => by
    refine (h.subset_closure_or_disjoint hK hC' (hFo C' hC') (hFfr C' hC')).resolve_left
      fun hK' => ?_
    have hsub : C' ⊆ D C := fun y hy => by
      have hy' : y ∈ D C ∪ C := hcl C hC ▸ hin (hCK C' hC' hy)
      exact hy'.resolve_right fun hyC => hne' (hdisj C' hC' C hC y hy hyC)
    have hle : closure (D C') ⊆ D C := closure_subset_of_frontier_subset (hFb C hC) (hFcc C hC)
      (hFo C' hC') (hFb C' hC') ((hFfr C' hC').trans_subset hsub)
    obtain ⟨y, hy⟩ := hne C hC
    exact disjoint_left.1 (hDC C hC) (hle (hK' (hCK C hC hy))) hy
  set O := connectedComponentIn B '' B \ {C}
  have hOfin : O.Finite := h.finite_border.subset sdiff_subset
  have : Nonempty Y := ⟨ψ 0⟩
  have hcap' : ∀ C' ∈ O, ∃ f : ℂ → Y, Continuous f ∧ (∀ z, f z ∈ Z) ∧ EqOn f ψ C' := by
    intro C' hC'
    obtain ⟨g, hgc, hgi, hgZ, hsub⟩ := hcap C' hC'.1 hC'.2
    obtain ⟨e, hec, hem, hee⟩ := exists_extension_mem_closedBall (w := fun y =>
        invFunOn g (closedBall 0 1) (ψ y))
      (by rw [← hFfr C' hC'.1]; exact isClosed_frontier)
      ((continuousOn_invFunOn (isCompact_closedBall _ _) hgc hgi).comp (hψ.mono (hCK C' hC'.1))
        fun y hy => hsub (mem_image_of_mem ψ hy))
      fun y hy => invFunOn_mem (hsub (mem_image_of_mem ψ hy))
    exact ⟨g ∘ e, hgc.comp_continuous hec hem, fun z => hgZ (hem z), fun y hy => by
      rw [comp_apply, hee hy, invFunOn_eq (hsub (mem_image_of_mem ψ hy))]⟩
  choose! E hEc hEZ hEψ using hcap'
  -- they fill up the disc
  set A := K ∪ ⋃ C' ∈ O, closure (D C')
  have hAc : IsClosed A :=
    h.isCompact.isClosed.union (hOfin.isClosed_biUnion fun _ _ => isClosed_closure)
  have hcover : closure (D C) ⊆ A := by
    refine hcl C hC ▸ union_subset (fun y hy => by_contra fun hyA => ?_)
      ((hCK C hC).trans subset_union_left)
    have hall : D C ⊆ D C \ A := by
      refine (hDpre C hC).subset_of_closure_inter_subset ((hFo C hC).sdiff hAc) ⟨y, hy, hy, hyA⟩
        fun v ⟨hvcl, hvD⟩ => ⟨hvD, fun hvA => ?_⟩
      have hfar : A ∉ 𝓝 v := fun hn => by
        obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 hvcl A hn
        exact hu'.2 hu
      rcases hvA with hvK | hvO
      · by_cases hvB : v ∈ B
        · have hC' : connectedComponentIn B v ∈ O := ⟨mem_image_of_mem _ hvB, fun e =>
            disjoint_left.1 (hDC C hC) hvD
              (mem_singleton_iff.1 e ▸ mem_connectedComponentIn hvB)⟩
          refine hfar (mem_of_superset ((hoff _ hC'.1 hC'.2).2 v (mem_connectedComponentIn hvB))
            (union_subset_union_right _
            (subset_biUnion_of_mem (u := fun C' => closure (D C')) hC')))
        · have hn := h.eventually_mem v ⟨hvK, hvB⟩
          rw [nhdsWithin_univ] at hn
          exact hfar (mem_of_superset hn subset_union_left)
      · obtain ⟨C', hC', hvC'⟩ := mem_iUnion₂.1 hvO
        rw [hcl C' hC'.1] at hvC'
        rcases hvC' with hv | hv
        · exact hfar (mem_of_superset ((hFo C' hC'.1).mem_nhds hv) (fun u hu =>
            Or.inr (mem_biUnion hC' (subset_closure hu))))
        · exact hfar (mem_of_superset ((hoff C' hC'.1 hC'.2).2 v hv)
            (union_subset_union_right _
            (subset_biUnion_of_mem (u := fun C' => closure (D C')) hC')))
    obtain ⟨b, hb⟩ := hne C hC
    obtain ⟨u, hu⟩ : ((K \ B) ∩ D C).Nonempty := by
      obtain ⟨g, O', hg, -, -, hg0, hiff⟩ := h.chart b (by
        obtain ⟨b', -, rfl⟩ := hC
        exact connectedComponentIn_subset _ _ hb)
      have hu : g Complex.I ∈ K \ B := ⟨(hiff _).1.2 (by simp), fun hB => by
        simpa using (hiff _).2.1 hB⟩
      refine ⟨g Complex.I, hu, ?_⟩
      have hu' : g Complex.I ∈ D C ∪ C := hcl C hC ▸ hin hu.1
      exact hu'.resolve_right fun huC => hu.2 (by
        obtain ⟨b', -, rfl⟩ := hC
        exact connectedComponentIn_subset _ _ huC)
    exact (hall hu.2).2 (Or.inl hu.1.1)
  -- the map on them
  let Φ : ℂ → Y := fun y =>
    if y ∈ K then ψ y else if hy : ∃ C' ∈ O, y ∈ closure (D C') then E hy.choose y else ψ y
  have hΦK : EqOn Φ ψ K := fun y hy => if_pos hy
  have hΦD : ∀ C' ∈ O, EqOn Φ (E C') (closure (D C')) := fun C' hC' y hy => by
    by_cases hyK : y ∈ K
    · rw [hΦK hyK]
      have hy' : y ∈ D C' ∪ C' := hcl C' hC'.1 ▸ hy
      exact (hEψ C' hC' (hy'.resolve_left fun hyD =>
        disjoint_left.1 (hoff C' hC'.1 hC'.2).1 hyK hyD)).symm
    have hex : ∃ C'' ∈ O, y ∈ closure (D C'') := ⟨C', hC', hy⟩
    simp only [Φ, if_neg hyK, dif_pos hex]
    obtain ⟨hC'', hy''⟩ := hex.choose_spec
    suffices hex.choose = C' by rw [this]
    generalize hex.choose = C'' at hC'' hy''
    have hyD : ∀ C₁ ∈ O, y ∈ closure (D C₁) → y ∈ D C₁ := fun C₁ h₁ hy₁ => by
      rw [hcl C₁ h₁.1] at hy₁
      exact hy₁.resolve_right fun hyC => hyK (hCK C₁ h₁.1 hyC)
    have hD'' : D C'' ⊆ D C' := (hDpre C'' hC''.1).subset_left_of_subset_union (hFo C' hC'.1)
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun v hv => (em (v ∈ closure (D C'))).imp (fun hvc => by
        rw [hcl C' hC'.1] at hvc
        exact hvc.resolve_right fun hvC => disjoint_left.1 (hoff C'' hC''.1 hC''.2).1
          (hCK C' hC'.1 hvC) hv) id)
      ⟨y, hyD C'' hC'' hy'', hyD C' hC' hy⟩
    obtain ⟨v, hv⟩ := hne C'' hC''.1
    have hv' : v ∈ D C' ∪ C' := hcl C' hC'.1 ▸ closure_mono hD'' (hcl C'' hC''.1 ▸ Or.inr hv)
    exact hdisj C'' hC''.1 C' hC'.1 v hv (hv'.resolve_left fun hvD =>
      disjoint_left.1 (hoff C' hC'.1 hC'.2).1 (hCK C'' hC''.1 hv) hvD)
  have : Fintype O := hOfin.fintype
  have hΦc : ContinuousOn Φ A := (hψ.congr hΦK).union_of_isClosed (by
    rw [biUnion_eq_iUnion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_closure)
      fun C' => (hEc C' C'.2).continuousOn.congr (hΦD C' C'.2))
    h.isCompact.isClosed (hOfin.isClosed_biUnion fun _ _ => isClosed_closure)
  have hΦZ : MapsTo Φ A Z := fun y hy => by
    by_cases hyK : y ∈ K
    · exact hΦK hyK ▸ hψZ hyK
    · obtain ⟨C', hC', hyC'⟩ := mem_iUnion₂.1 (hy.resolve_left hyK)
      exact hΦD C' hC' hyC' ▸ hEZ C' hC' y
  -- the loop through the disc
  have hnorm : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ Submonoid.unitSphere ℂ := fun z hz => hz
  let lift : ℂ → Circle := fun z => if hz : z ∈ sphere (0 : ℂ) 1 then ⟨z, hnorm z hz⟩ else 1
  have hlift : ∀ θ : Circle, lift θ = θ := fun θ =>
    dif_pos (mem_sphere_zero_iff_norm.2 (Circle.norm_coe θ))
  have hγF : ∀ θ, γ θ ∈ F C '' closedBall 0 1 := fun θ =>
    image_mono sphere_subset_closedBall ((hFS C hC).symm.subset (hγ (mem_range_self θ)))
  obtain ⟨e, hec, hem, hee⟩ := exists_extension_mem_closedBall (s := sphere 0 1)
    (w := fun z => invFunOn (F C) (closedBall 0 1) (γ (lift z))) isClosed_sphere
    (by
      have hc : ContinuousOn lift (sphere 0 1) := continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.subtype_mk fun z => hnorm z.1 z.2).congr fun z => by
          simp [lift])
      exact (continuousOn_invFunOn (isCompact_closedBall _ _) (hFc C hC) (hFi C hC)).comp
        (γ.continuous.comp_continuousOn hc) fun z _ => hγF _)
    fun z _ => invFunOn_mem (hγF _)
  have hFA : MapsTo (F C) (closedBall 0 1) A := fun z hz => hcover (by
    rw [hcl C hC]
    rw [← ball_union_sphere] at hz
    exact hz.imp (mem_image_of_mem _) fun hz => (hFS C hC).subset (mem_image_of_mem _ hz))
  refine ⟨fun z => Φ (F C (e z)), (hΦc.comp ((hFc C hC).comp hec.continuousOn fun z _ => hem z)
    fun z _ => hFA (hem z)), fun z _ => hΦZ (hFA (hem z)), fun θ => ?_⟩
  show Φ (F C (e θ)) = ψ (γ θ)
  simp only [hee (mem_sphere_zero_iff_norm.2 (Circle.norm_coe θ)), hlift, invFunOn_eq (hγF θ)]
  exact hΦK (hCK C hC (hγ (mem_range_self θ)))

/-- The circle of a connected bordered region of a sphere is capped off by a map of the region when
the images of all other circles are capped. -/
theorem exists_disc_of_caps_map {N : Type} [TopologicalSpace N] [T2Space N] {L X B C : Set N}
    (h : IsBorderedRegion L X B) (hL : Nonempty (L ≃ₜ Sphere2)) (hX : IsPreconnected X)
    (hC : C ∈ connectedComponentIn B '' B) {ψ : N → Y} (hψ : ContinuousOn ψ X)
    (hψZ : MapsTo ψ X Z)
    (hcap : ∀ C' ∈ connectedComponentIn B '' B, C' ≠ C → ∃ g : ℂ → Y,
      ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      MapsTo g (closedBall 0 1) Z ∧ ψ '' C' ⊆ g '' closedBall 0 1)
    (γ : C(Circle, N)) (hγ : range γ ⊆ C) :
    ∃ f : ℂ → Y, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) Z ∧
      ∀ θ : Circle, f θ = ψ (γ θ) := by
  obtain ⟨b, hb, rfl⟩ := hC
  obtain ⟨g, O, hg, -, hgr, hg0, hiff⟩ := h.chart b hb
  have hgL : ∀ w, g w ∈ L := fun w => (hgr ▸ mem_range_self w : g w ∈ L ∩ O).1
  set v := g (-Complex.I)
  have hvX : v ∉ X := fun hv => by
    have := (hiff _).1.1 hv
    norm_num at this
  obtain ⟨φ, hφ, hφr⟩ := exists_isEmbedding_plane hL (hgL (-Complex.I))
  have hXr : X ⊆ range φ := hφr ▸ fun y hy => ⟨h.subset hy, fun e =>
    hvX (show g (-Complex.I) ∈ X from mem_singleton_iff.1 e ▸ hy)⟩
  have hBr : B ⊆ range φ := h.border_subset.trans hXr
  have h' := h.preimage hφ isOpen_compl_singleton hφr (hXr.trans hφr.subset |>.trans
    inter_subset_right)
  obtain ⟨b', rfl⟩ := hBr hb
  have hK : IsPreconnected (φ ⁻¹' X) := by
    rwa [← hφ.isInducing.isPreconnected_image, image_preimage_eq_of_subset hXr]
  -- just beyond the circle the way to infinity is free
  have hout : ∃ s : Set ℂ, IsPreconnected s ∧ Disjoint s (φ ⁻¹' X) ∧ ¬ IsBounded s ∧
      ∃ u ∈ connectedComponentIn (φ ⁻¹' B) b', u ∈ closure s := by
    set t : Set ℂ := {w | w.re = 0 ∧ w.im ∈ Ioo (-1 : ℝ) 0}
    have ht : IsPreconnected t := ((convex_hyperplane Complex.reLm.isLinear 0).inter
      ((convex_Ioo (-1 : ℝ) 0).linear_preimage Complex.imLm)).isPreconnected
    have hcl : ∀ w : ℂ, w.re = 0 → w.im ∈ Icc (-1 : ℝ) 0 → w ∈ closure t := fun w hwr hwi => by
      have hmem : w.im ∈ closure (Ioo (-1 : ℝ) 0) := by rwa [closure_Ioo (by norm_num)]
      obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.1 hmem
      refine mem_closure_iff_seq_limit.2 ⟨fun n => (u n : ℂ) * Complex.I,
        fun n => by simpa [t] using hu n, ?_⟩
      have hw : w = (w.im : ℂ) * Complex.I := Complex.ext (by simp [hwr]) (by simp)
      rw [hw]
      exact ((Complex.continuous_ofReal.tendsto _).comp hul).mul tendsto_const_nhds
    have htX : ∀ w ∈ t, g w ∈ range φ ∧ g w ∉ X := fun w hw =>
      ⟨hφr.symm ▸ ⟨hgL w, fun e => by
        have := congrArg Complex.im (hg.injective (mem_singleton_iff.1 e))
        simp only [Complex.neg_im, Complex.I_im] at this
        linarith [hw.2.1]⟩, fun hX => by linarith [(hiff w).1.1 hX, hw.2.2]⟩
    have hrange : g '' t ⊆ range φ := image_subset_iff.2 fun w hw => (htX w hw).1
    refine ⟨φ ⁻¹' (g '' t), ?_, ?_, fun hbd => ?_, b', mem_connectedComponentIn hb, ?_⟩
    · rw [← hφ.isInducing.isPreconnected_image, image_preimage_eq_of_subset hrange]
      exact ht.image g hg.continuous.continuousOn
    · refine disjoint_left.2 fun y hy hyX => ?_
      obtain ⟨w, hw, hwe⟩ := hy
      exact (htX w hw).2 (hwe ▸ hyX)
    · have hv : v ∈ φ '' closure (φ ⁻¹' (g '' t)) := closure_minimal
        ((image_preimage_eq_of_subset hrange).symm.subset.trans (image_mono subset_closure))
        (hbd.isCompact_closure.image hφ.continuous).isClosed
        (image_closure_subset_closure_image hg.continuous (mem_image_of_mem g
          (hcl (-Complex.I) (by simp) (by simp))))
      exact (hφr.subset (image_subset_range _ _ hv)).2 rfl
    · rw [hφ.isInducing.closure_eq_preimage_closure_image, mem_preimage,
        image_preimage_eq_of_subset hrange, ← hg0]
      exact image_closure_subset_closure_image hg.continuous
        (mem_image_of_mem g (hcl 0 (by simp) (by simp)))
  have hγr : ∀ θ, ∃ w, φ w = γ θ := fun θ =>
    hBr (connectedComponentIn_subset _ _ (hγ (mem_range_self θ)))
  choose l hl using hγr
  let γ' : C(Circle, ℂ) := ⟨l, hφ.isInducing.continuous_iff.2 ((funext hl : φ ∘ l = γ) ▸
    γ.continuous)⟩
  have hcomp : ∀ a, φ a ∈ B →
      φ '' connectedComponentIn (φ ⁻¹' B) a = connectedComponentIn B (φ a) := fun a ha =>
    image_connectedComponentIn_preimage hφ hBr ha
  obtain ⟨f, hfc, hfZ, hf⟩ := h'.exists_disc_of_caps_plane hK (mem_image_of_mem _ hb) hout
    (ψ := ψ ∘ φ) (hψ.comp hφ.continuous.continuousOn fun _ hy => hy) (fun _ hy => hψZ hy)
    (fun C' hC' hne => by
      obtain ⟨a, ha, rfl⟩ := hC'
      rw [image_comp, hcomp a ha]
      refine hcap _ (mem_image_of_mem _ ha) fun e => hne ?_
      apply hφ.injective.image_injective
      rw [hcomp a ha, e, hcomp b' hb])
    γ' fun w ⟨θ, hθ⟩ => by
      obtain ⟨u, hu, hue⟩ := (hcomp b' hb).symm.subset (hγ (mem_range_self θ))
      rw [← hθ, show γ' θ = u from hφ.injective ((hl θ).trans hue.symm)]
      exact hu
  exact ⟨f, hfc, hfZ, fun θ => (hf θ).trans (congrArg ψ (hl θ))⟩

omit [T2Space Y] in
/-- The circle of a connected bordered region of a sphere is capped off in a set that holds the
region when all other circles of the region are. -/
theorem exists_disc_of_caps {N : Type} [TopologicalSpace N] [T2Space N] {L X B C Z : Set N}
    (h : IsBorderedRegion L X B) (hL : Nonempty (L ≃ₜ Sphere2)) (hX : IsPreconnected X)
    (hC : C ∈ connectedComponentIn B '' B) (hXZ : X ⊆ Z)
    (hcap : ∀ C' ∈ connectedComponentIn B '' B, C' ≠ C → ∃ g : ℂ → N,
      ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      MapsTo g (closedBall 0 1) Z ∧ C' ⊆ g '' closedBall 0 1)
    (γ : C(Circle, N)) (hγ : range γ ⊆ C) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) Z ∧
      ∀ θ : Circle, f θ = γ θ := by
  obtain ⟨f, hfc, hfZ, hf⟩ := h.exists_disc_of_caps_map hL hX hC (ψ := id) (Z := Z)
    continuousOn_id (fun x hx => hXZ hx) (fun C' hC' hne => by
      rw [image_id]
      exact hcap C' hC' hne) γ hγ
  exact ⟨f, hfc, hfZ, hf⟩

end IsBorderedRegion

end Canon.Sutured
