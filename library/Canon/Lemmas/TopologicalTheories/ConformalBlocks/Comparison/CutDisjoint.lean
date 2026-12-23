/-
Non-separating cuts off a given cut of a connected marked surface of positive rank.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.ComponentSplit
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutExistence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Classes
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.OfGlueing

/-!
# Non-separating cuts off a given cut

If the curve of a cut does not separate, its parallels do not.  If it separates, the pinched cut
surface is two surfaces with one point in common, so one of them has a class which is not zero,
and a curve in it which does not separate it stays non-separating on the whole surface.

## Main results

* `FarTopology.ConformalBlocks.eq_zero_of_map_pinchMap_eq_zero`: two components with one point in
  common have no classes beside those of the components.
* `FarTopology.ConformalBlocks.exists_surfaceCut_disjoint`: the cut off a given one.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Set Filter Function Module SingularSimplex
open SingularCochain Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **Points of two components identified add no class.** -/
theorem eq_zero_of_map_pinchMap_eq_zero {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {a b : X} (hb : b ∉ connectedComponent a)
    {c : singularCohomologyB ℤ (Pinch a b) ℤ 1}
    (hc : singularCohomologyB.map ℤ ℤ 1 (pinchMap a b) c = 0) : c = 0 := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have hab : a ≠ b := fun h => hb (h ▸ mem_connectedComponent)
  obtain ⟨W, K, hW, haW, hbW, hK0, hK1⟩ := exists_pinch_cone (E := EuclideanSpace ℝ (Fin 2)) hab
  obtain ⟨ι, hι, hι0, hιW⟩ :=
    exists_isOpenEmbedding_plane (hW.inter isOpen_connectedComponent)
      (show a ∈ W ∩ connectedComponent a from ⟨haW, mem_connectedComponent⟩)
  obtain ⟨κ, hκ, hκ0, hκW⟩ :=
    exists_isOpenEmbedding_plane (hW.inter isClosed_connectedComponent.isOpen_compl)
      (show b ∈ W ∩ (connectedComponent a)ᶜ from ⟨hbW, hb⟩)
  obtain ⟨α, rfl, hα⟩ := exists_mk_eq_vanishing_of_cone K hK0 hK1 c
  set n := pinchMap a b
  have hcoc := singularCocyclesB_mem_oneCocycles α
  have hcoc' := singularCocyclesB_mem_oneCocycles (singularCocycleMap ℤ ℤ 1 n α)
  have hpull : ∀ {x y : X} (γ : Path x y), (singularCocycleMap ℤ ℤ 1 n α :
      singularCochain X ℤ 1) (ofPath γ) =
        (α : singularCochain (Pinch a b) ℤ 1) (ofPath (γ.map n.continuous)) := fun γ => by
    rw [coe_singularCocycleMap, singularCochainMap_apply, toSSet_map_ofPath]
  have hvanish : ∀ {x y : Pinch a b} (δ : Path x y), (∀ t, δ t ∈ n '' W) →
      (α : singularCochain (Pinch a b) ℤ 1) (ofPath δ) = 0 := fun δ hδ => by
    have h := hα _ (single_mem_singularChainsIn_of_forall_mem (ofPath δ)
      (fun t => by rw [toMap_ofPath]; exact hδ _) 1)
    simpa using h
  obtain ⟨F, hF⟩ := exists_potential_of_forall_ofPath_eq_zero hcoc' (U := univ) fun x γ _ => by
    have h := congrArg (singularCohomologyB.evalLoop ℤ ℤ γ) hc
    rwa [map_zero, singularCohomologyB.map_mk, singularCohomologyB.evalLoop_mk] at h
  let F' : X → ℤ := fun x => if x ∈ connectedComponent a then F x - F a else F x - F b
  have hside : ∀ {x y : X}, Path x y → (x ∈ connectedComponent a ↔ y ∈ connectedComponent a) :=
    fun {x y} γ => by
      have h := (isPreconnected_range γ.continuous).subset_connectedComponent
        (x := x) ⟨0, γ.source⟩ ⟨1, γ.target⟩
      rw [connectedComponent_eq_iff_mem.symm, connectedComponent_eq_iff_mem.symm,
        connectedComponent_eq h]
  have hF' : ∀ {x y : X} (γ : Path x y),
      (α : singularCochain (Pinch a b) ℤ 1) (ofPath (γ.map n.continuous)) = F' y - F' x := by
    intro x y γ
    rw [← hpull, hF x y γ fun _ => mem_univ _]
    by_cases hx : x ∈ connectedComponent a
    · simp only [F', if_pos hx, if_pos ((hside γ).1 hx)]
      ring
    · simp only [F', if_neg hx, if_neg ((hside γ).not.1 hx)]
      ring
  let g : Pinch a b → ℤ := Quotient.lift F' (by
    rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [rfl, by simp [F', if_neg hb, mem_connectedComponent],
      by simp [F', if_neg hb, mem_connectedComponent]])
  -- on the two discs the potential is zero
  have hdisc : ∀ x ∈ range ι ∪ range κ, F' x = 0 := by
    have key : ∀ (j : EuclideanSpace ℝ (Fin 2) → X), IsOpenEmbedding j → range j ⊆ W →
        F' (j 0) = 0 → ∀ v, F' (j v) = 0 := fun j hj hjW h0 v => by
      obtain ⟨σ, hσ⟩ := (isPathConnected_range hj.continuous).joinedIn (j 0) ⟨0, rfl⟩ (j v) ⟨v, rfl⟩
      have h := hvanish (σ.map n.continuous) fun t => mem_image_of_mem n (hjW (hσ t))
      rw [hF' σ, h0, sub_zero] at h
      exact h
    rintro x (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact key ι hι (fun z hz => (hιW hz).1) (by simp [F', hι0, mem_connectedComponent]) v
    · exact key κ hκ (fun z hz => (hκW hz).1) (by simp [F', hκ0, if_neg hb]) v
  have hDo : IsOpen (range ι ∪ range κ) := hι.isOpen_range.union hκ.isOpen_range
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ fun z γ => ?_
  rw [singularCohomologyB.evalLoop_mk]
  refine (map_ofPath_eq_sub_of_local hcoc g (fun w => ?_) γ).trans (sub_self _)
  obtain ⟨x, rfl⟩ : ∃ x, n x = w := Quotient.exists_rep w
  by_cases hx : x = a ∨ x = b
  · have hmem : n x ∈ n '' (range ι ∪ range κ) := mem_image_of_mem n (hx.imp
      (fun h => ⟨0, hι0.trans h.symm⟩) fun h => ⟨0, hκ0.trans h.symm⟩)
    refine ⟨_, (isOpen_image_pinchMap hDo (iff_of_true (Or.inl ⟨0, hι0⟩)
      (Or.inr ⟨0, hκ0⟩))).mem_nhds hmem, fun u v δ hδ => ?_⟩
    obtain ⟨u', hu', rfl⟩ := δ.source ▸ hδ 0
    obtain ⟨v', hv', rfl⟩ := δ.target ▸ hδ 1
    rw [hvanish δ fun t => image_mono (union_subset (fun z hz => (hιW hz).1)
      fun z hz => (hκW hz).1) (hδ t)]
    show 0 = F' v' - F' u'
    rw [hdisc _ hu', hdisc _ hv', sub_self]
  · obtain ⟨j, hj, hj0, hjU⟩ := exists_isOpenEmbedding_plane
      (toFinite ({a, b} : Set X)).isClosed.isOpen_compl
      (show x ∈ ({a, b} : Set X)ᶜ from hx)
    have hno : a ∉ range j ∧ b ∉ range j :=
      ⟨fun h => hjU h (Or.inl rfl), fun h => hjU h (Or.inr rfl)⟩
    have hinj : ∀ v w, n (j v) = n (j w) → v = w := fun v w h => by
      rcases (pinchMap_eq_iff _ _ _ _).1 h with h | ⟨h, -⟩ | ⟨h, -⟩
      exacts [hj.injective h, (hno.1 ⟨v, h⟩).elim, (hno.2 ⟨v, h⟩).elim]
    have hje : IsOpenEmbedding fun v => n (j v) := .of_continuous_injective_isOpenMap
      (n.continuous.comp hj.continuous) hinj fun V hV => by
        rw [← image_image n j V]
        exact isOpen_image_pinchMap (hj.isOpenMap V hV)
          (iff_of_false (fun h => hno.1 (image_subset_range _ _ h))
            fun h => hno.2 (image_subset_range _ _ h))
    refine ⟨_, hje.isOpen_range.mem_nhds ⟨0, congrArg n hj0⟩, fun u v δ hδ => ?_⟩
    choose w hw using hδ
    let δ' : Path (j (w 0)) (j (w 1)) :=
      { toFun := fun t => j (w t)
        continuous_toFun := hj.continuous.comp (hje.isInducing.continuous_iff.2
          (by convert δ.continuous using 1; exact funext hw))
        source' := rfl
        target' := rfl }
    have hu : u = n (j (w 0)) := δ.source.symm.trans (hw 0).symm
    have hv : v = n (j (w 1)) := δ.target.symm.trans (hw 1).symm
    subst hu hv
    rw [show δ = δ'.map n.continuous from Path.ext (funext fun t => (hw t).symm), hF' δ']
    rfl

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- If the cut surface of a connected surface is not connected, the two new points lie in two
components. -/
theorem snd_notMem_connectedComponent_fst (G : S.Glueing p q c S')
    [ConnectedSpace S'.surface.carrier] (hS : ¬ ConnectedSpace S.surface.carrier) :
    (q : S.surface.carrier) ∉ connectedComponent (p : S.surface.carrier) := fun hq => hS <| by
  have : LocallyConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have := CurveGlueing.t2Space_pinch (p : S.surface.carrier) (q : S.surface.carrier)
  set n := pinchMap (p : S.surface.carrier) q
  set C := connectedComponent (p : S.surface.carrier)
  have hC : IsClopen (n '' C) :=
    ⟨(isClosed_connectedComponent.isCompact.image n.continuous).isClosed,
      isOpen_image_pinchMap isOpen_connectedComponent (iff_of_true mem_connectedComponent hq)⟩
  have hU := (hC.preimage G.continuous_pinch).eq_univ
    ⟨G.seam (S.ray p), _, mem_connectedComponent, congrArg n (G.collapse_seam _).symm⟩
  refine connectedSpace_iff_connectedComponent.2 ⟨p, eq_univ_of_forall fun z => ?_⟩
  obtain ⟨y, hy⟩ := surjective_pinchMap_collapse G (n z)
  obtain ⟨x, hx, hxy⟩ : n (G.collapse y) ∈ n '' C := hU.ge (mem_univ y)
  rcases (pinchMap_eq_iff _ _ _ _).1 (hxy.trans hy) with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [hx, hq, mem_connectedComponent]

/-- A separated surface of positive rank has a part of positive rank. -/
theorem exists_ne_zero_source {Y : MarkedSurface} [ConnectedSpace Y.surface.carrier]
    (hY : ¬ HasRankLE 0 Y) (D : SurfaceCut Y) (hD : ¬ ConnectedSpace D.source.surface.carrier) :
    ∃ a : singularCohomologyB ℤ D.source.surface.carrier ℤ 1, a ≠ 0 := by
  have : ConnectedSpace D.target.surface.carrier :=
    D.diffeo.1.surjective.connectedSpace D.diffeo.1.continuous
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) D.target.surface.carrier
  have := isTorsionFree_singularCohomologyB_one D.target.surface.carrier
  by_contra! h
  have hq := snd_notMem_connectedComponent_fst D.glueing hD
  obtain ⟨φ, i, ε, hc, hφ, hinj, -, -, -, hp, hq', -, -⟩ :=
    CurveGlueing.exists_isCutAlong_of_glueing D.glueing isOpen_univ (subset_univ _) isOpen_univ
      (mem_univ _) (mem_univ _) one_lt_two
  have hk : Continuous fun y => pinchMap (i true 0) (i false 0) (D.glueing.collapse y) := by
    rw [hp, hq']
    exact D.glueing.continuous_pinch
  obtain ⟨ψ, hψ⟩ := hc.exists_linearMap_eq_zero_iff one_lt_two hφ hinj hk
  rw [← hp, ← hq'] at hq
  have hψinj : Injective ψ := (injective_iff_map_eq_zero ψ).2 fun x hx => by
    obtain ⟨b, rfl⟩ := (hψ x).1 hx
    rw [eq_zero_of_map_pinchMap_eq_zero (c := b) hq (h _), map_zero]
  have h1 := LinearMap.finrank_le_finrank_of_injective hψinj
  rw [finrank_self] at h1
  obtain ⟨j, hj⟩ := even_finrank_cohomology D.target
  refine hY ((hasRankLE_iff D.diffeo 0).2 fun x => ?_)
  rw [componentClasses_eq_top_of_connected, finrank_top]
  omega

/-- **A curve on the cut surface off the marked points pulls back to the surface.** -/
theorem SurfaceCut.exists_curve_collapse {Y : MarkedSurface} (D : SurfaceCut Y)
    {f : Y.surface.carrier → D.source.surface.carrier}
    (hd : ∀ y ∉ D.curve, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f y) (hinj : InjOn f D.curveᶜ)
    (hsub : (D.source.points : Set D.source.surface.carrier)ᶜ ⊆ f '' D.curveᶜ)
    (ν : Port.SimpleClosedCurve (𝓡 2) D.source.surface.carrier)
    (hν : ν.range ⊆ (D.source.points : Set D.source.surface.carrier)ᶜ) :
    ∃ δ : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier, Disjoint D.curve δ.range ∧
      ∀ y ∉ D.curve, (y ∈ δ.range ↔ f y ∈ ν.range) := by
  obtain ⟨γ, hγ, -⟩ := D.exists_simpleClosedCurve
  have hW : IsOpen D.curveᶜ := hγ ▸ γ.isCompact_range.isClosed.isOpen_compl
  choose d hdW hdf using fun t => hsub (hν ⟨t, rfl⟩)
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ d := fun t => by
    obtain ⟨Φ, hΦd, hΦ⟩ := hd (d t) (hdW t)
    have ho : IsOpen (Φ '' (Φ.source ∩ D.curveᶜ)) :=
      Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hW)
        inter_subset_left
    have hνt : ν.toFun t ∈ Φ '' (Φ.source ∩ D.curveᶜ) :=
      ⟨d t, ⟨hΦd, hdW t⟩, (hΦ hΦd).symm.trans (hdf t)⟩
    have hev : d =ᶠ[𝓝 t] Φ.symm ∘ ν.toFun := by
      filter_upwards [ν.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
        (ho.mem_nhds hνt)] with s hs
      obtain ⟨y, hy, hys⟩ := hs
      have : y = d s := hinj hy.2 (hdW s) ((hΦ hy.1).trans (hys.trans (hdf s).symm))
      subst this
      show d s = Φ.symm (ν.toFun s)
      rw [← hys]
      exact (Φ.left_inv hy.1).symm
    have hν' : ν.toFun t ∈ Φ.target := by
      obtain ⟨y, hy, hys⟩ := hνt
      exact hys ▸ Φ.map_source hy.1
    refine (ContMDiffAt.comp t ?_ ν.contMDiff_toFun.contMDiffAt).congr_of_eventuallyEq hev
    exact Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hν')
  have hfd : f ∘ d = ν.toFun := funext hdf
  refine ⟨⟨d, hsmooth, fun t => hinj (hdW _) (hdW _) ?_, fun s t h => ν.injective_mod s t ?_,
    fun t h0 => ν.immersion t ?_⟩, disjoint_right.2 ?_, fun y hy => ⟨?_, ?_⟩⟩
  · rw [hdf, hdf, ν.periodic]
  · rw [← hdf s, h, hdf]
  · rw [← hfd, mfderiv_comp t ((hd _ (hdW t)).mdifferentiableAt (by simp))
      ((hsmooth t).mdifferentiableAt (by simp))]
    show mfderiv (𝓡 2) (𝓡 2) f (d t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) d t (1 : ℝ)) = 0
    rw [h0, map_zero]
  · rintro _ ⟨t, rfl⟩
    exact hdW t
  · rintro ⟨t, rfl⟩
    exact ⟨t, (hdf t).symm⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, hinj (hdW t) hy ((hdf t).trans ht)⟩

/-- **A curve which separates no component of the cut surface gives a cut.** -/
theorem exists_surfaceCut_of_curve {Y : MarkedSurface} [ConnectedSpace Y.surface.carrier]
    (D : SurfaceCut Y) (ν : Port.SimpleClosedCurve (𝓡 2) D.source.surface.carrier)
    (hν : ν.range ⊆ (D.source.points : Set D.source.surface.carrier)ᶜ)
    (hsep : ∀ x, IsPreconnected ((connectedComponent x \ ν.range) \ D.source.points)) :
    ∃ D' : SurfaceCut Y, ConnectedSpace D'.source.surface.carrier ∧
      Disjoint D.curve D'.curve := by
  have : LocallyConnectedSpace D.source.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨γ, hγ, hγP⟩ := D.exists_simpleClosedCurve
  obtain ⟨f, hd, hinj, hsub, hmem⟩ := D.exists_collapse
  obtain ⟨δ, hdisj, hδ⟩ := D.exists_curve_collapse hd hinj hsub ν hν
  have hδP : δ.range ⊆ (Y.points : Set Y.surface.carrier)ᶜ := fun y hy hyP => by
    have hyD : y ∉ D.curve := disjoint_right.1 hdisj hy
    exact hν ((hδ y hyD).1 hy) ((hmem y hyD).2 hyP)
  obtain ⟨D', hD'⟩ := exists_surfaceCut_curve_eq hδP
  refine ⟨D', D'.connectedSpace_source_iff.2 ?_, hD' ▸ hdisj⟩
  rw [hD']
  have hclosed : IsClosed D.curve := hγ ▸ γ.isCompact_range.isClosed
  set N : Set Y.surface.carrier := (Y.points : Set Y.surface.carrier)ᶜ \ δ.range
  have hcurve : D.curve ⊆ N := fun y hy => ⟨hγP (hγ ▸ hy), disjoint_left.1 hdisj hy⟩
  obtain ⟨y₀, hy₀⟩ : D.curve.Nonempty := hγ ▸ range_nonempty _
  let T : D.source.surface.carrier → Set Y.surface.carrier := fun x =>
    f ⁻¹' ((connectedComponent x \ ν.range) \ D.source.points) \ D.curve
  have hT : ∀ x, T x = N ∩ (f ⁻¹' connectedComponent x \ D.curve) := fun x => by
    ext y
    constructor
    · exact fun h => ⟨⟨fun hy => h.1.2 ((hmem y h.2).2 hy), fun hy => h.1.1.2 ((hδ y h.2).1 hy)⟩,
        h.1.1.1, h.2⟩
    · exact fun h => ⟨⟨⟨h.2.1, fun hy => h.1.2 ((hδ y h.2.2).2 hy)⟩,
        fun hy => h.1.1 ((hmem y h.2.2).1 hy)⟩, h.2.2⟩
  have hN : N = ⋃ x, D.curve ∪ T x := by
    refine Subset.antisymm (fun y hy => mem_iUnion.2 ⟨f y, ?_⟩) (iUnion_subset fun x =>
      union_subset hcurve ((hT x).le.trans inter_subset_left))
    by_cases h : y ∈ D.curve
    exacts [Or.inl h, Or.inr ((hT _).ge ⟨hy, mem_connectedComponent, h⟩)]
  rw [hN]
  refine isPreconnected_iUnion ⟨y₀, mem_iInter.2 fun _ => Or.inl hy₀⟩ fun x => ?_
  -- every component of the cut surface reaches the curve
  have hcont : ContinuousOn f D.curveᶜ := fun y hy =>
    (hd y hy).contMDiffAt.continuousAt.continuousWithinAt
  set B := f ⁻¹' connectedComponent x \ D.curve
  have hBo : IsOpen B := by
    rw [show B = D.curveᶜ ∩ f ⁻¹' connectedComponent x from inter_comm _ _]
    exact hcont.isOpen_inter_preimage hclosed.isOpen_compl isOpen_connectedComponent
  obtain ⟨y₁, hy₁B, hy₁⟩ : ∃ y ∈ closure B, y ∈ D.curve := by
    by_contra! h
    have hBc : IsClosed B := by
      obtain ⟨V, hV, hVB⟩ :=
        continuousOn_iff_isClosed.1 hcont _ (isClosed_connectedComponent (x := x))
      refine isClosed_of_closure_subset fun y hy => ?_
      have hyV : y ∈ V := closure_minimal (fun z hz => (hVB.le hz).1) hV hy
      exact ⟨(hVB.ge ⟨hyV, h y hy⟩).1, h y hy⟩
    obtain ⟨z, hz, hzP⟩ := exists_mem_notMem_of_finite isOpen_connectedComponent
      (mem_connectedComponent (x := x)) D.source.points.finite_toSet
    obtain ⟨y, hy, rfl⟩ := hsub hzP
    exact (IsClopen.eq_univ (⟨hBc, hBo⟩ : IsClopen B) ⟨y, hz, hy⟩ ▸ mem_univ y₀ : y₀ ∈ B).2 hy₀
  have hy₁T : y₁ ∈ closure (T x) := by
    have hopen : IsOpen N :=
      Y.points.finite_toSet.isClosed.isOpen_compl.sdiff δ.isCompact_range.isClosed
    rw [hT x]
    exact hopen.inter_closure ⟨hcurve hy₁, hy₁B⟩
  have hpre : IsPreconnected (T x) :=
    (D.isPreconnected_preimage_iff hd hinj hsub fun _ h => h.2).2 (hsep x)
  have hcpre : IsPreconnected D.curve :=
    hγ ▸ isPreconnected_range γ.contMDiff_toFun.continuous
  have hins : IsPreconnected (insert y₁ (T x)) := hpre.subset_closure (subset_insert _ _)
    (insert_subset hy₁T subset_closure)
  convert hcpre.union y₁ hy₁ (mem_insert y₁ (T x)) hins using 1
  rw [union_insert, insert_eq_of_mem (mem_union_left _ hy₁)]

/-- **A non-separating cut off a given cut.** -/
theorem exists_surfaceCut_disjoint {Y : MarkedSurface} [ConnectedSpace Y.surface.carrier]
    (hY : ¬ HasRankLE 0 Y) (D : SurfaceCut Y) :
    ∃ D' : SurfaceCut Y, ConnectedSpace D'.source.surface.carrier ∧
      Disjoint D.curve D'.curve := by
  by_cases hD : ConnectedSpace D.source.surface.carrier
  · -- a parallel of the curve
    obtain ⟨γ, hγ, hγP⟩ := D.exists_simpleClosedCurve
    have hU := Y.points.finite_toSet.isClosed.isOpen_compl
    obtain ⟨e, he, h0, heU⟩ :=
      Port.exists_annularBand_subset Y.surface.orientation.toPort hU hγP
    obtain ⟨h, hh, hmove⟩ :=
      Port.exists_isIsotopicToIdIn_parallel Y.surface.orientation.toPort hU he heU 0 1
    have hrange : (he.parallel 1).range = h '' D.curve := by
      rw [← hγ, ← h0]
      exact (range_comp h _).symm.trans (congrArg range (funext hmove)) |>.symm
    obtain ⟨D', hD'⟩ := exists_surfaceCut_curve_eq (γ := he.parallel 1)
      (range_subset_iff.2 fun t => heU (mem_range_self _))
    refine ⟨D', D'.connectedSpace_source_iff.2 ?_, ?_⟩
    · obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
      have himage : φ '' (Y.points : Set Y.surface.carrier)ᶜ =
          (Y.points : Set Y.surface.carrier)ᶜ :=
        Subset.antisymm hh.mapsTo.image_subset fun y hy => by
          refine ⟨φ.symm y, fun hx => hy ?_, φ.apply_symm_apply y⟩
          have := hh.apply_of_notMem (not_not.2 hx)
          rw [φ.apply_symm_apply] at this
          rwa [← this] at hx
      rw [hD', hrange, ← himage]
      refine (image_sdiff (f := ⇑φ) φ.injective _ _) ▸ ?_
      exact (D.connectedSpace_source_iff.1 hD).image φ φ.continuous.continuousOn
    · rw [hD', ← hγ, ← h0, disjoint_left]
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact one_ne_zero (he.injective_mod _ _ ht).1
  -- a curve in a component of positive rank
  obtain ⟨a, ha⟩ := exists_ne_zero_source hY D hD
  obtain ⟨z, γ, hz⟩ : ∃ (z : D.source.surface.carrier) (γ : Path z z),
      singularCohomologyB.evalLoop ℤ ℤ γ a ≠ 0 := by
    by_contra! h
    exact ha (singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ h)
  have : LocallyConnectedSpace D.source.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨A, B, F, hA, -, -⟩ := Comparison.exists_union_markedDiffeo D.source
    (connectedComponent z) ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let ι : C(A.surface.carrier, D.source.surface.carrier) :=
    ⟨fun w => F.1 (Sum.inl w), F.1.continuous.comp continuous_inl⟩
  have hemb : IsOpenEmbedding ι :=
    F.1.toHomeomorph.isOpenEmbedding.comp IsOpenEmbedding.inl
  have : ConnectedSpace A.surface.carrier := by
    have hconn : IsConnected (range ι) :=
      (show range ι = connectedComponent z from hA).symm ▸ isConnected_connectedComponent
    rw [← image_univ] at hconn
    obtain ⟨_, w₀, -, -⟩ := hconn.nonempty
    exact connectedSpace_iff_univ.2 ⟨⟨w₀, mem_univ _⟩,
      hemb.isInducing.isPreconnected_image.1 hconn.isPreconnected⟩
  have hmem : ∀ t, γ t ∈ range ι := fun t => hA.ge
    ((isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩
      (mem_range_self t))
  choose w hw using hmem
  let γ' : Path (w 0) (w 0) :=
    { toFun := w
      continuous_toFun := hemb.isInducing.continuous_iff.2
        (by convert γ.continuous using 1; exact funext hw)
      source' := rfl
      target' := hemb.injective (by rw [hw, hw, γ.source, γ.target]) }
  have hne : singularCohomologyB.map ℤ ℤ 1 ι a ≠ 0 := fun h0 => hz <| by
    have h := congrArg (singularCohomologyB.evalLoop ℤ ℤ γ') h0
    rw [map_zero, singularCohomologyB.evalLoop_map] at h
    obtain ⟨θ, rfl⟩ := singularCohomologyB.exists_mk_eq a
    rw [singularCohomologyB.evalLoop_mk] at h ⊢
    rwa [show γ = (γ'.map ι.continuous).cast ((hw 0).trans γ.source).symm
      ((hw 0).trans γ.source).symm from Path.ext (funext fun t => (hw t).symm), ofPath_cast]
  obtain ⟨g, hg⟩ := exists_circleMap_no_lift hne
  obtain ⟨η, hη, hηc⟩ := exists_nonseparating_curve g hg
    (D.source.points.finite_toSet.preimage hemb.injective.injOn)
  have hder : ∀ w : A.surface.carrier,
      Bijective (mfderiv (𝓡 2) (𝓡 2) (⇑F.1 ∘ Sum.inl) w) := fun w =>
    (Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2) F.1 w) ▸
      (F.1.isLocalDiffeomorph _).bijective_mfderiv (by simp)
  let ν : Port.SimpleClosedCurve (𝓡 2) D.source.surface.carrier :=
    { toFun := fun t => ι (η.toFun t)
      contMDiff_toFun := (F.1.contMDiff.comp ContMDiff.inl).comp η.contMDiff_toFun
      periodic := fun t => congrArg ι (η.periodic t)
      injective_mod := fun s t h => η.injective_mod s t (hemb.injective h)
      immersion := fun t h0 => η.immersion t <| by
        rw [show (fun s => ι (η.toFun s)) = (⇑F.1 ∘ Sum.inl) ∘ η.toFun from rfl,
          mfderiv_comp t ((F.1.contMDiff.comp ContMDiff.inl).mdifferentiableAt (by simp))
            (η.contMDiff_toFun.mdifferentiableAt (by simp))] at h0
        refine (hder (η.toFun t)).1 ?_
        rw [map_zero]
        exact h0 }
  have hν : ν.range = ι '' η.range := range_comp ι η.toFun
  refine exists_surfaceCut_of_curve D ν (fun y hy hyP => ?_) fun x => ?_
  · obtain ⟨t, rfl⟩ := hy
    exact hη ⟨t, rfl⟩ hyP
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  refine Manifold.isPreconnected_diff_finite (I := 𝓡 2) hdim
    (isOpen_connectedComponent.sdiff ν.isCompact_range.isClosed) ?_
    (fun _ _ => BoundarylessManifold.isInteriorPoint) D.source.points.finite_toSet
  by_cases hx : z ∈ connectedComponent x
  · rw [connectedComponent_eq hx, ← hA, show range (⇑F.1 ∘ Sum.inl) = ι '' univ from
      image_univ.symm, hν, ← image_sdiff hemb.injective, ← compl_eq_univ_sdiff]
    exact hηc.image ι ι.continuous.continuousOn
  · rw [Disjoint.sdiff_eq_left]
    · exact isPreconnected_connectedComponent
    · rw [hν, disjoint_left]
      rintro y hy ⟨u, -, rfl⟩
      exact hx ((connectedComponent_eq hy).symm ▸ connectedComponent_eq (hA.le ⟨u, rfl⟩) ▸
        mem_connectedComponent)

end FarTopology.ConformalBlocks

end
