/-
A least copy has no shortcuts.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.SimplyConnected
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.BandRim
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.CuspModel
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Returns
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.Copies
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.RimSlide

/-!
# Least copies have no shortcuts

If returning arcs of the boundary close up, a shortcut along the frontier of the cusp part cuts off
a bigon. Sliding the rim across it moves one rim circle only, one that leaves the cusp part, and
lowers the number of crossings with the frontier. So the copy was not least.

## Main results

* `Manifold3.Hyperbolisation.ncard_rims_outside_image_le`: moving one outer circle adds none.
* `Manifold3.Hyperbolisation.IsCopy.hasNoShortcut`: a least copy has no shortcuts.
-/

noncomputable section

open Set Metric Function Topology Filter TopManifold
open NormalSurfaces.Haken.Hierarchy (rims rimsOutside)
open scoped Real unitInterval

namespace Manifold3.Hyperbolisation

variable {M : Type} [TopologicalSpace M]

/-- A homeomorphism that fixes the rim circles inside a part of the boundary does not add circles
outside it. -/
theorem ncard_rims_outside_image_le {S K : Set M} (e : M ≃ₜ M)
    (he : e '' Canon.manifoldBoundary 3 M = Canon.manifoldBoundary 3 M)
    (hfin : (rims S).Finite) (hfix : ∀ R ∈ rims S, R ⊆ K → e '' R = R) :
    rimsOutside K (e '' S) ≤ rimsOutside K S := by
  have himg : ∀ R ∈ rims (e '' S), ∃ R₀ ∈ rims S, e '' R₀ = R := by
    rintro _ ⟨y, ⟨⟨x, hx, rfl⟩, hy⟩, rfl⟩
    obtain ⟨x', hx', hxx⟩ := he.ge hy
    obtain rfl := e.injective hxx
    refine ⟨_, ⟨x', ⟨hx, hx'⟩, rfl⟩, ?_⟩
    rw [e.image_connectedComponentIn (s := S ∩ Canon.manifoldBoundary 3 M) ⟨hx, hx'⟩,
      image_inter e.injective, he]
  refine (ncard_le_ncard (t := (e '' ·) '' {R ∈ rims S | ¬ R ⊆ K}) ?_
    ((hfin.sep _).image _)).trans (ncard_image_le (hfin.sep _))
  rintro R ⟨hR, hRK⟩
  obtain ⟨R₀, hR₀, rfl⟩ := himg R hR
  exact ⟨R₀, ⟨hR₀, fun h => hRK ((hfix R₀ hR₀ h).le.trans h)⟩, rfl⟩

variable {Inv : LevelProperty} {X : Type} [TopologicalSpace X] {d : LevelDatum Inv X} {T : Set X}
  {S H : Set d.E}

/-- **A least copy has no shortcuts.** -/
theorem IsCopy.hasNoShortcut (h : IsCopy d T S H)
    (hmin : copyComplexity d T = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)))
    (hconn : IsConnected d.carrier) (C : Canon.TwoSidedCut d.carrier)
    (hC : C.surface = Subtype.val ⁻¹' S) (hR : IsRimmedCut C (boundary 3 d.carrier))
    {Q : Set d.carrier}
    (hQ : Q = Subtype.val ⁻¹' (d.cusp ∩ outerBoundary d.carrier d.cusp))
    (hQK : Q = Subtype.val ⁻¹' d.cusp ∩
      closure (boundary 3 d.carrier \ Subtype.val ⁻¹' d.cusp))
    (hF : IsFrontierCrossing C Q) (hcases : HasCuspCases (Subtype.val ⁻¹' d.cusp) Q)
    (hL : d.sides ⊆ d.cusp ∩ outerBoundary d.carrier d.cusp)
    (hret : HasReturningArcs C.surface (boundary 3 d.carrier)) :
    HasNoShortcut C.surface Q := by
  by_contra hnot
  have hA : IsCompact d.carrier :=
    Canon.GluingSpines.isCompact_of_isCompactPolyhedron d.level.isCompactPolyhedron
  have : CompactSpace d.carrier := isCompact_iff_compactSpace.1 hA
  have : ConnectedSpace d.carrier := isConnected_iff_connectedSpace.1 hconn
  have hM := d.level.isManifold
  have : LocallyPathConnectedSpace d.carrier := hM.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace d.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hS₂ : IsTopologicalManifold 2 C.surface := hC.symm ▸ h.band.witness.2.2.2.1
  have : LocallyPathConnectedSpace C.surface := hS₂.toOther.locallyPathConnectedSpace
  have hbd : boundary 3 d.carrier = Canon.manifoldBoundary 3 d.carrier :=
    boundary_eq_other_of_other hM.toOther
  have hX : Canon.HasPlaneCharts (boundary 3 d.carrier) := by
    rw [hbd]
    exact Canon.DehnLemma.hasPlaneCharts_manifoldBoundary hM.toOther
  have hchart : ∀ x : boundary 3 d.carrier,
      ∃ e : OpenPartialHomeomorph (boundary 3 d.carrier) ℂ, x ∈ e.source := hX
  have hKB : (Subtype.val ⁻¹' d.cusp : Set d.carrier) ⊆ boundary 3 d.carrier := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := d.level.cusp_subset hz
    exact Subtype.ext hwz ▸ hw
  obtain ⟨G, a, b, δ, β, hG, hGs, hGd, hδi, hβi, hδQ, hend, hβS⟩ := exists_bigon_of_shortcut
    (IsSplitting.exists_nhds_loops_null hM) hR ((hQK.le.trans inter_subset_left).trans hKB) hF hret
    hX hnot
  -- the bigon in the vector space
  let G' : ℂ → d.E := fun z => ((G z : d.carrier) : d.E)
  have hbval : Injective fun x : boundary 3 d.carrier => ((x : d.carrier) : d.E) :=
    Subtype.val_injective.comp Subtype.val_injective
  have harc : ∀ {x y : boundary 3 d.carrier} (γ : Path x y), Injective γ →
      Jordan.IsArc (range fun s => ((γ s : d.carrier) : d.E)) ((x : d.carrier) : d.E)
        ((y : d.carrier) : d.E) := fun {x y} γ hγ => by
    refine ⟨fun t => ((γ.extend t : d.carrier) : d.E), (by fun_prop : Continuous _).continuousOn,
      fun s hs t ht hst => ?_, Subset.antisymm ?_ ?_, by simp, by simp⟩
    · have := hbval hst
      rw [Path.extend_apply _ hs, Path.extend_apply _ ht] at this
      exact congrArg Subtype.val (hγ this)
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, by simp only [Path.extend_apply _ ht]⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨t, t.2, by simp only [Path.extend_apply _ t.2, Subtype.coe_eta]⟩
  have hαS : range (fun s => ((β.symm s : d.carrier) : d.E)) ⊆ S := by
    rintro _ ⟨s, rfl⟩
    exact hC.le (hβS _)
  have hδQ' : range (fun s => ((δ s : d.carrier) : d.E)) ⊆
      d.cusp ∩ outerBoundary d.carrier d.cusp := by
    rintro _ ⟨s, rfl⟩
    exact hQ.le (hδQ s)
  have haS : (a : d.carrier) ∈ C.surface := by simpa using hβS 1
  have hbS : (b : d.carrier) ∈ C.surface := by simpa using hβS 0
  have hδS : range (fun s => ((δ s : d.carrier) : d.E)) ∩ S =
      {((a : d.carrier) : d.E), ((b : d.carrier) : d.E)} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, rfl⟩, hs⟩
      rcases hend s (hC.ge hs) with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
    · rintro _ (rfl | rfl)
      · exact ⟨⟨0, by simp⟩, hC.le haS⟩
      · exact ⟨⟨1, by simp⟩, hC.le hbS⟩
  have hball : Disjoint (G' '' ball 0 1) S := disjoint_left.2 fun _ ⟨z, hz, hzy⟩ hy =>
    hGd.le_bot ⟨mem_image_of_mem G hz, hC.ge (show (G z : d.carrier) ∈ Subtype.val ⁻¹' S from
      (hzy ▸ hy : G' z ∈ S))⟩
  have hline : ∀ x ∈ d.cusp ∩ outerBoundary d.carrier d.cusp, ∃ γ : ℝ → d.E,
      ContinuousOn γ (Icc (-1) 1) ∧ InjOn γ (Icc (-1) 1) ∧ γ 0 = x ∧
        γ '' Icc (-1) 1 ⊆ d.cusp ∩ outerBoundary d.carrier d.cusp ∧
        ∀ᶠ y in 𝓝[d.cusp ∩ outerBoundary d.carrier d.cusp] x, y ∈ γ '' Ioo (-1) 1 := by
    intro x hx
    obtain ⟨w, -, rfl⟩ := d.level.cusp_subset hx.1
    obtain ⟨c, hc, hcr, U, hU, hcU⟩ := hF.circle w (hQ.ge hx)
    obtain ⟨u, hu⟩ := hcr.ge (mem_connectedComponentIn (hQ.ge hx))
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    refine ⟨fun t => (c (Circle.exp (θ + t)) : d.E), (continuous_subtype_val.comp
      (hc.continuous.comp (by fun_prop))).continuousOn, fun s hs t ht hst => ?_,
      by simp [hu], ?_, ?_⟩
    · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hc.injective (Subtype.ext hst))
      have hπ := Real.two_le_pi
      have h1 : (k : ℝ) < 1 := by nlinarith [hs.2, ht.1]
      have h2 : (-1 : ℝ) < k := by nlinarith [hs.1, ht.2]
      have : k < 1 := by exact_mod_cast h1
      have : -1 < k := by exact_mod_cast h2
      obtain rfl : k = 0 := by omega
      simpa using hk
    · rintro _ ⟨t, -, rfl⟩
      exact hQ.le (hcU.le (mem_range_self _)).1
    · obtain ⟨O, hO, hOV⟩ := hc.isInducing.isOpen_iff.1
        (isOpenMap_circleExp _ (isOpen_Ioo (a := θ - 1) (b := θ + 1)))
      obtain ⟨O', hO', hOO⟩ := isOpen_induced_iff.1 (hO.inter hU)
      have hwO : w ∈ O ∩ U := by
        refine ⟨?_, ?_⟩
        · rw [← hu]
          exact (Set.ext_iff.1 hOV (Circle.exp θ)).2 ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩
        · rw [← hu]
          exact (hcU.le (mem_range_self _)).2
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds
        (show (w : d.E) ∈ O' from hOO.ge hwO)), self_mem_nhdsWithin] with y hy hyQ
      obtain ⟨y, -, rfl⟩ := d.level.cusp_subset hyQ.1
      obtain ⟨hyO, hyU⟩ := hOO.le hy
      obtain ⟨v, rfl⟩ := hcU.ge ⟨hQ.ge hyQ, hyU⟩
      obtain ⟨s, hs, rfl⟩ := (Set.ext_iff.1 hOV v).1 hyO
      exact ⟨s - θ, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp⟩
  obtain ⟨f, hf, -, hfP, hfQ, hfL, -, hlt, hfix⟩ := exists_slide_of_bigon
    d.level.isCompactPolyhedron hM
    h.band d.level.graph d.level.graph_subset h.transverse
    (d.level.graph.mono d.level.isCompactPolyhedron_frontier d.level.frontier_subset)
    (inter_subset_left.trans d.level.cusp_subset) h.transverse_frontier hline
    (G := G') (continuous_subtype_val.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn hG.continuousOn))
    (fun z hz z' hz' hzz => hG.injOn hz hz' (hbval hzz))
    (fun z _ => ⟨_, (G z).2, rfl⟩) (harc β.symm fun s t hst => by
      simpa using hβi hst) (harc δ hδi)
    (by
      rw [show G' = (fun x : boundary 3 d.carrier => ((x : d.carrier) : d.E)) ∘ G from rfl,
        image_comp, hGs, image_union, ← range_comp, ← range_comp, union_comm]
      congr 1
      rw [range_comp, ← Path.symm_range β, ← range_comp]
      rfl)
    hαS hδQ' hδS hball isOpen_univ (mapsTo_univ _ _)
  -- the moved copy is lighter
  refine not_lt.2 (h.cutWeight_le_piecewiseAffine hmin hf hfP hfQ
    (hfL _ hL h.transverse_sides)) ?_
  obtain ⟨-, e, he, heS⟩ := h.band.image d.level.isCompactPolyhedron hf hM
  have heB : e '' boundary 3 d.carrier = boundary 3 d.carrier := image_boundary e
  have hcl : IsCompact (C.surface ∩ boundary 3 d.carrier) :=
    C.isCompact.inter_right (isClosed_boundary_of_forall_exists_chart hM.toOther.exists_chart)
  have hfin : (rims (Subtype.val ⁻¹' S : Set d.carrier)).Finite := by
    choose c hc hcr U hU hcU using hR.circle
    obtain ⟨t, ht⟩ := hcl.elim_finite_subcover
      (fun z : ↥(C.surface ∩ boundary 3 d.carrier) => U z z.2) (fun z => hU z z.2)
      fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩,
        ((hcU z hz).le ((hcr z hz).ge (mem_connectedComponentIn hz))).2⟩
    refine (t.finite_toSet.image fun z : ↥(C.surface ∩ boundary 3 d.carrier) =>
      connectedComponentIn (C.surface ∩ boundary 3 d.carrier) z).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← hC, ← hbd] at hx ⊢
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨z, hz, connectedComponentIn_eq ((hcr z z.2).le ((hcU z z.2).ge ⟨hx, hxz⟩))⟩
  have hkeep : ∀ R ∈ rims (Subtype.val ⁻¹' S : Set d.carrier),
      R ⊆ Subtype.val ⁻¹' d.cusp → e '' R = R := by
    rintro _ ⟨x, hx, rfl⟩ hin
    rw [← hC, ← hbd] at hx hin ⊢
    set R := connectedComponentIn (C.surface ∩ boundary 3 d.carrier) x
    have hRsub : R ⊆ C.surface ∩ boundary 3 d.carrier := connectedComponentIn_subset _ _
    by_cases hmeet : ∃ z ∈ closedBall (0 : ℂ) 1, (G z : d.carrier) ∈ R
    · -- the moved circle leaves the cusp part where it meets the frontier
      exfalso
      obtain ⟨z, hz, hzR⟩ := hmeet
      have hzβ : G z ∈ range β := by
        rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt' | heq
        · exact absurd ⟨mem_image_of_mem G (mem_ball_zero_iff.2 hlt'), (hRsub hzR).1⟩
            (hGd.le_bot ·)
        · rcases hGs.le (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 heq)) with ⟨s, hs⟩ | h'
          · rcases hend s (hs ▸ (hRsub hzR).1) with rfl | rfl
            · exact ⟨1, β.target.trans (δ.source.symm.trans hs)⟩
            · exact ⟨0, β.source.trans (δ.target.symm.trans hs)⟩
          · exact h'
      have haR : (a : d.carrier) ∈ R := by
        obtain ⟨s, hs⟩ := hzβ
        have hsub := (isPreconnected_range (continuous_subtype_val.comp β.continuous)
          ).subset_connectedComponentIn (x := (G z : d.carrier))
          (F := C.surface ∩ boundary 3 d.carrier) ⟨s, congrArg Subtype.val hs⟩
          (range_subset_iff.2 fun s => ⟨hβS s, (β s).2⟩)
          ⟨1, show ((β 1 : boundary 3 d.carrier) : d.carrier) = a by rw [β.target]⟩
        rwa [← connectedComponentIn_eq hzR] at hsub
      have haQ : (a : d.carrier) ∈ Q := by simpa using hδQ 0
      obtain ⟨c, -, hcr, U, hU, hcU⟩ := hR.circle x hx
      obtain ⟨-, hout⟩ := mem_closure_of_both_sides hchart
        ((Canon.GluingSpines.isCompact_of_isCompactPolyhedron d.level.cusp).isClosed.preimage
          continuous_subtype_val) hKB hQK hF ⟨haQ, haS⟩
        (hcases.mem_closure_inner (hQK.le haQ).1 haQ)
      obtain ⟨y, hyU, hy, hyK⟩ := mem_closure_iff.1 hout U hU
        ((hcU.le (hcr.ge haR)).2)
      exact hyK (hin (hcr.le (hcU.ge ⟨hy, hyU⟩)))
    · refine (Subtype.val_injective.image_injective ?_)
      ext y
      have hid : ∀ w ∈ R, (e w : d.E) = w := fun w hw => by
        rw [he]
        refine hfix _ ⟨hC.le (hRsub hw).1, w, (hRsub hw).2, rfl⟩ (disjoint_left.2 ?_)
        rintro q hq ⟨z, hz, rfl⟩
        refine hmeet ⟨z, hz, ?_⟩
        show (G z : d.carrier) ∈ connectedComponentIn (C.surface ∩ boundary 3 d.carrier) x
        rw [connectedComponentIn_eq hw]
        -- components of the rim in the polyhedron and in the vector space
        have hsub : S ∩ setBoundary d.carrier ⊆
            range (Subtype.val : d.carrier → d.E) := fun y hy => by
          obtain ⟨y', -, rfl⟩ := hy.2
          exact mem_range_self _
        have hpre : IsPreconnected (Subtype.val ⁻¹'
            connectedComponentIn (S ∩ setBoundary d.carrier) (w : d.E) : Set d.carrier) := by
          rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset
            ((connectedComponentIn_subset _ _).trans hsub)]
          exact isPreconnected_connectedComponentIn
        refine hpre.subset_connectedComponentIn
          (mem_connectedComponentIn (F := S ∩ setBoundary d.carrier)
            ⟨hC.le (hRsub hw).1, w, (hRsub hw).2, rfl⟩) (fun y hy => ?_) hq
        obtain ⟨hyS, y', hy', hyy⟩ :=
          connectedComponentIn_subset (S ∩ setBoundary d.carrier) _ hy
        exact ⟨hC.ge hyS, Subtype.ext hyy ▸ hy'⟩
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, (hid w hw).symm⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨e w, mem_image_of_mem e hw, hid w hw⟩
  rw [cutWeight, cutWeight, Prod.Lex.toLex_lt_toLex, ← heS]
  have hle := ncard_rims_outside_image_le (K := Subtype.val ⁻¹' d.cusp) e
    (by rwa [← hbd]) hfin hkeep
  rcases hle.lt_or_eq with h' | h'
  · exact Or.inl h'
  · refine Or.inr ⟨h', ?_⟩
    rw [union_eq_left.2 hL]
    exact hlt

end Manifold3.Hyperbolisation

end
