import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerRegions
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.PolygonCriterion
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne.CentreSides

/-!
# A region with one face is a disc

If every circle is crossed and each part off the alpha circles has a base point, a region whose
darts form one face is an open disc: in the spheres got by capping along the alpha circles its
boundary is connected, being made of beta edges and centres, so its complement is connected.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.nonempty_homeomorph_ball_of_sameFace`;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.hasPolygonRegions_of_sameFace`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o}

omit [T2Space S] in
theorem SphereFilling.isPreconnected_image (D : F.SphereFilling) {A : Set S}
    (hA : A ⊆ H.alphaUnionᶜ) (hc : IsPreconnected A) : IsPreconnected (D.toFun '' A) :=
  hc.image _ (D.continuousOn_toFun.mono hA)

/-- The open beta edge of a dart, with its two centres as limits. -/
theorem SphereFilling.exists_edge_set (D : F.SphereFilling) (d : H.Dart) :
    ∃ A : Set S, A ⊆ H.betaUnion ∩ H.alphaUnionᶜ ∧ IsPreconnected (D.toFun '' A) ∧
      D.centre (F.sideOf true d) ∈ closure (D.toFun '' A) ∧
      D.centre (F.sideOf true (F.edgeStep false d)) ∈ closure (D.toFun '' A) ∧
      ∀ i u v, F.OnEdge false i u v d → F.core false i u ∈ A := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd'⟩ := joined_edgeStep (F := F) false d
  set I := {u : ℝ | 0 < sgn σ * (u - t) ∧ 0 < sgn σ * (t' - u)}
  have hI : IsPreconnected I := by
    refine OrdConnected.isPreconnected ⟨fun x hx y hy w hw => ?_⟩
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := hy
    cases σ <;> simp only [I, mem_ofPred_eq, sgn_true, sgn_false, mem_Icc] at * <;>
      constructor <;> linarith [hw.1, hw.2]
  set A := (fun u => F.core false i u) '' I
  have hA : A ⊆ H.betaUnion ∩ H.alphaUnionᶜ := by
    rintro _ ⟨u, ⟨h1, h2⟩, rfl⟩
    exact ⟨F.core_mem_circleUnion false i u,
      fun hh => hfree u h1 h2 ((mem_crossings_iff false).2 ⟨F.core_mem_circleUnion false i u, hh⟩)⟩
  refine ⟨A, hA, D.isPreconnected_image (hA.trans inter_subset_right) (hI.image _
    ((F.continuous_band false i).comp (Continuous.prodMk_left 0)).continuousOn), ?_, ?_,
    fun i₀ u₀ v₀ hon => ?_⟩
  · refine mem_closure_of_tendsto (D.tendsto_beta hd) ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with w hw
    refine ⟨_, ⟨t + sgn σ * w, ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · rw [add_sub_cancel_left, ← mul_assoc, sgn_mul_self, one_mul]
      exact hw.1
    · rw [← sub_sub, mul_sub, ← mul_assoc, sgn_mul_self, one_mul]
      linarith [hw.2]
  · refine mem_closure_of_tendsto (D.tendsto_beta hd') ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with w hw
    have hw2 := hw.2
    refine ⟨_, ⟨t' + sgn (!σ) * w, ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · cases σ <;> simp at hw2 ⊢ <;> linarith
    · cases σ <;> simp [hw.1]
  · obtain ⟨hu₀, t₀, σ₀, hlt₀, hfree₀, hd₀⟩ := hon
    obtain ⟨rfl, rfl, -, n, rfl⟩ := hd.rep_eq hd₀
    refine ⟨u₀ - n, ⟨by linarith, ?_⟩, ?_⟩
    · by_contra! hle
      have htn : t' + n ∈ F.times false i₀ := (F.times_add_int n).2 hd'.mem_times
      rcases lt_or_eq_of_le (show sgn σ₀ * (t' + n) ≤ sgn σ₀ * u₀ by linarith) with h | h
      · exact hfree₀ (t' + n) (by linarith) (by linarith) htn
      · exact hu₀ (mul_left_cancel₀ (by cases σ₀ <;> simp) h ▸ htn)
    · show F.band false i₀ (u₀ - n, 0) = F.band false i₀ (u₀, 0)
      rw [← F.band_add_int false i₀ (u₀ - n) 0 n, sub_add_cancel]

variable [CompactSpace S]

/-- If each part off the alpha circles has a base point and all circles are crossed, a region
whose darts form one face is a disc. -/
theorem nonempty_homeomorph_ball_of_sameFace {g : ℕ} (hS : IsSurfaceOfType g 0 S)
    (hmk : m + 1 = g + k) (hm : 0 < m)
    (hbase : ∀ z ∉ H.alphaUnion, ∃ i, H.base i ∈ connectedComponentIn H.alphaUnionᶜ z)
    (hne : ∀ a i, (F.times a i).Nonempty) {R : H.Region}
    (hface : ∀ d d', dartRegion F.isTransverse d = R → dartRegion F.isTransverse d' = R →
      F.SameFace d d') :
    Nonempty (H.regionSet R ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨D⟩ := F.nonempty_sphereFilling hS hmk hbase
  have := hS.connectedSpace
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) D.surface.carrier
  have hRα : H.regionSet R ⊆ H.alphaUnionᶜ := fun z hz =>
    ((mem_complement_iff true).1 (regionSet_subset_complement R hz)).1
  obtain ⟨⟨z₀, hz₀c⟩, hz₀R⟩ := ConnectedComponents.surjective_coe R
  have hz₀ : z₀ ∈ H.regionSet R := mem_regionSet.2 ⟨hz₀c, hz₀R⟩
  have hRo : IsOpen (H.regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hz₀]
    exact F.isOpen_complement.connectedComponentIn
  have hRc : IsPreconnected (H.regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hz₀]
    exact isPreconnected_connectedComponentIn
  set Z := range D.centre
  have hZo : IsOpen Zᶜ := (finite_range D.centre).isClosed.isOpen_compl
  set U := D.toFun '' H.regionSet R
  have hUeq : U = Zᶜ ∩ D.invFun ⁻¹' H.regionSet R := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨D.mapsTo_toFun (hRα hx), show D.invFun (D.toFun x) ∈ _ by
        rwa [D.leftInvOn (hRα hx)]⟩
    · exact fun ⟨hy, hx⟩ => ⟨_, hx, D.rightInvOn hy⟩
  have hUo : IsOpen U := hUeq ▸ D.continuousOn_invFun.isOpen_inter_preimage hZo hRo
  have hUc : IsPreconnected U := D.isPreconnected_image hRα hRc
  set Y := connectedComponent (D.toFun z₀)
  have hUY : U ⊆ Y := hUc.subset_connectedComponent ⟨z₀, hz₀, rfl⟩
  have hclY : closure U ⊆ Y := closure_minimal hUY isClosed_connectedComponent
  -- the boundary pieces
  choose A hA hAc hA₁ hA₂ hAon using D.exists_edge_set
  let P : H.Dart → Set D.surface.carrier := fun d =>
    insert (D.centre (F.sideOf true d))
      (insert (D.centre (F.sideOf true (F.edgeStep false d))) (D.toFun '' A d))
  have hPc : ∀ d, IsPreconnected (P d) := fun d => (hAc d).subset_closure
    ((subset_insert _ _).trans (subset_insert _ _))
    (insert_subset (hA₁ d) (insert_subset (hA₂ d) subset_closure))
  let ι := {d : H.Dart // dartRegion F.isTransverse d = R}
  set G := ⋃ d : ι, P d.1
  have hGU : G ⊆ Uᶜ := iUnion_subset fun d => by
    refine insert_subset ?_ (insert_subset ?_ ?_)
    · exact fun h => (hUeq.subset h).1 (mem_range_self _)
    · exact fun h => (hUeq.subset h).1 (mem_range_self _)
    · rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
      have := D.leftInvOn.injOn (hRα hx') (hA d.1 hx).2 he
      subst this
      exact ((mem_complement_iff false).1 (regionSet_subset_complement R hx')).1 (hA d.1 hx).1
  have hdart : ∀ y ∈ closure U, y ∉ U → y ∈ G := by
    intro y hy hyU
    by_cases hyZ : y ∈ Z
    · obtain ⟨⟨j, b⟩, rfl⟩ := hyZ
      obtain ⟨d, hd, hs⟩ := D.exists_dart_of_mem_closure (hne true j) hy
      exact mem_iUnion.2 ⟨⟨d, hd⟩, Or.inl (hs ▸ rfl)⟩
    have hx : D.invFun y ∈ closure (H.regionSet R) := by
      refine closure_mono ?_ ((D.continuousOn_invFun.continuousAt (hZo.mem_nhds hyZ))
        |>.continuousWithinAt.mem_closure_image hy)
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [D.leftInvOn (hRα hx)]
    have hxc : D.invFun y ∉ H.complement := fun h =>
      hyU ⟨_, F.mem_regionSet_of_mem_closure h hx, D.rightInvOn hyZ⟩
    have hxα := D.mapsTo_invFun hyZ
    have hxβ : D.invFun y ∈ H.betaUnion := by
      by_contra h
      exact hxc fun h' => h'.elim hxα h
    obtain ⟨i, u, hu⟩ := F.exists_core_eq (a := false) hxβ
    have hut : u ∉ F.times false i := fun h => hxα (hu ▸ h.1)
    obtain ⟨v, hv⟩ := F.exists_sideMem_of_mem_closure hut (hu ▸ hx)
    obtain ⟨d, hd⟩ := F.exists_onEdge hut (hne false i) v
    refine mem_iUnion.2 ⟨⟨d, F.sideMem_unique hd.dartRegion hv⟩, Or.inr (Or.inr ?_)⟩
    exact ⟨_, hAon d i u v hd, by rw [hu, D.rightInvOn hyZ]⟩
  -- the boundary is not empty
  obtain ⟨g₀, hg₀⟩ : G.Nonempty := by
    by_contra hG
    have hsub : closure U ⊆ U := fun y hy => by_contra fun h => hG ⟨y, hdart y hy h⟩
    have hcl : IsClosed (H.regionSet R) := by
      refine IsCompact.isClosed ?_
      have h : H.regionSet R = D.invFun '' U := by
        rw [image_image]
        exact Subset.antisymm (fun x hx => ⟨x, hx, D.leftInvOn (hRα hx)⟩)
          (by rintro _ ⟨x, hx, rfl⟩
              show D.invFun (D.toFun x) ∈ _
              rwa [D.leftInvOn (hRα hx)])
      rw [h]
      refine IsCompact.image_of_continuousOn ?_
        (D.continuousOn_invFun.mono (hUeq.subset.trans inter_subset_left))
      rw [← subset_antisymm hsub subset_closure]
      exact isClosed_closure.isCompact
    have huniv := IsClopen.eq_univ ⟨hcl, hRo⟩ ⟨z₀, hz₀⟩
    obtain ⟨t, ht⟩ := hne true ⟨0, hm⟩
    exact hRα (huniv ▸ mem_univ _) ht.1
  have hGc : IsPreconnected G := by
    refine IsPreconnected.iUnion_of_reflTransGen (fun d => hPc d.1) fun d e => ?_
    have key := (hface d.1 e.1 d.2 e.2).mem_iff
      (T := {x | ∃ h : dartRegion F.isTransverse x = R, Relation.ReflTransGen
        (fun a b : ι => (P a.1 ∩ P b.1).Nonempty) d ⟨x, h⟩}) (fun a x ⟨hx, hr⟩ =>
          ⟨(dartRegion_edgeStep a x).trans hx, hr.tail ?_⟩)
    · exact (key.1 ⟨d.2, Relation.ReflTransGen.refl⟩).choose_spec
    · cases a
      · exact ⟨_, Or.inr (Or.inl rfl), Or.inl rfl⟩
      · refine ⟨_, Or.inl rfl, Or.inl ?_⟩
        rw [sideOf_edgeStep]
  have hGY : G ⊆ Y := iUnion_subset fun d => by
    have hc : D.centre (F.sideOf true d.1) ∈ Y := hclY (by
      have h := D.centre_mem_closure d.1
      rwa [d.2] at h)
    have hYeq : Y = connectedComponent (D.centre (F.sideOf true d.1)) := connectedComponent_eq hc
    rw [hYeq]
    exact (hPc d.1).subset_connectedComponent (Or.inl rfl)
  -- the complement in the sphere
  have hYU : IsPreconnected (Y \ U) := by
    refine isPreconnected_of_forall g₀ fun y hy => ?_
    by_cases hcl : y ∈ closure U
    · exact ⟨G, fun w hw => ⟨hGY hw, hGU hw⟩, hg₀, hdart y hcl hy.2, hGc⟩
    set W := (closure U)ᶜ ∩ Y
    have hWo : IsOpen W := isClosed_closure.isOpen_compl.inter isOpen_connectedComponent
    set C := connectedComponentIn W y
    have hCo : IsOpen C := hWo.connectedComponentIn
    have hyC : y ∈ C := mem_connectedComponentIn ⟨hcl, hy.1⟩
    have hCY : closure C ⊆ Y \ U := fun w hw => ⟨closure_minimal
      ((connectedComponentIn_subset _ _).trans inter_subset_right) isClosed_connectedComponent hw,
      fun hwU => by
        obtain ⟨v, hvU, hvC⟩ := mem_closure_iff.1 hw U hUo hwU
        exact (connectedComponentIn_subset _ _ hvC).1 (subset_closure hvU)⟩
    obtain ⟨w, hw, hwU⟩ : (closure C ∩ closure U).Nonempty := by
      by_contra hemp
      have hCcl : IsClosed C := by
        refine isClosed_of_closure_subset fun w hw => ?_
        have hwW : w ∈ W := ⟨fun h => hemp ⟨w, hw, h⟩, (hCY hw).1⟩
        obtain ⟨v, hv, hvC⟩ := mem_closure_iff.1 hw _ hWo.connectedComponentIn
          (mem_connectedComponentIn hwW)
        show w ∈ connectedComponentIn W y
        rw [connectedComponentIn_eq hvC, ← connectedComponentIn_eq hv]
        exact mem_connectedComponentIn hwW
      have hYC : Y ⊆ C := by
        have h := (IsClopen.connectedComponent_subset ⟨hCcl, hCo⟩ hyC)
        rwa [← connectedComponent_eq hy.1] at h
      exact (connectedComponentIn_subset W y (hYC mem_connectedComponent)).1
        (subset_closure ⟨z₀, hz₀, rfl⟩)
    refine ⟨G ∪ closure C, union_subset (fun w hw => ⟨hGY hw, hGU hw⟩) hCY, Or.inl hg₀,
      Or.inr (subset_closure hyC), hGc.union w (hdart w hwU (hCY hw).2) hw ?_⟩
    exact isPreconnected_connectedComponentIn.closure
  obtain ⟨e⟩ := D.nonempty_sphere (D.toFun z₀)
  set U' : Set Y := Subtype.val ⁻¹' U
  have himg : Subtype.val '' U' = U :=
    image_preimage_eq_of_subset (hUY.trans Subtype.range_coe.ge)
  obtain ⟨φ⟩ := nonempty_homeomorph_ball_of_isPreconnected_compl e (U := U')
    (hUo.preimage continuous_subtype_val)
    ⟨⟨⟨_, hUY ⟨z₀, hz₀, rfl⟩⟩, z₀, hz₀, rfl⟩,
      Topology.IsInducing.subtypeVal.isPreconnected_image.1 (himg ▸ hUc)⟩
    ⟨⟨g₀, hGY hg₀⟩, hGU hg₀⟩
    (Topology.IsInducing.subtypeVal.isPreconnected_image.1 (by
      rw [← preimage_compl, Subtype.image_preimage_coe]
      exact hYU))
  let θ : H.regionSet R ≃ₜ U' :=
    { toFun := fun x => ⟨⟨D.toFun x, hUY ⟨x, x.2, rfl⟩⟩, x, x.2, rfl⟩
      invFun := fun y => ⟨D.invFun y.1.1, (hUeq.subset y.2).2⟩
      left_inv := fun x => Subtype.ext (D.leftInvOn (hRα x.2))
      right_inv := fun y => Subtype.ext (Subtype.ext (D.rightInvOn (hUeq.subset y.2).1))
      continuous_toFun :=
        (((D.continuousOn_toFun.mono hRα).domRestrict).subtype_mk _).subtype_mk _
      continuous_invFun :=
        (D.continuousOn_invFun.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun y => (hUeq.subset y.2).1).subtype_mk _ }
  exact ⟨θ.trans φ⟩

/-- If all circles are crossed, each part off the alpha circles has a base point and each region
has one face, all regions are polygons. -/
theorem hasPolygonRegions_of_sameFace {g : ℕ} (hS : IsSurfaceOfType g 0 S)
    (hmk : m + 1 = g + k) (hm : 0 < m)
    (hbase : ∀ z ∉ H.alphaUnion, ∃ i, H.base i ∈ connectedComponentIn H.alphaUnionᶜ z)
    (hne : ∀ a i, (F.times a i).Nonempty)
    (hface : ∀ d d', dartRegion F.isTransverse d = dartRegion F.isTransverse d' →
      F.SameFace d d') : H.HasPolygonRegions o :=
  F.hasPolygonRegions_of_isDisc (fun _ => nonempty_homeomorph_ball_of_sameFace hS hmk hm hbase hne
    fun d d' h h' => hface d d' (h.trans h'.symm)) hne

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
