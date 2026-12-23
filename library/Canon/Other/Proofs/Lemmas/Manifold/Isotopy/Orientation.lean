import Canon.Other.Proofs.Lemmas.Manifold.EuclideanPlane
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Embedded plane domains and isotopy

An embedded open set of the plane in an oriented surface is positive at a point when its chart
expression there has local degree one. A smooth embedding with a positive frame is positive,
positivity is unchanged along isotopies, and two positive parametrisations differ by a map of
local degree one.
-/

noncomputable section

open Filter Topology Metric Set Module
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]

/-- A map of the plane to an oriented surface is positive at `p`: in the chart at the image of `p`,
corrected by a linear map to the orientation there, its small circles wind once. -/
def PositivelyEmbeds (o : ManifoldOrientation (𝓡∂ 2) M) (γ : EuclideanPlane → M)
    (p : EuclideanPlane) : Prop :=
  ∃ L : EuclideanPlane ≃L[ℝ] EuclideanPlane,
    PreservesOrientation L.toLinearEquiv.toLinearMap (euclideanOrientation 2) (o.orient (γ p)) ∧
      HasLocalClass (fun v => L.symm (extChartAt (𝓡∂ 2) (γ p) (γ v))) p (sphereToPunctured 2)

variable {o : ManifoldOrientation (𝓡∂ 2) M} {γ : EuclideanPlane → M} {U : Set EuclideanPlane}
  {p : EuclideanPlane}

/-- Positivity is read equally well in any corrected chart compatible with the orientation. -/
theorem positivelyEmbeds_iff (hU : IsOpen U) (hp : p ∈ U) (hc : ContinuousOn γ U)
    (hi : InjOn γ U) {x : M} (hx : γ p ∈ (extChartAt (𝓡∂ 2) x).source)
    (hxo : PreservesOrientation (tangentCoordChange (𝓡∂ 2) (γ p) x (γ p)).toLinearMap
      (o.orient (γ p)) (o.orient x))
    {L' : EuclideanPlane ≃L[ℝ] EuclideanPlane}
    (hL' : PreservesOrientation L'.toLinearEquiv.toLinearMap (euclideanOrientation 2)
      (o.orient x)) :
    PositivelyEmbeds o γ p ↔
      HasLocalClass (fun v => L'.symm (extChartAt (𝓡∂ 2) x (γ v))) p (sphereToPunctured 2) := by
  suffices key : ∀ L : EuclideanPlane ≃L[ℝ] EuclideanPlane,
      PreservesOrientation L.toLinearEquiv.toLinearMap (euclideanOrientation 2) (o.orient (γ p)) →
      (HasLocalClass (fun v => L.symm (extChartAt (𝓡∂ 2) (γ p) (γ v))) p (sphereToPunctured 2) ↔
        HasLocalClass (fun v => L'.symm (extChartAt (𝓡∂ 2) x (γ v))) p (sphereToPunctured 2)) by
    refine ⟨fun ⟨L, hL, h⟩ => (key L hL).1 h, fun h => ?_⟩
    obtain ⟨L, hL⟩ := exists_preservesOrientation (euclideanOrientation 2) (o.orient (γ p))
    exact ⟨L, hL, (key L hL).2 h⟩
  intro L hL
  set e := extChartAt (𝓡∂ 2) (γ p)
  set e' := extChartAt (𝓡∂ 2) x
  let V := U ∩ γ ⁻¹' (e.source ∩ e'.source)
  have hV : IsOpen V := hc.isOpen_inter_preimage hU
    ((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _))
  have hpV : p ∈ V := ⟨hp, mem_extChartAt_source (γ p), hx⟩
  let f : EuclideanPlane → EuclideanPlane := fun v => L.symm (e (γ v))
  let g : EuclideanPlane → EuclideanPlane := fun w => L'.symm (e' (e.symm (L w)))
  have hfc : ContinuousOn f V := L.symm.continuous.comp_continuousOn
    ((continuousOn_extChartAt _).comp (hc.mono inter_subset_left) fun v hv => hv.2.1)
  have hfi : InjOn f V := fun v hv w hw h =>
    hi hv.1 hw.1 (e.injOn hv.2.1 hw.2.1 (L.symm.injective h))
  have hW : IsOpen (f '' V) := isOpen_image_of_continuousOn_injOn hV hfc hfi
  have hWn : f '' V ∈ 𝓝 (f p) := hW.mem_nhds (mem_image_of_mem f hpV)
  have hgf : ∀ v ∈ V, g (f v) = L'.symm (e' (γ v)) := fun v hv => by
    simp only [g, f, L.apply_symm_apply, e.left_inv hv.2.1]
  have hgc : ContinuousOn g (f '' V) := by
    refine L'.symm.continuous.comp_continuousOn ((continuousOn_extChartAt x).comp
      ((continuousOn_extChartAt_symm _).comp L.continuous.continuousOn ?_) ?_) <;>
      rintro _ ⟨v, hv, rfl⟩
    · simpa [f, e] using e.map_source hv.2.1
    · show e.symm (L (L.symm (e (γ v)))) ∈ e'.source
      rw [L.apply_symm_apply, e.left_inv hv.2.1]
      exact hv.2.2
  have hgi : InjOn g (f '' V) := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hgf v hv, hgf w hw] at h
    rw [hi hv.1 hw.1 (e'.injOn hv.2.2 hw.2.2 (L'.symm.injective h))]
  let A : EuclideanPlane →L[ℝ] EuclideanPlane := tangentCoordChange (𝓡∂ 2) (γ p) x (γ p)
  let D : EuclideanPlane →L[ℝ] EuclideanPlane :=
    ((L'.symm : EuclideanPlane →L[ℝ] EuclideanPlane).comp A).comp
      (L : EuclideanPlane →L[ℝ] EuclideanPlane)
  have hD : PreservesOrientation D.toLinearMap (euclideanOrientation 2) (euclideanOrientation 2) :=
    hL.comp (hxo.comp (hL'.symm (B := L'.symm.toLinearEquiv.toLinearMap)
      fun y => L'.apply_symm_apply y))
  have hpreserve : IsOrientationPreservingAt g (f p) := by
    let D' : EuclideanPlane ≃L[ℝ] EuclideanPlane :=
      (LinearEquiv.ofBijective D.toLinearMap hD.bijective).toContinuousLinearEquiv
    have hDD : (D' : EuclideanPlane →L[ℝ] EuclideanPlane) = D := by ext v; rfl
    refine (isOrientationPreservingAt_iff_det_pos (L := D') ?_
      (eventually_of_mem hWn fun w hw => hgc.continuousAt (hW.mem_nhds hw))).2
      (hDD.symm ▸ (preservesOrientation_self_iff_det_pos _ _).1 hD)
    rw [hDD]
    have hrange : range (𝓡∂ 2) ∈ 𝓝 (L (f p)) := by
      refine mem_of_superset ((L.toHomeomorph.isOpenMap _ hW).mem_nhds
        ⟨f p, mem_image_of_mem f hpV, rfl⟩) ?_
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      show L (L.symm (e (γ v))) ∈ _
      rw [L.apply_symm_apply]
      exact extChartAt_target_subset_range (γ p) (e.map_source hv.2.1)
    have hT : HasFDerivAt (e' ∘ e.symm) A (L (f p)) := by
      have h := hasFDerivWithinAt_tangentCoordChange
        (show γ p ∈ e.source ∩ e'.source from ⟨mem_extChartAt_source (γ p), hx⟩)
      have he : L (f p) = extChartAt (𝓡∂ 2) (γ p) (γ p) := L.apply_symm_apply _
      rw [he] at hrange ⊢
      exact h.hasFDerivAt hrange
    exact (L'.symm.hasFDerivAt.comp _ hT).comp (f p) L.hasFDerivAt
  obtain ⟨F, hF⟩ := exists_hasLocalClass hfc hfi (hV.mem_nhds hpV)
  have hcomp := HasLocalClass.comp hpreserve hF (hfc.continuousAt (hV.mem_nhds hpV))
    (eventually_of_mem hWn fun w hw => hgc.continuousAt (hW.mem_nhds hw)) (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hWn, self_mem_nhdsWithin] with w hw hne h
      exact hne (hgi hw (mem_image_of_mem f hpV) h))
  have hF' : HasLocalClass (fun v => L'.symm (e' (γ v))) p F :=
    (hcomp.congr (eventually_of_mem (hV.mem_nhds hpV) hgf)).of_homotopic
      (sphereClassComp_left_homotopic F)
  exact ⟨fun h => hF'.of_homotopic (hF.homotopic h), fun h => hF.of_homotopic (hF'.homotopic h)⟩

/-- Positivity only depends on the map near the point. -/
theorem PositivelyEmbeds.congr {γ' : EuclideanPlane → M} (h : PositivelyEmbeds o γ p)
    (he : γ =ᶠ[𝓝 p] γ') : PositivelyEmbeds o γ' p := by
  obtain ⟨L, hL, hcl⟩ := h
  refine ⟨L, he.eq_of_nhds ▸ hL, hcl.congr ?_⟩
  filter_upwards [he] with v hv
  rw [he.eq_of_nhds, hv]

/-- A smooth map with a positive frame is positive. -/
theorem positivelyEmbeds_of_mfderiv (hU : IsOpen U) (hp : p ∈ U) (hc : ContinuousOn γ U)
    (hd : MDifferentiableAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) γ p)
    (hpos : IsPositiveFrame (o.orient (γ p)) fun i => ![
      mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) γ p (EuclideanSpace.single 0 (1 : ℝ)),
      mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) γ p (EuclideanSpace.single 1 (1 : ℝ))]
      (Fin.cast finrank_euclideanSpace_fin i)) :
    PositivelyEmbeds o γ p := by
  set A : EuclideanPlane →L[ℝ] EuclideanPlane := mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) γ p
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
  have hb : frameMap A.toLinearMap rfl b = fun i => ![A (EuclideanSpace.single 0 (1 : ℝ)),
      A (EuclideanSpace.single 1 (1 : ℝ))] (Fin.cast finrank_euclideanSpace_fin i) := by
    funext i
    simp only [frameMap, b, Basis.reindex_apply, finCongr_symm, finCongr_apply]
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    show A _ = _
    generalize hj : Fin.cast finrank_euclideanSpace_fin i = j
    have : (Fin.cast finrank_euclideanSpace_fin (Fin.cast rfl i) : Fin 2) = j := hj
    rw [this]
    fin_cases j <;> rfl
  have hA : Function.Bijective A := by
    have hli : LinearIndependent ℝ (frameMap A.toLinearMap rfl b) := by
      obtain ⟨g, -, -, hg⟩ := hb ▸ hpos
      by_contra h
      exact hg.ne' (g.map_linearDependent _ h)
    have hsurj : Function.Surjective A.toLinearMap := by
      refine LinearMap.range_eq_top.1 (eq_top_iff.2 ((hli.span_eq_top_of_card_eq_finrank'
        (Fintype.card_fin _)).symm.le.trans (Submodule.span_le.2 ?_)))
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    exact ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  let L : EuclideanPlane ≃L[ℝ] EuclideanPlane :=
    (LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv
  have hL : PreservesOrientation L.toLinearEquiv.toLinearMap (euclideanOrientation 2)
      (o.orient (γ p)) :=
    preservesOrientation_of_isPositiveFrame hA (isPositiveFrame_orientation_self b) rfl
      (hb.symm ▸ hpos)
  refine ⟨L, hL, ?_⟩
  have hder : HasFDerivAt (fun v => extChartAt (𝓡∂ 2) (γ p) (γ v)) A p := by
    have h := hd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id,
      Function.comp_id, id_eq] at h
    exact hasFDerivWithinAt_univ.1 h
  have h1 : HasFDerivAt (fun v => L.symm (extChartAt (𝓡∂ 2) (γ p) (γ v)))
      ((ContinuousLinearEquiv.refl ℝ EuclideanPlane : EuclideanPlane →L[ℝ] EuclideanPlane)) p := by
    have he : (ContinuousLinearEquiv.refl ℝ EuclideanPlane : EuclideanPlane →L[ℝ] EuclideanPlane) =
        (L.symm : EuclideanPlane →L[ℝ] EuclideanPlane).comp A :=
      ContinuousLinearMap.ext fun v => (L.symm_apply_apply v).symm
    exact he ▸ L.symm.hasFDerivAt.comp p hder
  refine (isOrientationPreservingAt_iff_det_pos h1 ?_).2 (by simp [ContinuousLinearMap.det])
  have hV : IsOpen (U ∩ γ ⁻¹' (extChartAt (𝓡∂ 2) (γ p)).source) :=
    hc.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  filter_upwards [hV.mem_nhds ⟨hp, mem_extChartAt_source (γ p)⟩] with v hv
  exact L.symm.continuous.continuousAt.comp (((continuousOn_extChartAt _).comp
    (hc.mono inter_subset_left) fun w hw => hw.2).continuousAt (hV.mem_nhds hv))

/-- Positivity is unchanged along a continuous family of injective maps of the surface. -/
theorem PositivelyEmbeds.isotopy {F : I → M → M} (hF : Continuous fun q : I × M => F q.1 q.2)
    (hFi : ∀ t, Function.Injective (F t)) (hU : IsOpen U) (hp : p ∈ U) (hc : ContinuousOn γ U)
    (hi : InjOn γ U) {t t' : I} (h : PositivelyEmbeds o (F t ∘ γ) p) :
    PositivelyEmbeds o (F t' ∘ γ) p := by
  have hFt : ∀ t, Continuous (F t) := fun t => hF.comp (by fun_prop : Continuous fun x => (t, x))
  suffices hlc : IsLocallyConstant fun t => PositivelyEmbeds o (F t ∘ γ) p by
    exact hlc.apply_eq_of_preconnectedSpace t t' ▸ h
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
  set x := F t₀ (γ p)
  obtain ⟨L', hL'⟩ := exists_preservesOrientation (euclideanOrientation 2) (o.orient x)
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp)
  set e := extChartAt (𝓡∂ 2) x
  obtain ⟨R', hR', hR'U⟩ : ∃ R' ∈ Ioc 0 R, ∀ᶠ t in 𝓝 t₀,
      ∀ v ∈ closedBall p R', F t (γ v) ∈ e.source := by
    have hGc : ContinuousOn (fun q : I × EuclideanPlane => F q.1 (γ q.2)) (univ ×ˢ U) :=
      hF.comp_continuousOn (continuousOn_fst.prodMk (hc.comp continuousOn_snd fun q hq => hq.2))
    have := (hGc.isOpen_inter_preimage (isOpen_univ.prod hU)
      (show IsOpen e.source from isOpen_extChartAt_source x)).mem_nhds
      (show (t₀, p) ∈ _ from ⟨⟨trivial, hp⟩, mem_extChartAt_source x⟩)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.1 this
    obtain ⟨r, hr, hrQ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hQ
    refine ⟨min r R, ⟨lt_min hr hR, min_le_right _ _⟩, eventually_of_mem hP fun t ht v hv => ?_⟩
    exact (hPQ (mk_mem_prod ht (hrQ (closedBall_subset_closedBall (min_le_left _ _) hv)))).2
  have hball : closedBall p R' ⊆ U := (closedBall_subset_closedBall hR'.2).trans hRU
  have hev : ∀ᶠ t in 𝓝 t₀, (∀ v ∈ closedBall p R', F t (γ v) ∈ e.source) ∧
      PreservesOrientation (tangentCoordChange (𝓡∂ 2) (F t (γ p)) x (F t (γ p))).toLinearMap
        (o.orient (F t (γ p))) (o.orient x) := by
    have hct : Continuous fun t => F t (γ p) :=
      hF.comp (by fun_prop : Continuous fun t : I => (t, γ p))
    exact hR'U.and (hct.continuousAt.eventually (o.eventually_preserves x))
  obtain ⟨ε, hε, hball'⟩ := Metric.eventually_nhds_iff.1 hev
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => propext ?_⟩
  have hin : ∀ t : I, dist t t₀ < ε →
      ∃ G : C(sphere (0 : EuclideanPlane) 1, {v : EuclideanPlane // v ≠ 0}),
      (∀ u : sphere (0 : EuclideanPlane) 1, (G u : EuclideanPlane) =
        L'.symm (e (F t (γ (p + R' • (u : EuclideanPlane))))) - L'.symm (e (F t (γ p)))) ∧
      (PositivelyEmbeds o (F t ∘ γ) p ↔ G.Homotopic (sphereToPunctured 2)) := by
    intro t ht
    obtain ⟨hs, hpo⟩ := hball' ht
    have hcc : ContinuousOn (fun v => L'.symm (e (F t (γ v)))) (closedBall p R') :=
      L'.symm.continuous.comp_continuousOn ((continuousOn_extChartAt x).comp
        ((hFt t).comp_continuousOn (hc.mono hball)) hs)
    have hii : InjOn (fun v => L'.symm (e (F t (γ v)))) (closedBall p R') := fun v hv w hw h =>
      hi (hball hv) (hball hw) (hFi t (e.injOn (hs v hv) (hs w hw) (L'.symm.injective h)))
    obtain ⟨G, hG⟩ := exists_sphereMap hcc hii ⟨hR'.1, le_rfl⟩
    have hcl := hasLocalClass_of_injOn hR'.1 hcc hii hG
    refine ⟨G, hG, (positivelyEmbeds_iff hU hp ((hFt t).comp_continuousOn hc)
      (fun v hv w hw h => hi hv hw (hFi t h)) (hs p (mem_closedBall_self hR'.1.le)) hpo hL').trans
      ⟨fun h => hcl.homotopic h, fun h => hcl.of_homotopic h⟩⟩
  obtain ⟨G₀, hG₀, hiff₀⟩ := hin t₀ (by simpa using hε)
  obtain ⟨G, hG, hiff⟩ := hin t ht
  suffices hh : G₀.Homotopic G by
    exact hiff.trans ⟨fun h => hiff₀.2 (hh.trans h), fun h => hh.symm.trans (hiff₀.1 h)⟩
  let τ : ℝ → I := fun s => projIcc 0 1 zero_le_one ((1 - s) * t₀ + s * t)
  have hτd : ∀ s : unitInterval, dist (τ s) t₀ < ε := fun s => by
    refine lt_of_le_of_lt ?_ ht
    have hmem : (1 - (s : ℝ)) * t₀ + s * t ∈ Icc (0 : ℝ) 1 :=
      convex_Icc (0 : ℝ) 1 t₀.2 t.2 (by linarith [s.2.2]) s.2.1 (sub_add_cancel _ _)
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      show τ s = ⟨_, hmem⟩ from projIcc_of_mem zero_le_one hmem,
      show (1 - (s : ℝ)) * t₀ + s * t - t₀ = s * (t - t₀) by ring, abs_mul, abs_of_nonneg s.2.1]
    exact mul_le_of_le_one_left (abs_nonneg _) s.2.2
  refine homotopic_of_family (fun s u => L'.symm (e (F (τ s) (γ (p + R' • (u : EuclideanPlane))))) -
    L'.symm (e (F (τ s) (γ p)))) ?_ (fun s u h => ?_)
    (fun u => by simp [τ, hG₀]) (fun u => by simp [τ, hG])
  · have hτc : Continuous τ := continuous_projIcc.comp (by fun_prop)
    have hmem : ∀ x : unitInterval × sphere (0 : EuclideanPlane) 1,
        p + R' • (x.2 : EuclideanPlane) ∈ closedBall p R' := fun x =>
      add_smul_mem_closedBall x.2 hR'.1.le le_rfl
    refine (L'.symm.continuous.comp ((continuousOn_extChartAt x).comp_continuous (hF.comp
      ((hτc.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((hc.mono hball).comp_continuous (by fun_prop) hmem)))
      fun x => (hball' (hτd x.1)).1 _ (hmem x))).sub
      (L'.symm.continuous.comp ((continuousOn_extChartAt x).comp_continuous (hF.comp
      ((hτc.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_const))
      fun x => (hball' (hτd x.1)).1 _ (mem_closedBall_self hR'.1.le)))
  · obtain ⟨hs, -⟩ := hball' (hτd s)
    have hm := add_smul_mem_closedBall (p := p) u hR'.1.le le_rfl
    exact add_smul_ne u hR'.1 p (hi (hball hm) hp (hFi _ (e.injOn (hs _ hm)
      (hs p (mem_closedBall_self hR'.1.le)) (L'.symm.injective (sub_eq_zero.1 h)))))

/-- Two positive parametrisations differ by a map of local degree one. -/
theorem PositivelyEmbeds.isOrientationPreservingAt {g : EuclideanPlane → EuclideanPlane}
    {V : Set EuclideanPlane}
    (hV : IsOpen V)
    (hpV : p ∈ V) (hgc : ContinuousOn g V) (hgi : InjOn g V) (hU : IsOpen U) (hgp : g p ∈ U)
    (hc : ContinuousOn γ U) (hi : InjOn γ U) (hγ : PositivelyEmbeds o γ (g p))
    (hγg : PositivelyEmbeds o (γ ∘ g) p) : IsOrientationPreservingAt g p := by
  obtain ⟨L, hL, hcl⟩ := hγ
  set e := extChartAt (𝓡∂ 2) (γ (g p))
  have hV' : IsOpen (V ∩ g ⁻¹' U) := hgc.isOpen_inter_preimage hV hU
  have hselfo : PreservesOrientation
      (tangentCoordChange (𝓡∂ 2) (γ (g p)) (γ (g p)) (γ (g p))).toLinearMap
      (o.orient (γ (g p))) (o.orient (γ (g p))) := by
    convert preservesOrientation_id (o.orient (γ (g p)))
    exact LinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source _)
  have hcl' := (positivelyEmbeds_iff hV' ⟨hpV, hgp⟩ (hc.comp (hgc.mono inter_subset_left)
    fun v hv => hv.2) (fun v hv w hw h => hgi hv.1 hw.1 (hi hv.2 hw.2 h))
    (show (γ ∘ g) p ∈ (extChartAt (𝓡∂ 2) (γ (g p))).source from mem_extChartAt_source _)
    hselfo hL).1 hγg
  obtain ⟨G, hG⟩ := exists_hasLocalClass hgc hgi (hV.mem_nhds hpV)
  have hU' : IsOpen (U ∩ γ ⁻¹' e.source) :=
    hc.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  have hn : U ∩ γ ⁻¹' e.source ∈ 𝓝 (g p) := hU'.mem_nhds ⟨hgp, mem_extChartAt_source _⟩
  have hcomp := HasLocalClass.comp hcl hG (hgc.continuousAt (hV.mem_nhds hpV))
    (eventually_of_mem hn fun w hw => L.symm.continuous.continuousAt.comp
      (((continuousOn_extChartAt _).comp (hc.mono inter_subset_left) fun v hv => hv.2).continuousAt
        (hU'.mem_nhds hw))) (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with w hw hne h
      exact hne (hi hw.1 hgp (e.injOn hw.2 (mem_extChartAt_source _) (L.symm.injective h))))
  exact hG.of_homotopic
    ((sphereClassComp_left_homotopic G).symm.trans (hcomp.homotopic hcl'))

omit [IsManifold (𝓡∂ 2) 1 M] in
/-- An injective continuous image of a plane open set in a surface is open. -/
theorem isOpen_image_of_plane_injOn {γ : EuclideanPlane → M} {U : Set EuclideanPlane}
    (hU : IsOpen U) (hc : ContinuousOn γ U) (hi : InjOn γ U) : IsOpen (γ '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  set e := extChartAt (𝓡∂ 2) (γ z)
  have hV : IsOpen (U ∩ γ ⁻¹' e.source) :=
    hc.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  have hW := isOpen_image_of_continuousOn_injOn hV
    ((continuousOn_extChartAt _).comp (hc.mono inter_subset_left) fun v hv => hv.2)
    fun v hv w hw h => hi hv.1 hw.1 (e.injOn hv.2 hw.2 h)
  refine mem_of_superset (((continuousOn_extChartAt (γ z)).isOpen_inter_preimage
    (isOpen_extChartAt_source _) hW).mem_nhds
    ⟨mem_extChartAt_source _, z, ⟨hz, mem_extChartAt_source _⟩, rfl⟩) ?_
  rintro x ⟨hx, v, hv, hvx⟩
  exact ⟨v, hv.1, e.injOn hv.2 hx hvx⟩

omit [IsManifold (𝓡∂ 2) 1 M] in
/-- An injective continuous plane domain avoids the boundary of the surface. -/
theorem isInteriorPoint_of_plane_injOn {γ : EuclideanPlane → M} {U : Set EuclideanPlane}
    {p : EuclideanPlane} (hU : IsOpen U) (hc : ContinuousOn γ U) (hi : InjOn γ U) (hp : p ∈ U) :
    (𝓡∂ 2).IsInteriorPoint (γ p) := by
  set e := extChartAt (𝓡∂ 2) (γ p)
  have hV : IsOpen (U ∩ γ ⁻¹' e.source) :=
    hc.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  have hW := isOpen_image_of_continuousOn_injOn hV
    ((continuousOn_extChartAt _).comp (hc.mono inter_subset_left) fun v hv => hv.2)
    fun v hv w hw h => hi hv.1 hw.1 (e.injOn hv.2 hw.2 h)
  refine ModelWithCorners.isInteriorPoint_iff.2 (mem_interior.2
    ⟨_, ?_, hW, p, ⟨hp, mem_extChartAt_source _⟩, rfl⟩)
  rintro _ ⟨v, hv, rfl⟩
  exact e.map_source hv.2

/-- Following a positive parametrisation by a map of local degree one keeps it positive. -/
theorem PositivelyEmbeds.comp {g : EuclideanPlane → EuclideanPlane} {V : Set EuclideanPlane}
    (hV : IsOpen V) (hpV : p ∈ V) (hgc : ContinuousOn g V) (hgp : g p ∈ U) (hU : IsOpen U)
    (hc : ContinuousOn γ U) (hi : InjOn γ U) (hγ : PositivelyEmbeds o γ (g p))
    (hg : IsOrientationPreservingAt g p) : PositivelyEmbeds o (γ ∘ g) p := by
  obtain ⟨L, hL, hcl⟩ := hγ
  set e := extChartAt (𝓡∂ 2) (γ (g p))
  have hU' : IsOpen (U ∩ γ ⁻¹' e.source) :=
    hc.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  have hn : U ∩ γ ⁻¹' e.source ∈ 𝓝 (g p) := hU'.mem_nhds ⟨hgp, mem_extChartAt_source _⟩
  exact ⟨L, hL, IsOrientationPreservingAt.comp
    (g := fun w => L.symm (e (γ w))) (f := g) hcl hg (hgc.continuousAt (hV.mem_nhds hpV))
    (eventually_of_mem hn fun w hw => L.symm.continuous.continuousAt.comp
      (((continuousOn_extChartAt _).comp (hc.mono inter_subset_left) fun v hv => hv.2).continuousAt
        (hU'.mem_nhds hw))) (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with w hw hne h
      exact hne (hi hw.1 hgp (e.injOn hw.2 (mem_extChartAt_source _) (L.symm.injective h))))⟩

/-- Positivity is constant on a connected open domain of injectivity. -/
theorem positivelyEmbeds_iff_of_isPreconnected {q : EuclideanPlane} (hU : IsOpen U)
    (hU' : IsPreconnected U) (hc : ContinuousOn γ U) (hi : InjOn γ U) (hp : p ∈ U) (hq : q ∈ U) :
    PositivelyEmbeds o γ p ↔ PositivelyEmbeds o γ q := by
  refine hU'.induction₂ (fun a b => PositivelyEmbeds o γ a ↔ PositivelyEmbeds o γ b)
    (fun a ha => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hp hq
  set x := γ a
  obtain ⟨L, hL⟩ := exists_preservesOrientation (euclideanOrientation 2) (o.orient x)
  set e := extChartAt (𝓡∂ 2) x
  have hV : IsOpen (U ∩ γ ⁻¹' e.source) :=
    hc.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  obtain ⟨R, hR, hRV⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hV.mem_nhds (show a ∈ U ∩ γ ⁻¹' e.source from ⟨ha, mem_extChartAt_source x⟩))
  have hcc : ContinuousOn (fun v => L.symm (e (γ v))) (closedBall a R) :=
    L.symm.continuous.comp_continuousOn ((continuousOn_extChartAt x).comp
      (hc.mono fun v hv => (hRV hv).1) fun v hv => (hRV hv).2)
  have hii : InjOn (fun v => L.symm (e (γ v))) (closedBall a R) := fun v hv w hw h =>
    hi (hRV hv).1 (hRV hw).1 (e.injOn (hRV hv).2 (hRV hw).2 (L.symm.injective h))
  have hev : ∀ᶠ b in 𝓝 a, PreservesOrientation
      (tangentCoordChange (𝓡∂ 2) (γ b) x (γ b)).toLinearMap (o.orient (γ b)) (o.orient x) :=
    (hc.continuousAt (hU.mem_nhds ha)).eventually (o.eventually_preserves x)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hR),
    nhdsWithin_le_nhds hev] with b hb hbo
  have hab : a ∈ ball a R := mem_ball_self hR
  rw [positivelyEmbeds_iff hU (hRV (ball_subset_closedBall hab)).1 hc hi
      (hRV (ball_subset_closedBall hab)).2 hev.self_of_nhds hL,
    positivelyEmbeds_iff hU (hRV (ball_subset_closedBall hb)).1 hc hi
      (hRV (ball_subset_closedBall hb)).2 hbo hL]
  exact hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball a R).isPreconnected
    (hcc.mono ball_subset_closedBall) (hii.mono ball_subset_closedBall) hab hb

end Canon

end
