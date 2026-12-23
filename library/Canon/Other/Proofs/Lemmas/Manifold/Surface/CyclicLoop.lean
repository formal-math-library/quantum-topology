import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.HalfPlaneCharts
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandArcMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryHomology
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree
import Canon.Other.Proofs.Lemmas.Topology.CompactHomotopy

/-!
# Simple closed curves on a surface with cyclic fundamental group

On a connected oriented surface whose fundamental group is cyclic a simple closed curve whose
class is not trivial is a generator. The curve separates the surface, and neither side has compact
closure, as the curve would then be null-homologous. So an arc across the curve can join two points
outside any given compact set, and the complement of these points maps to the circle with one
turn along the curve.

## Main definitions

* `Canon.IsAnnularBand.coreLoop`: once round the core of a band.

## Main results

* `Canon.IsAnnularBand.exists_sideFunction`
* `Canon.IsAnnularBand.exists_notMem`: neither side has compact closure.
* `Canon.SimpleClosedCurve.natAbs_eq_one_of_zpowers_eq_top`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff unitInterval Real

namespace Canon

/-- Once round the core of a band. -/
def IsAnnularBand.coreLoop {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ℝ × ℝ → M}
      (he : IsAnnularBand (𝓡 2) e) : Path (e (0, 0)) (e (0, 0)) where
  toFun t := e ((t : ℝ), 0)
  continuous_toFun := he.contMDiff.continuous.comp
    (continuous_subtype_val.prodMk continuous_const)
  source' := rfl
  target' := by simpa using he.periodic 0 0

/-- The loop round the core runs over all of it. -/
theorem IsAnnularBand.range_coreLoop {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e) :
    range he.coreLoop = range fun t : ℝ => e (t, 0) := by
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨(t : ℝ), rfl⟩)
    (range_subset_iff.2 fun t => ?_)
  refine ⟨⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  show e (Int.fract t, 0) = e (t, 0)
  conv_rhs => rw [← Int.fract_add_floor t]
  exact (he.apply_add_int _ _ _).symm

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] {e : ℝ × ℝ → M}

namespace IsAnnularBand

omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
/-- The positive side of a band with a height function is connected. -/
theorem isPreconnected_pos [ConnectedSpace M] (he : IsAnnularBand (𝓡 2) e) (θ : C(M, ℝ))
    (hsign : ∀ q, 0 < θ (e q) ↔ 0 < q.2) (hzero : ∀ x, θ x = 0 → ∃ t, e (t, 0) = x) :
    IsPreconnected {x | 0 < θ x} := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  set A := {x | 0 < θ x}
  have hA : IsOpen A := isOpen_lt continuous_const θ.continuous
  set S := e '' (univ ×ˢ Ioi (0 : ℝ))
  have hS : IsPreconnected S :=
    (he.isConnected_image_prod (S := Ioi 0) isConnected_Ioi).isPreconnected
  have hSA : S ⊆ A := by rintro _ ⟨q, hq, rfl⟩; exact (hsign q).2 hq.2
  have h1 : e (0, 1) ∈ S := ⟨(0, 1), ⟨trivial, by norm_num⟩, rfl⟩
  refine isPreconnected_of_forall (e (0, 1)) fun y hy => ⟨connectedComponentIn A y,
    connectedComponentIn_subset _ _, ?_, mem_connectedComponentIn hy,
    isPreconnected_connectedComponentIn⟩
  set C := connectedComponentIn A y with hC
  suffices ∃ z ∈ C, z ∈ S by
    obtain ⟨z, hzC, hzS⟩ := this
    rw [hC, connectedComponentIn_eq hzC]
    exact hS.subset_connectedComponentIn hzS hSA h1
  by_contra! hno
  have hCo : IsOpen C := hA.connectedComponentIn
  have hCc : IsClosed C := by
    refine isClosed_of_closure_subset fun x hx => ?_
    by_cases hxA : x ∈ A
    · obtain ⟨w, hwx, hwC⟩ := mem_closure_iff.1 hx _ hA.connectedComponentIn
        (mem_connectedComponentIn hxA)
      rw [hC, connectedComponentIn_eq hwC, ← connectedComponentIn_eq hwx]
      exact mem_connectedComponentIn hxA
    · have h0 : θ x = 0 := le_antisymm (not_lt.1 hxA) (closure_minimal
        (fun z hz => le_of_lt (connectedComponentIn_subset A y hz : 0 < θ z))
        (isClosed_le continuous_const θ.continuous) hx)
      obtain ⟨t, rfl⟩ := hzero x h0
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := mem_closure_iff.1 hx _
        he.isLocalDiffeomorph.isOpenMap.isOpen_range
        (mem_range_self _)
      exact absurd ⟨q, ⟨trivial, (hsign q).1 (connectedComponentIn_subset A y hq)⟩, rfl⟩ (hno _ hq)
  have hu : C = univ := IsClopen.eq_univ ⟨hCc, hCo⟩ ⟨y, mem_connectedComponentIn hy⟩
  have h0 : e (0, 0) ∈ A := connectedComponentIn_subset A y (by rw [← hC, hu]; trivial)
  exact absurd ((hsign _).1 h0) (lt_irrefl _)

/-- If the closed positive side of a band with a height function is compact, the core is
null-homologous in it. -/
theorem exists_isNullHomologousCurve [ConnectedSpace M] (o : ManifoldOrientation (𝓡 2) M)
    (he : IsAnnularBand (𝓡 2) e) (θ : C(M, ℝ))
    (hsign : ∀ q, 0 < θ (e q) ↔ 0 < q.2) (hzero : ∀ x, θ x = 0 ↔ ∃ t, e (t, 0) = x)
    (hK : IsCompact {x | 0 ≤ θ x}) :
    ∃ c : C(Circle, ↥{x | 0 ≤ θ x}), IsNullHomologousCurve c ∧
      ∀ t : ℝ, (c (Circle.exp (2 * π * t)) : M) = e (t, 0) := by
  set L := {x | 0 ≤ θ x}
  have hnonneg : ∀ q, 0 ≤ θ (e q) ↔ 0 ≤ q.2 := fun q => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hsign, eq_comm, hzero]
    refine or_congr_right ⟨?_, fun h => ⟨q.1, congrArg e (Prod.ext rfl h)⟩⟩
    rintro ⟨t, ht⟩
    exact (he.injective_mod _ _ ht).1
  have hcharts : ∀ x ∈ L, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)), x ∈ c.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ c c.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ c.symm c.target ∧
      ∀ y ∈ c.source, y ∈ L ↔ 0 ≤ c y 0 := by
    intro x hx
    rcases (show 0 ≤ θ x from hx).lt_or_eq with hpos | hzero'
    · set φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
      set w : (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.single 0 1 - φ x
      let T : (EuclideanSpace ℝ (Fin 2)) ≃ₜ (EuclideanSpace ℝ (Fin 2)) := Homeomorph.addRight w
      let φ' := φ.transHomeomorph T
      have hT : ∀ v, T v = v + w := fun v => rfl
      have hop : IsOpen ({z | 0 < θ z} ∩ (φ.source ∩ φ ⁻¹' {v | 0 < (v + w) 0})) :=
        (isOpen_lt continuous_const θ.continuous).inter (φ.continuousOn.isOpen_inter_preimage
          φ.open_source (isOpen_lt continuous_const
            ((PiLp.continuous_apply 2 _ 0).comp (continuous_add_const w))))
      refine ⟨φ'.restrOpen _ hop, ⟨mem_chart_source (EuclideanSpace ℝ (Fin 2)) x, hpos,
          mem_chart_source (EuclideanSpace ℝ (Fin 2)) x, ?_⟩,
        ?_, ?_, fun y hy => ⟨fun _ => ?_, fun _ => le_of_lt (show 0 < θ y from hy.2.1)⟩⟩
      · show (0 : ℝ) < (φ x + w) 0
        simp [w]
      · refine ContMDiffOn.mono ?_ inter_subset_left
        exact ((contDiff_id.add (contDiff_const (c := w))).contMDiff).comp_contMDiffOn
          contMDiffOn_chart
      · refine ContMDiffOn.mono ?_ inter_subset_left
        refine contMDiffOn_chart_symm.comp
          ((contDiff_id.add (contDiff_const (c := -w))).contMDiff.contMDiffOn) fun v hv => hv
      · exact le_of_lt hy.2.2.2
    · obtain ⟨t, rfl⟩ := (hzero x).1 hzero'.symm
      obtain ⟨P, hP, hPe⟩ := he.isLocalDiffeomorph (t, 0)
      let Λ : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
        (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm).trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
      have hΛ : ∀ p : ℝ × ℝ, Λ p 0 = p.2 := fun p => rfl
      refine ⟨P.toOpenPartialHomeomorph.symm.transHomeomorph Λ.toHomeomorph, ?_, ?_, ?_,
        fun y hy => ?_⟩
      · show e (t, 0) ∈ P.target
        rw [hPe hP]
        exact P.map_source hP
      · exact Λ.contDiff.contMDiff.comp_contMDiffOn P.contMDiffOn_invFun
      · exact P.contMDiffOn_toFun.comp Λ.symm.contDiff.contMDiff.contMDiffOn fun v hv => hv
      · show 0 ≤ θ y ↔ 0 ≤ Λ (P.symm y) 0
        rw [hΛ, ← hnonneg]
        exact iff_of_eq (congrArg (fun z => 0 ≤ θ z)
          ((hPe (P.map_target hy)).trans (P.right_inv hy)).symm)
  obtain ⟨cs, hI, ⟨oL⟩, hbd⟩ := SurfaceBoundary.exists_orientation_of_halfCharts o hcharts
  have : CompactSpace L := isCompact_iff_compactSpace.1 hK
  have hsplit : closure {x | 0 < θ x} = L := by
    refine Subset.antisymm (closure_minimal (fun x hx => le_of_lt (show 0 < θ x from hx))
      (isClosed_le continuous_const θ.continuous)) fun x hx => ?_
    rcases (show 0 ≤ θ x from hx).lt_or_eq with hpos | h0
    · exact subset_closure hpos
    · obtain ⟨t, rfl⟩ := (hzero x).1 h0.symm
      refine closure_mono ?_ (image_closure_subset_closure_image he.contMDiff.continuous
        (⟨(t, 0), ?_, rfl⟩ : e (t, 0) ∈ e '' closure (univ ×ˢ Ioi (0 : ℝ))))
      · rintro _ ⟨q, hq, rfl⟩
        exact (hsign q).2 hq.2
      · rw [closure_prod_eq, closure_univ, closure_Ioi]
        exact ⟨trivial, mem_Ici.2 le_rfl⟩
  have : ConnectedSpace L := isConnected_iff_connectedSpace.1
    ⟨⟨e (0, 0), (hnonneg (0, 0)).2 le_rfl⟩,
    hsplit ▸ (he.isPreconnected_pos θ hsign fun x => (hzero x).1).closure⟩
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  have hcore : ∀ z : Circle, θ (b (z, 0)) = 0 := fun z => by
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    refine (hzero _).2 ⟨u / (2 * π), ?_⟩
    rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  let c : C(Circle, L) := ⟨fun z => ⟨b (z, 0), (hcore z).ge⟩,
    (hb.continuous.comp (continuous_prodMk.2 ⟨continuous_id, continuous_const⟩)).subtype_mk _⟩
  refine ⟨c, SurfaceBoundary.isNullHomologousCurve_boundary oL c (fun z w hzw =>
    congrArg Prod.fst (hb.injective (congrArg Subtype.val hzw))) ?_, fun t => hbe t 0⟩
  ext x
  rw [hbd]
  have hfr : frontier L = {x | θ x = 0} := by
    refine Subset.antisymm ?_ fun z hz => ⟨subset_closure (ge_of_eq hz : 0 ≤ θ z), fun hi => ?_⟩
    · rintro z ⟨hz, hi⟩
      rw [(isClosed_le continuous_const θ.continuous).closure_eq] at hz
      refine ((show 0 ≤ θ z from hz).eq_or_lt).elim Eq.symm fun hlt => absurd ?_ hi
      exact interior_maximal (fun y hy => le_of_lt (show 0 < θ y from hy))
        (isOpen_lt continuous_const θ.continuous) hlt
    · obtain ⟨t, rfl⟩ := (hzero z).1 hz
      have hc : Continuous fun s : ℝ => e (t, s) :=
        he.contMDiff.continuous.comp (continuous_prodMk.2 ⟨continuous_const, continuous_id⟩)
      obtain ⟨s, hs, hs0⟩ := (((hc.tendsto 0).eventually
        (mem_interior_iff_mem_nhds.1 hi)).filter_mono
        nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
      exact not_le.2 (hs0 : s < 0) ((hnonneg (t, s)).1 hs)
  rw [hfr]
  constructor
  · rintro ⟨z, rfl⟩
    exact hcore z
  · intro h
    obtain ⟨t, ht⟩ := (hzero _).1 h
    exact ⟨Circle.exp (2 * π * t), Subtype.ext ((hbe t 0).trans ht)⟩

end IsAnnularBand

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] in
/-- A loop which is null-homologous in a subspace is null-homotopic if the fundamental group of
the space is commutative. -/
theorem fromPath_eq_one_of_isNullHomologousCurve {L : Set M} (c : C(Circle, L))
    (hc : IsNullHomologousCurve c) {x : M} (p : Path x x)
    (hp : ∀ t : I, (c (Circle.exp (2 * π * t)) : M) = p t)
    (hcomm : ∀ a b : FundamentalGroup M x, Commute a b) :
    FundamentalGroup.fromPath (.mk p) = 1 := by
  let incl : C(L, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain rfl : incl (c 1) = x := by
    show (c 1 : M) = x
    simpa using hp 0
  let : CommGroup (FundamentalGroup M (incl (c 1))) :=
    { (inferInstance : Group (FundamentalGroup M (incl (c 1)))) with
      mul_comm := fun a b => (hcomm a b).eq }
  have h1 : FundamentalGroup.map incl (c 1) (curveClass c) = 1 := by
    have h := congrArg (Abelianization.lift (FundamentalGroup.map incl (c 1)))
      (show Abelianization.of (curveClass c) = 1 from hc)
    exact (Abelianization.lift_apply_of _ _).symm.trans (h.trans (map_one _))
  rw [← h1]
  exact congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
    (Path.ext (funext fun t => (hp t).symm) :
      p = ((circlePath.map c.continuous).map incl.continuous))

/-- A loop along which a map to the circle has a lift rising by one turn is no proper power. -/
theorem natAbs_eq_one_of_turn {U : Type*} [TopologicalSpace U] {z : U} (φ : C(U, Circle))
    (hz : φ z = 1) (b : Path z z) (L : C(I, ℝ)) (hL : ∀ s, Circle.exp (L s) = φ (b s))
    (hd : L 1 - L 0 = 2 * π) (a : FundamentalGroup U z) {n : ℤ}
    (h : a ^ n = FundamentalGroup.fromPath (.mk b)) : n.natAbs = 1 := by
  set D : FundamentalGroup U z →* Multiplicative ℤ :=
    Circle.degreeEquiv.toMonoidHom.comp (FundamentalGroup.mapOfEq φ hz)
  have hb : D (FundamentalGroup.fromPath (.mk b)) = Multiplicative.ofAdd 1 := by
    show Circle.degreeEquiv (FundamentalGroup.mapOfEq φ hz _) = _
    rw [FundamentalGroup.mapOfEq_apply]
    exact Circle.degreeEquiv_of_lift (p := (b.map φ.continuous).cast hz.symm hz.symm) L hL
      (by simpa using hd)
  have h' := congrArg Multiplicative.toAdd (hb.symm.trans
    ((congrArg D h).symm.trans (map_zpow D a n)))
  rw [toAdd_ofAdd, toAdd_zpow, smul_eq_mul] at h'
  exact Int.natAbs_of_isUnit (IsUnit.of_mul_eq_one _ h'.symm)

namespace IsAnnularBand

omit [IsManifold (𝓡 2) ∞ M] in
/-- On a surface with cyclic fundamental group an essential band has a height function: its
zeros are the core and its sign is that of the height in the band. -/
theorem exists_sideFunction [ConnectedSpace M] (he : IsAnnularBand (𝓡 2) e)
    (hcyc : IsCyclic (FundamentalGroup M (e (0, 0))))
    (h1 : FundamentalGroup.fromPath (.mk he.coreLoop) ≠ 1) :
    ∃ θ : C(M, ℝ), (∀ q, 0 < θ (e q) ↔ 0 < q.2) ∧ (∀ q, θ (e q) < 0 ↔ q.2 < 0) ∧
      ∀ y, θ y = 0 ↔ ∃ t, e (t, 0) = y := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set x := e (0, 0)
  set p := he.coreLoop
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  obtain ⟨n, hn⟩ := hg (FundamentalGroup.fromPath (.mk p))
  replace hn : g ^ n = FundamentalGroup.fromPath (.mk p) := hn
  have hn0 : n ≠ 0 := fun h => h1 (by rw [← hn, h, zpow_zero])
  -- the dual map and its lift
  let φ : C(M, Circle) := ⟨fun y => IsAnnularBand.dualMap e y * Circle.exp (-π),
    (show Continuous fun y => IsAnnularBand.dualMap e y from
      he.contMDiff_dualMap.continuous.subtype_mk _).mul
      continuous_const⟩
  have hφe : ∀ q, φ (e q) = Circle.exp (2 * π * Band.step q.2 - π) := fun q => by
    show IsAnnularBand.dualMap e (e q) * Circle.exp (-π) = _
    rw [he.dualMap_apply, Band.phase, ← Circle.exp_add, sub_eq_add_neg]
  have hφ0 : ∀ t, φ (e (t, 0)) = 1 := fun t => by
    show IsAnnularBand.dualMap e (e (t, 0)) * Circle.exp (-π) = 1
    rw [he.dualMap_eq_exp_pi_iff.2 ⟨t, rfl⟩, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
  have hφx : φ x = 1 := hφ0 0
  set D : FundamentalGroup M x →* Multiplicative ℤ :=
    Circle.degreeEquiv.toMonoidHom.comp (FundamentalGroup.mapOfEq φ hφx)
  have hDp : D (FundamentalGroup.fromPath (.mk p)) = 1 := by
    show Circle.degreeEquiv (FundamentalGroup.mapOfEq φ hφx _) = _
    rw [FundamentalGroup.mapOfEq_apply]
    refine (Circle.degreeEquiv_of_lift (p := (p.map φ.continuous).cast hφx.symm hφx.symm)
      (k := 0) (ContinuousMap.const _ 0) (fun s => ?_) (by simp)).trans ofAdd_zero
    show Circle.exp 0 = φ (p s)
    exact Circle.exp_zero.trans (hφ0 s).symm
  have hDg : D g = 1 := by
    have h := congrArg Multiplicative.toAdd ((map_zpow D g n).symm.trans
      ((congrArg D hn).trans hDp))
    rw [toAdd_zpow, toAdd_one, smul_eq_mul, mul_eq_zero] at h
    exact Multiplicative.toAdd.injective (h.resolve_left hn0)
  have hDall : ∀ a, FundamentalGroup.mapOfEq φ hφx a = 1 := fun a => by
    obtain ⟨i, rfl⟩ := hg a
    refine Circle.degreeEquiv.injective ?_
    show D (g ^ i) = _
    rw [map_zpow, hDg, one_zpow, map_one]
  have hker : (FundamentalGroup.map φ x).range ≤
      (FundamentalGroup.mapOfEq ⟨Circle.exp, Circle.exp.continuous⟩
        (show Circle.exp 0 = φ x by rw [hφx, Circle.exp_zero])).range := by
    rintro _ ⟨a, rfl⟩
    have key : ∀ (q : Circle) (e₁ : φ x = q), FundamentalGroup.mapOfEq φ e₁ a = 1 →
        FundamentalGroup.map φ x a = 1 := by
      rintro _ rfl h
      simpa [FundamentalGroup.mapOfEq] using h
    rw [key 1 hφx (hDall a)]
    exact one_mem _
  obtain ⟨θ, ⟨hθx, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le
    (f := φ) (a₀ := x) (e₀ := (0 : ℝ)) (show Circle.exp 0 = φ x by rw [hφx, Circle.exp_zero]) hker
  have hθexp : ∀ y, Circle.exp (θ y) = φ y := congrFun hθ
  have hθe : ∀ q, θ (e q) = 2 * π * Band.step q.2 - π := by
    refine fun q => congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun q => θ (e q)) (g₂ := fun q => 2 * π * Band.step q.2 - π)
      (θ.continuous.comp he.contMDiff.continuous)
      ((continuous_const.mul (Band.contDiff_step.continuous.comp continuous_snd)).sub
        continuous_const) (funext fun q => (hθexp _).trans (hφe q)) ((0, 0) : ℝ × ℝ) ?_) q
    show θ (e (0, 0)) = _
    rw [hθx, Band.step_eq_half_iff.2 (show (0 : ℝ) = 0 from rfl)]
    ring
  have hzero : ∀ y, θ y = 0 ↔ ∃ t, e (t, 0) = y := fun y => by
    refine ⟨fun h => he.dualMap_eq_exp_pi_iff.1 ?_, ?_⟩
    · have h' : IsAnnularBand.dualMap e y * Circle.exp (-π) = 1 := by
        have := hθexp y
        rw [h, Circle.exp_zero] at this
        exact this.symm
      calc IsAnnularBand.dualMap e y
          = IsAnnularBand.dualMap e y * Circle.exp (-π) * Circle.exp π := by
            rw [mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, mul_one]
        _ = Circle.exp π := by rw [h', one_mul]
    · rintro ⟨t, rfl⟩
      rw [hθe, Band.step_eq_half_iff.2 (show ((t, 0) : ℝ × ℝ).2 = 0 from rfl)]
      ring
  have hsign : ∀ q, 0 < θ (e q) ↔ 0 < q.2 := by
    intro q
    have hm : StrictMonoOn (fun s => 2 * π * Band.step s - π) (Icc (-(1/2) : ℝ) (1/2)) :=
      fun a ha b hb hab => by
        have := smoothTransition_strictMonoOn (show a + 1 / 2 ∈ Icc (0 : ℝ) 1 from
          ⟨by linarith [ha.1], by linarith [ha.2]⟩) (show b + 1 / 2 ∈ Icc (0 : ℝ) 1 from
          ⟨by linarith [hb.1], by linarith [hb.2]⟩) (by linarith)
        simp only [Band.step]
        nlinarith [Real.pi_pos]
    rw [hθe]
    rcases le_or_gt q.2 0 with hq | hq
    · refine iff_of_false (not_lt.2 ?_) (not_lt.2 hq)
      have : Band.step q.2 ≤ 1 / 2 := by
        rcases le_or_gt q.2 (-(1/2)) with h | h
        · rw [Band.step, Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
        · have h2 := hm.monotoneOn ⟨h.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hq
          simp only [Band.step_eq_half_iff.2 rfl] at h2
          nlinarith [Real.pi_pos]
      nlinarith [Real.pi_pos]
    · refine iff_of_true ?_ hq
      have : 1 / 2 < Band.step q.2 := by
        rcases le_or_gt (1/2) q.2 with h | h
        · rw [Band.step, Real.smoothTransition.one_of_one_le (by linarith)]; norm_num
        · have h2 := hm ⟨by norm_num, by norm_num⟩ ⟨by linarith, h.le⟩ hq
          simp only [Band.step_eq_half_iff.2 rfl] at h2
          nlinarith [Real.pi_pos]
      nlinarith [Real.pi_pos]
  refine ⟨θ, hsign, fun q => ?_, hzero⟩
  have h0 : θ (e q) = 0 ↔ q.2 = 0 := by
    rw [hzero]
    exact ⟨fun ⟨t, ht⟩ => ((he.injective_mod _ _ ht).1).symm,
      fun h => ⟨q.1, congrArg e (Prod.ext rfl h.symm)⟩⟩
  rw [← not_le, le_iff_lt_or_eq, hsign, eq_comm, h0, eq_comm, ← le_iff_lt_or_eq, not_le]

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] in
/-- The turned band has the opposite height function. -/
theorem flip_sideFunction {θ : C(M, ℝ)} (hneg : ∀ q, θ (e q) < 0 ↔ q.2 < 0)
    (hzero : ∀ y, θ y = 0 ↔ ∃ t, e (t, 0) = y) :
    (∀ q : ℝ × ℝ, 0 < (-θ) (e (q.1, -q.2)) ↔ 0 < q.2) ∧
      ∀ y, (-θ) y = 0 ↔ ∃ t, e (t, -(0 : ℝ)) = y :=
  ⟨fun q => by simp [hneg], fun y => by simpa using hzero y⟩

/-- When the fundamental group is commutative neither side of an essential band with a height
function has compact closure: both reach out of every compact set. -/
theorem exists_notMem [ConnectedSpace M] (o : ManifoldOrientation (𝓡 2) M)
    (he : IsAnnularBand (𝓡 2) e) (hcomm : ∀ a b : FundamentalGroup M (e (0, 0)), Commute a b)
    (h1 : FundamentalGroup.fromPath (.mk he.coreLoop) ≠ 1) (θ : C(M, ℝ))
    (hsign : ∀ q, 0 < θ (e q) ↔ 0 < q.2) (hneg : ∀ q, θ (e q) < 0 ↔ q.2 < 0)
    (hzero : ∀ y, θ y = 0 ↔ ∃ t, e (t, 0) = y) {K : Set M} (hK : IsCompact K) :
    (∃ a, 0 < θ a ∧ a ∉ K) ∧ ∃ a, θ a < 0 ∧ a ∉ K := by
  have key : ∀ {f : ℝ × ℝ → M} (η : C(M, ℝ)), IsAnnularBand (𝓡 2) f →
      (∀ q, 0 < η (f q) ↔ 0 < q.2) → (∀ y, η y = 0 ↔ ∃ t, f (t, 0) = y) →
      (∀ t, f (t, 0) = e (t, 0)) → ∃ a, 0 < η a ∧ a ∉ K := by
    intro f η hf hs hz hc
    by_contra! hsub
    obtain ⟨c, hcn, hce⟩ := hf.exists_isNullHomologousCurve o η hs hz
      ((hK.union (isCompact_range he.coreLoop.continuous)).of_isClosed_subset
        (isClosed_le continuous_const η.continuous) fun y hy => by
        rcases (show 0 ≤ η y from hy).lt_or_eq with h | h
        · exact .inl (hsub y h)
        · obtain ⟨t, rfl⟩ := (hz y).1 h.symm
          exact .inr (he.range_coreLoop.ge ⟨t, (hc t).symm⟩))
    exact h1 (fromPath_eq_one_of_isNullHomologousCurve c hcn he.coreLoop
      (fun t => (hce t).trans (hc _)) hcomm)
  obtain ⟨hsign', hzero'⟩ := flip_sideFunction hneg hzero
  obtain ⟨a, ha, haK⟩ := key (-θ) he.flip hsign' hzero' fun t => by simp
  exact ⟨key θ he hsign hzero fun _ => rfl, a, neg_pos.1 ha, haK⟩

end IsAnnularBand

namespace SimpleClosedCurve

/-- On a connected oriented surface with cyclic fundamental group a simple closed curve whose
class is not trivial is a generator. -/
theorem natAbs_eq_one_of_zpowers_eq_top [ConnectedSpace M] (o : ManifoldOrientation (𝓡 2) M)
    (γ : SimpleClosedCurve (𝓡 2) M) {x : M} (p : Path x x) (hp : ∀ t : I, p t = γ t)
    (h1 : FundamentalGroup.fromPath (.mk p) ≠ 1) {g : FundamentalGroup M x}
    (hg : ∀ a, a ∈ Subgroup.zpowers g) {n : ℤ}
    (hn : g ^ n = FundamentalGroup.fromPath (.mk p)) : n.natAbs = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, he, hcore, -⟩ := γ.exists_band o (Module.finBasis ℝ (ℝ × ℝ)).orientation
  obtain rfl : x = e (0, 0) := by rw [hcore]; simpa using (p.source).symm.trans (hp 0)
  obtain rfl : p = he.coreLoop := Path.ext (funext fun t => (hp t).trans (hcore t).symm)
  set p := he.coreLoop
  have hcomm : ∀ a b : FundamentalGroup M (e (0, 0)), Commute a b := fun a b => by
    obtain ⟨i, rfl⟩ := hg a
    obtain ⟨j, rfl⟩ := hg b
    exact (Commute.refl g).zpow_zpow i j
  obtain ⟨θ, hsign, hneg, hzero⟩ := he.exists_sideFunction ⟨⟨g, hg⟩⟩ h1
  obtain ⟨hsign', hzero'⟩ := IsAnnularBand.flip_sideFunction hneg hzero
  -- a compact set outside which the relation fails
  obtain ⟨K, hK, hpK, hKU⟩ := exists_isCompact_forall_zpow_eq g n p hn
  obtain ⟨⟨a, ha, haK⟩, b, hb, hbK⟩ := he.exists_notMem o hcomm h1 θ hsign hneg hzero hK
  replace hb : 0 < (-θ) b := neg_pos.2 hb
  let U : Set M := {a, b}ᶜ
  obtain ⟨ψ, hψt, -⟩ := he.exists_circleMap_of_sides (isOpen_lt continuous_const θ.continuous)
    (he.isPreconnected_pos θ hsign fun y => (hzero y).1)
    (isOpen_lt continuous_const (-θ).continuous)
    (he.flip.isPreconnected_pos (-θ) hsign' fun y => (hzero' y).1)
    (disjoint_left.2 fun y (h1 : 0 < θ y) (h2 : 0 < (-θ) y) => by
      simp only [ContinuousMap.neg_apply] at h2
      linarith)
    ((hsign _).2 one_pos) ((hsign' (0, 1)).2 one_pos)
    (fun t => by simp [(hzero (e (t, 0))).2 ⟨t, rfl⟩]) ha hb
  have hKsub : K ⊆ U := fun y hy hy' => by
    rcases hy' with rfl | rfl
    exacts [haK hy, hbK hy]
  let z : U := ⟨e (0, 0), hKsub (hpK ⟨0, p.source⟩)⟩
  let bU : Path z z := ⟨⟨fun t => ⟨p t, hKsub (hpK (mem_range_self t))⟩,
    p.continuous.subtype_mk _⟩, Subtype.ext p.source, Subtype.ext p.target⟩
  have hψ : ∀ t : I, ψ (bU t) = Circle.exp (2 * π * t) := fun t => hψt t _ rfl
  obtain ⟨a', ha'⟩ := hKU U hKsub z bU rfl fun t => rfl
  have hψz : ψ z = 1 := by
    rw [← bU.source, hψ]
    simp
  exact natAbs_eq_one_of_turn ψ hψz bU ⟨fun s => 2 * π * s, by fun_prop⟩
    (fun s => (hψ s).symm) (by simp) a' ha'

end SimpleClosedCurve

end Canon
