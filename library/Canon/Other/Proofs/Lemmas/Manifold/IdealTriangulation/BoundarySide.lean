import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Band
import Canon.Other.Proofs.Lemmas.Manifold.EdgeOrientation
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeStar
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Count
import Canon.Other.Proofs.Lemmas.Manifold.Marked.PointDisc
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Slot
import Canon.Other.Proofs.Lemmas.Skein.Stated.Insertion

/-!
# Boundary sides at a marked point

A face runs along a boundary side in the positive direction of the boundary. So, of the two
boundary segments at a marked point, the following one lies on a side that starts there and the
preceding one on a side that ends there.

## Main results

* `Canon.IdealTriangulation.exists_boundary_side_start`
* `Canon.IdealTriangulation.exists_boundary_side_stop`
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace Canon.IdealTriangulation

open Skein

variable {S : MarkedSurface} (T : IdealTriangulation S) {ψ : EuclideanHalfSpace 2 → S.carrier}

/-- Along a boundary side the second coordinate of a positive half plane chart decreases. -/
lemma coord_lt_of_boundary_box (hψ : IsPositiveHalfPlaneChart S.orientation ψ)
    {F : Fin T.numFaces} {k : Fin 3} (hb : (T.edge (T.side F k)).IsBoundary) {s₀ a : ℝ}
    (ha : 0 < a) (hbox : MapsTo (sideBox k s₀) (halfSquare a) stdTriangle)
    (hin : ∀ v ∈ halfSquare a, 0 < v.2 → sideBox k s₀ v ∈ stdTriangleInterior)
    (hbot : ∀ x ∈ Icc (-a) a, s₀ + x ∈ Ioo (0 : ℝ) 1)
    (hrange : ∀ v ∈ halfSquare a, T.face F (sideBox k s₀ v) ∈ range ψ) :
    (invFun ψ (T.face F (sidePath k (s₀ + a / 4)))).1 1 <
      (invFun ψ (T.face F (sidePath k (s₀ - a / 4)))).1 1 := by
  have hinv : ∀ x ∈ range ψ, ψ (invFun ψ x) = x := fun x hx => invFun_eq hx
  set G : ℝ × ℝ → S.carrier := fun v => T.face F (sideBox k s₀ v)
  set H : ℝ × ℝ → ℂ := fun v => halfPlaneCoord (invFun ψ (G v)).1
  have hGr : ∀ v ∈ halfSquare a, G v ∈ range ψ := hrange
  have hside : ∀ x ∈ Icc (-a) a, sideBox k s₀ (x, 0) ∈ stdTriangleSide k := fun x hx => by
    rw [sideBox_bottom, ← sidePath_image]
    exact mem_image_of_mem _ (hbot x hx)
  have hGi : InjOn G (halfSquare a) := fun v hv w hw h => by
    refine injective_sideBox k s₀ ?_
    have e : ∀ u : ℝ × ℝ, 0 = u.2 → sideBox k s₀ u = sideBox k s₀ (u.1, 0) := fun u hu => by
      rw [show u = (u.1, 0) from Prod.ext rfl hu.symm]
    rcases hv.2.1.eq_or_lt with hv0 | hv0 <;> rcases hw.2.1.eq_or_lt with hw0 | hw0
    · exact (T.face_side F k).injOn (e v hv0 ▸ hside v.1 hv.1)
        (e w hw0 ▸ hside w.1 hw.1) h
    · refine absurd ⟨_, hin w hw hw0, h.symm⟩ (disjoint_left.1 (T.edge_face_disjoint (T.side F k) F)
        ((T.face_side F k).mapsTo ?_))
      exact e v hv0 ▸ hside v.1 hv.1
    · refine absurd ⟨_, hin v hv hv0, h⟩ (disjoint_left.1 (T.edge_face_disjoint (T.side F k) F)
        ((T.face_side F k).mapsTo ?_))
      exact e w hw0 ▸ hside w.1 hw.1
    · exact T.face_injOn F (hin v hv hv0) (hin w hw hw0) h
  have hGc : ContinuousOn G (halfSquare a) :=
    (T.face_continuousOn F).comp (contDiff_sideBox k s₀ (n := 0)).continuous.continuousOn hbox
  have hHc : ContinuousOn H (halfSquare a) := fun v hv => by
    have h1 : ContinuousAt (invFun ψ) (G v) := by
      rw [← hinv _ (hGr v hv)]
      exact (hψ.contMDiffAt_invFun _).continuousAt
    exact (halfPlaneCoord.continuous.comp continuous_subtype_val).continuousAt.comp_continuousWithinAt
      (h1.comp_continuousWithinAt (hGc v hv))
  have hHi : InjOn H (halfSquare a) := fun v hv w hw h => hGi hv hw <| by
    rw [← hinv _ (hGr v hv), ← hinv _ (hGr w hw),
      Subtype.ext (halfPlaneCoord.injective h)]
  have hH0 : ∀ x ∈ Icc (-a) a, (H (x, 0)).im = 0 := fun x hx => by
    have hm : G (x, 0) ∈ S.boundary := hb ((T.face_side F k).mapsTo (hside x hx))
    rw [← hinv _ (hGr (x, 0) ⟨hx, le_rfl, ha.le⟩)] at hm
    exact (isBoundaryPoint_halfPlane _).1 (hψ.isBoundaryPoint_iff.1 hm)
  have hH1 : ∀ v ∈ openHalfSquare a, 0 < (H v).im := fun v hv => by
    have hm := T.face_mem_interior F (hin v (openHalfSquare_subset a hv) hv.2.1)
    refine lt_of_le_of_ne (invFun ψ (G v)).2 fun e => ?_
    refine (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hm ?_
    show (𝓡∂ 2).IsBoundaryPoint (G v)
    rw [← hinv _ (hGr v (openHalfSquare_subset a hv))]
    exact hψ.isBoundaryPoint e.symm
  -- the differential at an inner point
  set v₀ : ℝ × ℝ := (0, a / 4) with hv₀def
  have hv₀ : v₀ ∈ openHalfSquare a :=
    ⟨⟨by simp [v₀, ha], ha⟩, by show 0 < a / 4; linarith, by show a / 4 < a; linarith⟩
  set z := sideBox k s₀ v₀
  have hz : z ∈ stdTriangleInterior := hin v₀ (openHalfSquare_subset a hv₀) hv₀.2.1
  set q := invFun ψ (G v₀)
  have hq : ψ q = G v₀ := hinv _ (hGr v₀ (openHalfSquare_subset a hv₀))
  have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G v₀ :=
    ((T.face_contMDiffOn F).contMDiffAt (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hz)).comp
      v₀ (ContDiff.contMDiff (contDiff_sideBox k s₀) v₀)
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (invFun ψ ∘ G) v₀ :=
    ((hq ▸ hψ.contMDiffAt_invFun q : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (invFun ψ) (G v₀)).comp v₀
      hG).mdifferentiableAt (by simp)
  set M : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (invFun ψ ∘ G) v₀
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ q
  have hL : HasFDerivAt H ((halfPlaneCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp M) v₀ := by
    have h : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((𝓡∂ 2) ∘ (invFun ψ ∘ G)) v₀ M :=
      (((𝓡∂ 2).hasMFDerivAt (x := invFun ψ (G v₀))).comp v₀ hg.hasMFDerivAt)
    exact halfPlaneCoord.hasFDerivAt.comp v₀ (hasMFDerivAt_iff_hasFDerivAt.1 h)
  have hnhds : halfSquare a ∈ 𝓝 v₀ := mem_of_superset
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hv₀) (openHalfSquare_subset a)
  have hDM : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G v₀ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      D.comp M := by
    rw [← Filter.EventuallyEq.mfderiv_eq (f₁ := ψ ∘ (invFun ψ ∘ G))
      (eventually_of_mem hnhds fun v hv => hinv _ (hGr v hv))]
    exact mfderiv_comp v₀ (hψ.2.1.mdifferentiableAt (by simp)) hg
  obtain ⟨c, hc, hiff⟩ := MarkedSurface.exists_isPositiveFrame_iff (G v₀)
  have hchart : 0 < c * (D (EuclideanSpace.single 0 1) 0 * D (EuclideanSpace.single 1 1) 1 -
      D (EuclideanSpace.single 1 1) 0 * D (EuclideanSpace.single 0 1) 1) := by
    refine (hiff _ _).1 ?_
    rw [← hq]
    refine (congrArg _ (funext fun i => ?_)).mp (hψ.2.2 q)
    generalize Fin.cast finrank_euclideanSpace_fin i = j
    fin_cases j <;> rfl
  have hface : 0 < c * (D (M (1, 0)) 0 * D (M (0, 1)) 1 - D (M (0, 1)) 0 * D (M (1, 0)) 1) := by
    refine (hiff _ _).1 ?_
    have hf : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G v₀
        ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.face F) z).comp (sideBoxDeriv k)) :=
      (((T.face_contMDiffOn F).contMDiffAt
        (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hz)).mdifferentiableAt
          (by simp)).hasMFDerivAt.comp v₀ (hasFDerivAt_sideBox k s₀ v₀).hasMFDerivAt
    rw [hf.mfderiv] at hDM
    rw [show D (M (1, 0)) = (D.comp M) (1, 0) from rfl,
      show D (M (0, 1)) = (D.comp M) (0, 1) from rfl, ← hDM]
    exact isPositiveFrame_comp_sideBoxDeriv k (T.face_positive F z hz)
  have hdet : planeDet ((halfPlaneCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp M) < 0 := by
    have key : ∀ w : EuclideanSpace ℝ (Fin 2), D w =
        w 0 • D (EuclideanSpace.single 0 1) + w 1 • D (EuclideanSpace.single 1 1) := fun w => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext i
      fin_cases i <;> simp
    rw [key (M (1, 0)), key (M (0, 1))] at hface
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hface
    have hval : planeDet ((halfPlaneCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp M) =
        -((M (1, 0)) 0 * (M (0, 1)) 1 - (M (0, 1)) 0 * (M (1, 0)) 1) := by
      simp [planeDet, halfPlaneCoord]
      ring
    rw [hval, neg_lt_zero]
    refine pos_of_mul_pos_left ?_ hchart.le
    linarith [hface]
  have hdir := mt (re_lt_iff_planeDet_pos ha hHc hHi hH0 hH1 hL hdet.ne).1 hdet.not_gt
  have hl : -a / 4 ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hr : a / 4 ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hne : H (a / 4, 0) ≠ H (-a / 4, 0) := fun e => by
    have := congrArg Prod.fst (hHi ⟨hr, le_rfl, ha.le⟩ ⟨hl, le_rfl, ha.le⟩ e)
    linarith
  have hlt : (H (a / 4, 0)).re < (H (-a / 4, 0)).re := lt_of_le_of_ne (not_lt.1 hdir) fun e =>
    hne (Complex.ext e ((hH0 _ hr).trans (hH0 _ hl).symm))
  simpa [H, G, sideBox_bottom, halfPlaneCoord, neg_div, ← sub_eq_add_neg] using hlt

/-- The edge of a half plane chart. -/
lemma continuous_halfPlaneEdge :
    Continuous fun x : ℝ => halfPlanePoint !₂[0, x, 0] := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- An interval of the boundary free of marked points is run against the direction of one side. -/
theorem exists_side_param_of_interval (hψ : IsPositiveHalfPlaneChart S.orientation ψ)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJo : IsOpen J) (hne : J.Nonempty)
    (hJm : ∀ x ∈ J, ψ (halfPlanePoint !₂[0, x, 0]) ∉ S.marked) :
    ∃ F k, (T.edge (T.side F k)).IsBoundary ∧ ∃ σ : ℝ → ℝ, MapsTo σ J (Ioo 0 1) ∧
      StrictAntiOn σ J ∧
        ∀ x ∈ J, T.face F (sidePath k (σ x)) = ψ (halfPlanePoint !₂[0, x, 0]) := by
  classical
  set e : ℝ → EuclideanHalfSpace 2 := fun x => halfPlanePoint !₂[0, x, 0] with he
  have hec : Continuous e := continuous_halfPlaneEdge
  have hval : ∀ x, (e x).1 = !₂[0, x] := fun x => by
    show (halfPlanePoint !₂[0, x, 0]).1 = _
    rw [val_halfPlanePoint (by simp)]
    simp
  have hbd : ∀ x, ψ (e x) ∈ S.boundary := fun x =>
    hψ.isBoundaryPoint (by simp [hval])
  have hedge : ∀ x ∈ J, ∃ i, ψ (e x) ∈ (T.edge i).inner ∧ (T.edge i).IsBoundary := fun x hx => by
    rcases T.cover (ψ (e x)) with h | ⟨i, hi⟩ | ⟨f, v, hv, h⟩
    · exact absurd h (hJm x hx)
    · refine ⟨i, hi, (T.edge i).isInterior_or_isBoundary.resolve_left fun h => ?_⟩
      exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h hi) (hbd x)
    · exact absurd (hbd x) ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        (h ▸ T.face_mem_interior f hv))
  have hclosed : ∀ i, IsClosed (T.edge i).image := fun i =>
    (isCompact_Icc.image_of_continuousOn (T.edge i).continuousOn).isClosed
  have hcl : ∀ i x, x ∈ J → (ψ (e x) ∈ (T.edge i).image ↔ ψ (e x) ∈ (T.edge i).inner) := by
    refine fun i x hx => ⟨fun ⟨t, ht, htx⟩ => ?_, fun h => image_mono Ioo_subset_Icc_self h⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact absurd (htx ▸ (T.edge i).zero_mem) (hJm x hx)
    · exact absurd (htx ▸ (T.edge i).one_mem) (hJm x hx)
    · exact ⟨t, h, htx⟩
  -- one edge carries the interval
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i, hi, hib⟩ := hedge x₀ hx₀
  have hall : ∀ x ∈ J, ψ (e x) ∈ (T.edge i).inner := by
    intro x hx
    by_contra hxi
    obtain ⟨j, hj, -⟩ := hedge x hx
    obtain ⟨y, hy, hy₁, hy₂⟩ := isPreconnected_closed_iff.1 hJ.isPreconnected
      ((fun x => ψ (e x)) ⁻¹' (T.edge i).image)
      ((fun x => ψ (e x)) ⁻¹' ⋃ j : {j // j ≠ i}, (T.edge j).image)
      ((hclosed i).preimage (hψ.1.continuous.comp hec))
      ((isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hclosed j).preimage (hψ.1.continuous.comp hec))
      (fun y hy => by
        obtain ⟨j, hj, -⟩ := hedge y hy
        rcases eq_or_ne j i with rfl | hji
        exacts [.inl ((hcl _ y hy).2 hj), .inr (mem_iUnion.2 ⟨⟨j, hji⟩, (hcl _ y hy).2 hj⟩)])
      ⟨x₀, hx₀, (hcl i x₀ hx₀).2 hi⟩
      ⟨x, hx, mem_iUnion.2 ⟨⟨j, fun h => hxi (h ▸ hj)⟩, (hcl j x hx).2 hj⟩⟩
    obtain ⟨⟨j', hj'⟩, hyj⟩ := mem_iUnion.1 hy₂
    exact disjoint_left.1 (T.edge_disjoint hj') ((hcl j' y hy).1 hyj) ((hcl i y hy).1 hy₁)
  obtain ⟨⟨F, k⟩, rfl⟩ := T.exists_side_eq i
  have hex : ∀ x ∈ J, ∃ t ∈ Ioo (0 : ℝ) 1, T.face F (sidePath k t) = ψ (e x) := fun x hx => by
    obtain ⟨z, hz, hze⟩ := (T.face_side F k).surjOn (hall x hx)
    rw [← sidePath_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨t, ht, hze⟩
  choose! σ hσm hσ using hex
  have huniq : ∀ x ∈ J, ∀ t ∈ Icc (0 : ℝ) 1, T.face F (sidePath k t) = ψ (e x) → t = σ x := by
    intro x hx t ht htx
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · refine absurd (htx ▸ ?_) (hJm x hx)
      simpa [sidePath] using T.face_vertex_mem_marked F k
    · refine absurd (htx ▸ ?_) (hJm x hx)
      simpa [sidePath] using T.face_vertex_mem_marked F (k + 1)
    · refine sidePath_injective k ((T.face_side F k).injOn ?_ ?_ (htx.trans (hσ x hx).symm)) <;>
        exact sidePath_image k ▸ mem_image_of_mem _ (by first | exact h | exact hσm x hx)
  have hgc : ContinuousOn (fun t => T.face F (sidePath k t)) (Icc 0 1) :=
    (T.face_continuousOn F).comp (continuous_sidePath k).continuousOn fun t ht =>
      sidePath_mem_stdTriangle k ht
  -- the parameter is continuous
  have hσc : ContinuousOn σ J := by
    intro x hx
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (eventually_nhdsWithin_of_forall fun y hy => Ioo_subset_Icc_self (hσm y hy)) fun t ht h => ?_
    refine huniq x hx t ht ?_
    set g : ℝ → S.carrier := fun t => T.face F (sidePath k t)
    have hle : map σ (𝓝[J] x) ≤ 𝓟 (Icc 0 1) := tendsto_principal.2
      (eventually_nhdsWithin_of_forall fun y hy => Ioo_subset_Icc_self (hσm y hy))
    have hne : (𝓝[Icc 0 1] t ⊓ map σ (𝓝[J] x)).NeBot := by
      rw [nhdsWithin, inf_assoc, inf_eq_right.2 hle]
      exact h.clusterPt
    have hto : Tendsto (g ∘ σ) (𝓝[J] x) (𝓝 (ψ (e x))) :=
      ((hψ.1.continuous.comp hec).continuousWithinAt.tendsto).congr'
        (eventually_nhdsWithin_of_forall fun y hy => (hσ y hy).symm)
    have : (𝓝 (g t) ⊓ 𝓝 (ψ (e x))).NeBot :=
      (hne.map g).mono (map_inf_le.trans (inf_le_inf (hgc t ht) (map_map.trans_le hto)))
    exact eq_of_nhds_neBot this
  have hσi : InjOn σ J := fun x hx y hy h => by
    have h' := congrArg (fun q : EuclideanHalfSpace 2 => q.1 1)
      (hψ.1.injective (((hσ x hx).symm.trans (by rw [h])).trans (hσ y hy)))
    simpa [hval] using h'
  refine ⟨F, k, hib, σ, hσm, ?_, hσ⟩
  -- the direction at one point
  have hbox := eventually_mapsTo_sideBox k (hσm x₀ hx₀)
  have hr : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ v ∈ halfSquare a,
      T.face F (sideBox k (σ x₀) v) ∈ ψ '' {q | q.1 1 ∈ J} := by
    have hopen : IsOpen (ψ '' {q | q.1 1 ∈ J}) :=
      hψ.1.isOpenMap _ (hJo.preimage (by fun_prop))
    have h0 : T.face F (sideBox k (σ x₀) (0, 0)) ∈ ψ '' {q | q.1 1 ∈ J} := by
      rw [sideBox_bottom, add_zero, hσ x₀ hx₀]
      exact mem_image_of_mem ψ (by simpa [hval] using hx₀)
    obtain ⟨a₀, ha₀, hA⟩ := (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and hbox |>.exists
    have hc : ContinuousWithinAt (fun v => T.face F (sideBox k (σ x₀) v)) (halfSquare a₀) (0, 0) :=
      ((T.face_continuousOn F).comp
        (contDiff_sideBox k (σ x₀) (n := 0)).continuous.continuousOn hA.1) (0, 0)
          ⟨⟨(neg_neg_of_pos ha₀).le, ha₀.le⟩, le_rfl, ha₀.le⟩
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hc (hopen.mem_nhds h0))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hη ha₀)] with a ha v hv
    have h1 := lt_min_iff.1 ha.2
    refine hsub ⟨?_, ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩, hv.2.1, by linarith [hv.2.2]⟩⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff,
      abs_lt, abs_lt]
    exact ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩, by linarith [hv.2.1], by linarith [hv.2.2]⟩
  obtain ⟨a, ha, ⟨hA₁, hA₂, hA₃⟩, hA₄⟩ :=
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and (hbox.and hr)).exists
  have hlt := T.coord_lt_of_boundary_box hψ hib ha hA₁ hA₂ hA₃ fun v hv =>
    image_subset_range _ _ (hA₄ v hv)
  have hpt : ∀ x ∈ Icc (-a) a, ∃ y ∈ J,
      (invFun ψ (T.face F (sidePath k (σ x₀ + x)))).1 1 = y ∧ σ y = σ x₀ + x := by
    intro x hx
    obtain ⟨q, hq, hqe⟩ := hA₄ (x, 0) ⟨hx, le_rfl, (le_of_lt ha)⟩
    rw [sideBox_bottom] at hqe
    have hq0 : q.1 0 = 0 := by
      refine (isBoundaryPoint_halfPlane q).1 (hψ.isBoundaryPoint_iff.1 ?_)
      rw [hqe]
      exact hib ((T.face_side F k).mapsTo (sidePath_image k ▸ mem_image_of_mem _ (hA₃ x hx)))
    have hqE : e (q.1 1) = q := Subtype.ext (by
      rw [hval]
      ext i
      fin_cases i <;> simp [hq0])
    refine ⟨q.1 1, hq, ?_, (huniq _ hq _ (Ioo_subset_Icc_self (hA₃ x hx)) ?_).symm⟩
    · rw [← hqe, leftInverse_invFun hψ.1.injective q]
    · rw [← hqe, hqE]
  have ha' : (0 : ℝ) < a := ha
  obtain ⟨y₁, hy₁, e₁, f₁⟩ := hpt (a / 4) ⟨by linarith, by linarith⟩
  obtain ⟨y₂, hy₂, e₂, f₂⟩ := hpt (-(a / 4)) ⟨by linarith, by linarith⟩
  rw [sub_eq_add_neg, e₁, e₂] at hlt
  intro u hu v hv huv
  have hmin : min u y₁ ∈ J := by rcases min_choice u y₁ with h | h <;> rwa [h]
  have hmax : max v y₂ ∈ J := by rcases max_choice v y₂ with h | h <;> rwa [h]
  have hI := hJ.out hmin hmax
  have hu' : u ∈ Icc (min u y₁) (max v y₂) := ⟨min_le_left _ _, huv.le.trans (le_max_left _ _)⟩
  have hv' : v ∈ Icc (min u y₁) (max v y₂) := ⟨(min_le_left _ _).trans huv.le, le_max_left _ _⟩
  rcases (hσc.mono hI).strictMonoOn_of_injOn_Icc' (hu'.1.trans hu'.2) (hσi.mono hI) with hm | hm
  · have := hm ⟨min_le_right _ _, hlt.le.trans (le_max_right _ _)⟩
      ⟨(min_le_right _ _).trans hlt.le, le_max_right _ _⟩ hlt
    linarith
  · exact hm hu' hv' huv

variable {p : S.carrier}

omit T in
/-- The edge of a chart about a marked point has no other marked point. -/
lemma notMem_marked_halfPlaneEdge (hψ : IsPositiveHalfPlaneChart S.orientation ψ)
    (h0 : ψ (halfPlanePoint 0) = p) (hm : ∀ x, ψ x ∈ S.marked → ψ x = p) {x : ℝ} (hx : x ≠ 0) :
    ψ (halfPlanePoint !₂[0, x, 0]) ∉ S.marked := fun h => by
  have := congrArg (fun q : EuclideanHalfSpace 2 => q.1 1)
    (hψ.1.injective ((hm _ h).trans h0.symm))
  rw [val_halfPlanePoint (by simp), val_halfPlanePoint (by simp)] at this
  exact hx (by simpa using this)

/-- A parameter on the side over a half of the edge of a chart tends to an end. -/
lemma tendsto_side_param (hp : p ∈ S.marked)
    (hψ : IsPositiveHalfPlaneChart S.orientation ψ) (h0 : ψ (halfPlanePoint 0) = p)
    {F : Fin T.numFaces} {k : Fin 3} {σ : ℝ → ℝ} {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 0) {lim : ℝ}
    (hmem : ∀ᶠ x in l, σ x ∈ Ioo (0 : ℝ) 1 ∧
      T.face F (sidePath k (σ x)) = ψ (halfPlanePoint !₂[0, x, 0]))
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, MapClusterPt t l σ → t = 0 ∨ t = 1 → t = lim) :
    Tendsto σ l (𝓝 lim) ∧ T.face F (sidePath k lim) = p := by
  set g : ℝ → S.carrier := fun t => T.face F (sidePath k t)
  have hgc : ContinuousOn g (Icc 0 1) :=
    (T.face_continuousOn F).comp (continuous_sidePath k).continuousOn fun t ht =>
      sidePath_mem_stdTriangle k ht
  have hle : map σ l ≤ 𝓟 (Icc 0 1) :=
    tendsto_principal.2 (hmem.mono fun x h => Ioo_subset_Icc_self h.1)
  have hto : Tendsto (g ∘ σ) l (𝓝 p) := by
    refine Tendsto.congr' (hmem.mono fun x h => h.2.symm) ?_
    rw [← h0]
    refine ((hψ.1.continuous.comp continuous_halfPlaneEdge).tendsto' 0 _ ?_).mono_left hl
    refine congrArg ψ (Subtype.ext ?_)
    ext i
    fin_cases i <;> simp [halfPlanePoint]
  have hclu : ∀ t ∈ Icc (0 : ℝ) 1, MapClusterPt t l σ → t = lim ∧ g t = p := by
    intro t ht h
    have hne : (𝓝[Icc 0 1] t ⊓ map σ l).NeBot := by
      rw [nhdsWithin, inf_assoc, inf_eq_right.2 hle]
      exact h.clusterPt
    have : (𝓝 (g t) ⊓ 𝓝 p).NeBot :=
      (hne.map g).mono (map_inf_le.trans (inf_le_inf (hgc t ht) (map_map.trans_le hto)))
    have hgt : g t = p := eq_of_nhds_neBot this
    refine ⟨hlim t ht h ?_, hgt⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h' | h' | h'
    exacts [.inl h', .inr h', absurd (hgt ▸ hp) fun hm' => by
      obtain ⟨u, hu, hue⟩ := (T.face_side F k).mapsTo (sidePath_image k ▸ mem_image_of_mem _ h')
      refine (T.edge (T.side F k)).notMem_marked u hu ?_
      rw [hue]
      exact hm']
  refine ⟨isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (hmem.mono fun x h => Ioo_subset_Icc_self h.1) fun t ht h => (hclu t ht h).1, ?_⟩
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_mapClusterPt hle
  obtain ⟨rfl, e⟩ := hclu t ht h
  exact e

/-- At a boundary marked point the following segment of the boundary lies on a side that starts
there. -/
theorem exists_boundary_side_start (hp : p ∈ S.marked)
    (hψ : IsPositiveHalfPlaneChart S.orientation ψ) (h0 : ψ (halfPlanePoint 0) = p)
    (hm : ∀ x, ψ x ∈ S.marked → ψ x = p) :
    ∃ F k, T.face F (stdTriangleVertex k) = p ∧ (T.edge (T.side F k)).IsBoundary ∧
      ∀ δ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ s ∈ Ioo (0 : ℝ) 1, s < δ ∧
        T.face F (sidePath k s) = ψ (halfPlanePoint !₂[0, -r, 0]) := by
  have hJm : ∀ x ∈ Iio (0 : ℝ), ψ (halfPlanePoint !₂[0, x, 0]) ∉ S.marked :=
    fun x hx => notMem_marked_halfPlaneEdge hψ h0 hm (ne_of_lt hx)
  obtain ⟨F, k, hib, σ, hσm, hanti, hσ⟩ :=
    T.exists_side_param_of_interval hψ ordConnected_Iio isOpen_Iio ⟨-1, by norm_num⟩ hJm
  have hbound : ∀ t, MapClusterPt t (𝓝[<] 0) σ → t < 1 := fun t h => by
    have h1 : ∀ᶠ x in 𝓝[<] (0 : ℝ), σ x ∈ Iic (σ (-1)) := by
      filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with x hx
      exact (hanti (by norm_num) hx.2 hx.1).le
    exact lt_of_le_of_lt (isClosed_Iic.mem_of_mapClusterPt h h1)
      (hσm (show (-1 : ℝ) ∈ Iio 0 by norm_num)).2
  obtain ⟨hlim, hend⟩ := T.tendsto_side_param hp hψ h0 (F := F) (k := k) (σ := σ)
    (nhdsWithin_le_nhds (s := Iio 0)) (lim := 0)
    (eventually_nhdsWithin_of_forall fun x hx => ⟨hσm hx, hσ x hx⟩)
    fun t _ h h' => h'.resolve_right (hbound t h).ne
  refine ⟨F, k, by simpa [sidePath] using hend, hib, fun δ hδ => ?_⟩
  have hneg : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[<] 0) := by
    simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
  filter_upwards [hneg.eventually (hlim.eventually (Iio_mem_nhds hδ)),
    hneg.eventually eventually_mem_nhdsWithin] with r hr hr'
  exact ⟨σ (-r), hσm hr', hr, hσ _ hr'⟩

/-- At a boundary marked point the preceding segment of the boundary lies on a side that ends
there. -/
theorem exists_boundary_side_stop (hp : p ∈ S.marked)
    (hψ : IsPositiveHalfPlaneChart S.orientation ψ) (h0 : ψ (halfPlanePoint 0) = p)
    (hm : ∀ x, ψ x ∈ S.marked → ψ x = p) :
    ∃ F k, T.face F (stdTriangleVertex (k + 1)) = p ∧ (T.edge (T.side F k)).IsBoundary ∧
      ∀ δ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ s ∈ Ioo (0 : ℝ) 1, 1 - δ < s ∧
        T.face F (sidePath k s) = ψ (halfPlanePoint !₂[0, r, 0]) := by
  have hJm : ∀ x ∈ Ioi (0 : ℝ), ψ (halfPlanePoint !₂[0, x, 0]) ∉ S.marked :=
    fun x hx => notMem_marked_halfPlaneEdge hψ h0 hm (ne_of_gt hx)
  obtain ⟨F, k, hib, σ, hσm, hanti, hσ⟩ :=
    T.exists_side_param_of_interval hψ ordConnected_Ioi isOpen_Ioi ⟨1, by norm_num⟩ hJm
  have hbound : ∀ t, MapClusterPt t (𝓝[>] 0) σ → 0 < t := fun t h => by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), σ x ∈ Ici (σ 1) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
      exact (hanti hx.1 (show (1 : ℝ) ∈ Ioi 0 by norm_num) hx.2).le
    exact (hσm (show (1 : ℝ) ∈ Ioi 0 by norm_num)).1.trans_le
      (isClosed_Ici.mem_of_mapClusterPt h h1)
  obtain ⟨hlim, hend⟩ := T.tendsto_side_param hp hψ h0 (F := F) (k := k) (σ := σ)
    (nhdsWithin_le_nhds (s := Ioi 0)) (lim := 1)
    (eventually_nhdsWithin_of_forall fun x hx => ⟨hσm hx, hσ x hx⟩)
    fun t _ h h' => h'.resolve_left (hbound t h).ne'
  refine ⟨F, k, by simpa [sidePath] using hend, hib, fun δ hδ => ?_⟩
  filter_upwards [hlim.eventually (Ioi_mem_nhds (sub_lt_self 1 hδ)),
    eventually_mem_nhdsWithin] with r hr hr'
  exact ⟨σ r, hσm hr', hr, hσ r hr'⟩

end Canon.IdealTriangulation
