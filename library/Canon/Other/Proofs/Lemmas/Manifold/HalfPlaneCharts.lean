import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.HalfCharts
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryDegree

/-!
# Regions of a surface as surfaces with boundary

A subset of an oriented surface that is, in a smooth chart round each of its points, the half
plane where the first coordinate is not negative, is an oriented surface with boundary on the
half-plane model. Its boundary is the set of its points at which that coordinate vanishes.

## Main results

* `Canon.SurfaceBoundary.exists_orientation_of_halfCharts`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.SurfaceBoundary

/-- The plane with the first coordinate turned into the height. -/
def heightEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] Plane :=
  (((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans planeEquiv.symm

lemma planeEquiv_heightEquiv (v : EuclideanSpace ℝ (Fin 2)) :
    (planeEquiv (heightEquiv v)).2 = v 0 := by
  simp only [heightEquiv, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

lemma heightEquiv_mem_range {v : EuclideanSpace ℝ (Fin 2)} :
    heightEquiv v ∈ range (((𝓡 1).prod (𝓡∂ 1)) : HalfPlane → Plane) ↔ 0 ≤ v 0 := by
  rw [range_model, mem_preimage, mem_ofPred_eq, planeEquiv_heightEquiv]

lemma symm_heightEquiv_mem_range (q : HalfPlane) :
    heightEquiv.symm (((𝓡 1).prod (𝓡∂ 1)) q) ∈ range (𝓡∂ 2) := by
  rw [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, ← heightEquiv_mem_range,
    ContinuousLinearEquiv.apply_symm_apply]
  exact mem_range_self q

/-- The half plane in either of the two coordinate conventions. -/
def heightHomeomorph : EuclideanHalfSpace 2 ≃ₜ HalfPlane where
  toFun q := ((𝓡 1).prod (𝓡∂ 1)).symm (heightEquiv q.val)
  invFun h := (𝓡∂ 2).symm (heightEquiv.symm (((𝓡 1).prod (𝓡∂ 1)) h))
  left_inv q := by
    show (𝓡∂ 2).symm (heightEquiv.symm (((𝓡 1).prod (𝓡∂ 1)) _)) = q
    rw [((𝓡 1).prod (𝓡∂ 1)).right_inv (heightEquiv_mem_range.2 q.2),
      ContinuousLinearEquiv.symm_apply_apply]
    exact (𝓡∂ 2).left_inv q
  right_inv h := by
    show ((𝓡 1).prod (𝓡∂ 1)).symm (heightEquiv ((𝓡∂ 2) ((𝓡∂ 2).symm _))) = h
    rw [(𝓡∂ 2).right_inv (symm_heightEquiv_mem_range h),
      ContinuousLinearEquiv.apply_symm_apply]
    exact ((𝓡 1).prod (𝓡∂ 1)).left_inv h
  continuous_toFun := ((𝓡 1).prod (𝓡∂ 1)).continuous_symm.comp
    (heightEquiv.continuous.comp continuous_subtype_val)
  continuous_invFun := (𝓡∂ 2).continuous_symm.comp
    (heightEquiv.symm.continuous.comp ((𝓡 1).prod (𝓡∂ 1)).continuous)

variable {M : Type} [TopologicalSpace M] {L : Set M}

/-- A chart of the surface in which the region is the upper half, as a chart of the region. -/
def regionChart (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))) (p : L)
    (h : ∀ y ∈ e.source, y ∈ L ↔ 0 ≤ e y 0) : OpenPartialHomeomorph L HalfPlane :=
  (halfChart e p h).transHomeomorph heightHomeomorph

variable {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))} {p : L}
  {h : ∀ y ∈ e.source, y ∈ L ↔ 0 ≤ e y 0}

lemma regionChart_apply {y : L} (hy : (y : M) ∈ e.source) :
    ((𝓡 1).prod (𝓡∂ 1)) (regionChart e p h y) = heightEquiv (e y) := by
  have hy' : e y ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact (h y hy).1 y.2
  show ((𝓡 1).prod (𝓡∂ 1)) (((𝓡 1).prod (𝓡∂ 1)).symm
    (heightEquiv ((𝓡∂ 2) ((𝓡∂ 2).symm (e y))))) = _
  rw [(𝓡∂ 2).right_inv hy']
  exact ((𝓡 1).prod (𝓡∂ 1)).right_inv (heightEquiv_mem_range.2 ((h y hy).1 y.2))

lemma symm_regionChart_apply {z : Plane}
    (hz : z ∈ ((regionChart e p h).extend ((𝓡 1).prod (𝓡∂ 1))).target) :
    ((((regionChart e p h).extend ((𝓡 1).prod (𝓡∂ 1))).symm z : L) : M) =
      e.symm (heightEquiv.symm z) ∧ heightEquiv.symm z ∈ e.target := by
  set c := (regionChart e p h).extend ((𝓡 1).prod (𝓡∂ 1))
  have hy : (((c.symm z : L)) : M) ∈ e.source := by
    have := c.map_target hz
    rw [OpenPartialHomeomorph.extend_source] at this
    exact this
  have heq : z = heightEquiv (e (c.symm z : L)) :=
    (c.right_inv hz).symm.trans (regionChart_apply hy)
  have heq' : heightEquiv.symm z = e (c.symm z : L) := by
    rw [ContinuousLinearEquiv.symm_apply_eq]; exact heq
  rw [heq', e.left_inv hy]
  exact ⟨rfl, e.map_source hy⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- A subset of an oriented surface cut out by half-plane charts is an oriented surface with
boundary, and its boundary is where the first coordinate vanishes. -/
theorem exists_orientation_of_halfCharts (o : ManifoldOrientation (𝓡 2) M)
    (h : ∀ x ∈ L, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)), x ∈ e.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ∀ y ∈ e.source, y ∈ L ↔ 0 ≤ e y 0) :
    ∃ (_ : ChartedSpace HalfPlane L) (_ : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ L),
      Nonempty (ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) L) ∧
        ∀ x : L, x ∈ ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) L ↔
          (x : M) ∈ frontier L := by
  choose e hes hsm hsymm hiff using fun x : L => h x x.2
  let c : L → OpenPartialHomeomorph L HalfPlane := fun x => regionChart (e x) x (hiff x)
  let cs : ChartedSpace HalfPlane L :=
    { atlas := range c
      chartAt := c
      mem_chart_source := fun x => hes x
      chart_mem_atlas := fun x => mem_range_self x }
  have hI : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ L := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have hT : ContDiffOn ℝ ∞ (fun z => heightEquiv (e b ((e a).symm (heightEquiv.symm z))))
        (heightEquiv.symm ⁻¹' ((e a).target ∩ (e a).symm ⁻¹' (e b).source)) :=
      heightEquiv.contDiff.comp_contDiffOn
        ((contMDiffOn_iff_contDiffOn.1 ((hsm b).comp ((hsymm a).mono inter_subset_left)
          inter_subset_right)).comp heightEquiv.symm.contDiff.contDiffOn fun z hz => hz)
    have hmem : ∀ z ∈ ((𝓡 1).prod (𝓡∂ 1)).symm ⁻¹' ((c a).symm ≫ₕ c b).source ∩
        range ((𝓡 1).prod (𝓡∂ 1)),
        z ∈ ((c a).extend ((𝓡 1).prod (𝓡∂ 1))).target ∧
          ((c a).symm (((𝓡 1).prod (𝓡∂ 1)).symm z) : L).1 ∈ (e b).source := by
      rintro z ⟨⟨hz, hzb⟩, hzr⟩
      exact ⟨by rw [OpenPartialHomeomorph.extend_target]; exact ⟨hz, hzr⟩, hzb⟩
    refine (hT.mono fun z hz => ?_).congr fun z hz => ?_
    · obtain ⟨hz1, hz2⟩ := hmem z hz
      obtain ⟨hv, ht⟩ := symm_regionChart_apply hz1
      refine ⟨ht, ?_⟩
      show (e a).symm _ ∈ (e b).source
      rw [← hv]; exact hz2
    · obtain ⟨hz1, hz2⟩ := hmem z hz
      show ((𝓡 1).prod (𝓡∂ 1)) (c b ((c a).symm (((𝓡 1).prod (𝓡∂ 1)).symm z))) = _
      rw [regionChart_apply hz2]
      exact congrArg (fun v => heightEquiv (e b v)) (symm_regionChart_apply hz1).1
  have hval : ∀ x : L, ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ (Subtype.val : L → M) x := by
    intro x
    have h1 : ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun y => heightEquiv.symm (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x y)) x :=
      heightEquiv.symm.contDiff.contMDiff.contMDiffAt.comp x contMDiffAt_extChartAt
    have hx : heightEquiv.symm (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x x) = e x x := by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      exact regionChart_apply (hes x)
    have h2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (e x).symm
        (heightEquiv.symm (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x x)) :=
      hx ▸ (hsymm x).contMDiffAt ((e x).open_target.mem_nhds ((e x).map_source (hes x)))
    refine (h2.comp (f := fun y => heightEquiv.symm (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x y)) x
      h1).congr_of_eventuallyEq ?_
    filter_upwards [(c x).open_source.mem_nhds (hes x)] with y hy
    show (y : M) = (e x).symm (heightEquiv.symm (((𝓡 1).prod (𝓡∂ 1)) (c x y)))
    rw [regionChart_apply hy, ContinuousLinearEquiv.symm_apply_apply, (e x).left_inv hy]
  have hbij : ∀ x : L, Function.Bijective
      (differential ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) (Subtype.val : L → M) x) := by
    intro x
    have he : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Plane) (fun y => heightEquiv (e x y)) (x : M) :=
      (heightEquiv.contDiff (n := ∞)).contMDiff.contMDiffAt.comp _
        ((hsm x).contMDiffAt ((e x).open_source.mem_nhds (hes x))) |>.mdifferentiableAt (by simp)
    have hcomp : mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, Plane)
        (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x) x =
        (mfderiv (𝓡 2) 𝓘(ℝ, Plane) (fun y => heightEquiv (e x y)) (x : M)).comp
          (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) (Subtype.val : L → M) x) := by
      rw [← mfderiv_comp x he ((hval x).mdifferentiableAt (by simp))]
      refine Filter.EventuallyEq.mfderiv_eq ?_
      filter_upwards [(c x).open_source.mem_nhds (hes x)] with y hy
      exact regionChart_apply hy
    have hinj : Function.Injective
        (differential ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) (Subtype.val : L → M) x) := fun u v huv => by
      refine (isInvertible_mfderiv_extChartAt (I := (𝓡 1).prod (𝓡∂ 1))
        (mem_extChartAt_source x)).bijective.1 ?_
      rw [hcomp]
      exact congrArg (fun w => mfderiv (𝓡 2) 𝓘(ℝ, Plane) (fun y => heightEquiv (e x y)) (x : M) w)
        huv
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_plane, finrank_euclideanSpace_fin])).1 hinj⟩
  refine ⟨cs, hI, ⟨o.comap Subtype.val (fun x => (hval x).of_le (by simp)) hbij⟩, fun x => ?_⟩
  rw [mem_boundary_iff (mem_chart_source HalfPlane x)]
  have hc : (coord x x).2 = e x x 0 := by
    rw [← planeEquiv_heightEquiv]
    exact congrArg (fun v => (planeEquiv v).2) (regionChart_apply (hes x))
  rw [hc, frontier, Set.mem_sdiff]
  constructor
  · intro h0
    refine ⟨subset_closure x.2, fun hi => ?_⟩
    have hev : ∀ᶠ v in 𝓝 (e x x), 0 ≤ v 0 := by
      have hmap : Filter.map (e x) (𝓝 (x : M)) = 𝓝 (e x x) := (e x).map_nhds_eq (hes x)
      rw [← hmap]
      refine Filter.eventually_map.2 ?_
      filter_upwards [(e x).open_source.mem_nhds (hes x), mem_interior_iff_mem_nhds.1 hi]
        with y hy hyL
      exact (hiff x y hy).1 hyL
    have hlim : Tendsto (fun s : ℝ => e x x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (𝓝[<] 0) (𝓝 (e x x)) := by
      refine (Continuous.tendsto' ?_ _ _ (by simp)).mono_left nhdsWithin_le_nhds
      fun_prop
    obtain ⟨s, hs, hs0⟩ := ((hlim.eventually hev).and self_mem_nhdsWithin).exists
    simp [h0] at hs
    exact absurd (hs0 : s < 0) (not_lt.2 hs)
  · rintro ⟨-, hi⟩
    by_contra h0
    have h1 : 0 < e x x 0 := lt_of_le_of_ne ((hiff x x (hes x)).1 x.2) (Ne.symm h0)
    refine hi (mem_interior.2 ⟨(e x).source ∩ e x ⁻¹' {z | 0 < z 0}, fun y hy =>
      (hiff x y hy.1).2 (le_of_lt hy.2), (e x).continuousOn.isOpen_inter_preimage (e x).open_source
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)), hes x, h1⟩)

end Canon.SurfaceBoundary
