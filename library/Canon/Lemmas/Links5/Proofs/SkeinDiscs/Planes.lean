/-
Families of discs in a surface as families of embedded planes of its oriented surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.TameLoop
import Canon.Bridge.Proofs.SkeinHomology.Points.NearbyPlanes
import Canon.Bridge.Proofs.SkeinHomology.Points.StandardPlane
import Canon.Bridge.Proofs.SkeinHomology.Points.Value
import Canon.Published5.SkeinDiscs

/-!
# Families of discs as embedded planes

Skein categories are a value on the embedded planes of the oriented surface of an atlas.  The
families of discs of the official version are these planes read on the surface itself.

## Main definitions

* `Links5.SkeinDiscs.planeHom`: an embedding of the plane in a surface as an embedded plane of its
  oriented surface.
* `Links5.SkeinDiscs.toPlanes`: the families of discs in an open set as families of embedded planes
  of a surface that is mapped onto it.

## Main results

* `Links5.SkeinDiscs.bijective_toPlanes`: these are all the families of embedded planes.
-/

open CategoryTheory Set Filter Topology Function TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge RibbonGraphB
open Published5.SkeinDiscs (DiscFamily)
open scoped Manifold ContDiff

noncomputable section

namespace Links5.SkeinDiscs

universe u v

section Hom

variable {M : Type v} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The points of a surface as points of its oriented surface. -/
def orientedPoint (p : M) : orientedSurface.{u} M :=
  ULift.up.{u} p

instance : (orientedSurface.{u} M).corners.Boundaryless :=
  ⟨by
    change range (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv planeEquiv) = univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range]
    simp⟩

theorem contMDiff_orientedPoint :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (orientedSurface.{u} M).corners ∞ (orientedPoint.{u} (M := M)) :=
  fun p => by
    refine contMDiffAt_iff_target.2 ⟨continuous_uliftUp.continuousAt, ?_⟩
    exact planeEquiv.contDiff.contMDiff.contMDiffAt.comp p contMDiffAt_extChartAt

theorem mfderiv_orientedPoint (p : M) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (orientedSurface.{u} M).corners (orientedPoint.{u} (M := M)) p =
      (planeEquiv : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  refine ((contMDiff_orientedPoint p).mdifferentiableAt (by simp)).mfderiv.trans ?_
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  refine (planeEquiv.hasFDerivAt.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [(chartAt (ℝ × ℝ) p).open_target.mem_nhds (mem_chart_target _ p)] with y hy
  exact congrArg planeEquiv ((chartAt (ℝ × ℝ) p).right_inv hy)

theorem mfderiv_surfacePoint (x : orientedSurface.{u} M) :
    mfderiv (orientedSurface.{u} M).corners 𝓘(ℝ, ℝ × ℝ) (surfacePoint.{u} (M := M)) x =
      (planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) := by
  have h := mfderiv_comp (I := (orientedSurface.{u} M).corners) (I' := 𝓘(ℝ, ℝ × ℝ))
    (I'' := (orientedSurface.{u} M).corners) x
    ((contMDiff_orientedPoint (surfacePoint x)).mdifferentiableAt (by simp))
    ((contMDiff_surfacePoint x).mdifferentiableAt (by simp))
  have hid : orientedPoint.{u} ∘ surfacePoint.{u} (M := M) = id := rfl
  rw [hid, mfderiv_id, mfderiv_orientedPoint] at h
  refine ContinuousLinearMap.ext fun v => (planeEquiv.symm_apply_eq.2 ?_).symm
  exact congrArg (fun L => L v) h

variable (φ : PlaneEmbedding M)

/-- An embedding of the plane, read between the oriented surfaces. -/
def orientedMap (x : orientedSurface.{max u v} (ℝ × ℝ)) : orientedSurface.{u} M :=
  orientedPoint (φ.toFun (surfacePoint x))

theorem contMDiff_orientedMap : ContMDiff (orientedSurface.{max u v} (ℝ × ℝ)).corners
    (orientedSurface.{u} M).corners ∞ (orientedMap.{u} φ) :=
  contMDiff_orientedPoint.comp (φ.contMDiff.comp contMDiff_surfacePoint)

theorem mfderiv_orientedMap (x : orientedSurface.{max u v} (ℝ × ℝ)) {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hL : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ.toFun (surfacePoint x) = L) :
    mfderiv (orientedSurface.{max u v} (ℝ × ℝ)).corners (orientedSurface.{u} M).corners
        (orientedMap φ) x =
      (planeEquiv : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp (L.comp
        (planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)) := by
  subst hL
  have h : orientedMap.{u} φ = orientedPoint ∘ φ.toFun ∘ surfacePoint := rfl
  rw [h, mfderiv_comp x ((contMDiff_orientedPoint _).mdifferentiableAt (by simp))
      (((φ.contMDiff.comp contMDiff_surfacePoint) x).mdifferentiableAt (by simp)),
    mfderiv_comp x ((φ.contMDiff _).mdifferentiableAt (by simp))
      ((contMDiff_surfacePoint x).mdifferentiableAt (by simp)), mfderiv_surfacePoint]
  exact congrArg (fun A => ContinuousLinearMap.comp A _) (mfderiv_orientedPoint _)

theorem bijective_mfderiv_orientedMap (x : orientedSurface.{max u v} (ℝ × ℝ)) :
    Bijective (mfderiv (orientedSurface.{max u v} (ℝ × ℝ)).corners (orientedSurface.{u} M).corners
      (orientedMap.{u} φ) x) := by
  have hL := injective_of_det_pos (φ.det_pos (surfacePoint x))
  have h : ∀ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, Injective L → Bijective L := fun L h =>
    ⟨h, (LinearMap.injective_iff_surjective (f := (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))).1 h⟩
  rw [mfderiv_orientedMap φ x rfl]
  exact planeEquiv.bijective.comp ((h _ hL).comp planeEquiv.symm.bijective)

/-- **An embedding of the plane as an embedded plane** of the oriented surface. -/
def planeHom : Surface.plane.{max u v} false ⟶ orientedSurface.{u} M :=
  standardPlane.{max u v} ≫ (⟨⟨orientedMap φ, (contMDiff_orientedMap φ).continuous⟩,
    ⟨fun _ _ h => ULift.down_injective (φ.injective (ULift.up_injective h)), fun x =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun y => contMDiff_orientedMap φ y)
        (bijective_mfderiv_orientedMap φ x)⟩,
    fun x => Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (mfderiv_orientedMap φ x rfl)
      ((φ.det_pos (surfacePoint x)).trans_eq
        (LinearMap.det_conj _ planeEquiv.toLinearEquiv).symm)⟩ :
    Surface.OrientedEmbedding (orientedSurface.{max u v} (ℝ × ℝ)) (orientedSurface.{u} M))

theorem planeMap_planeHom : planeMap (planeHom.{u} φ) = φ.toFun := by
  funext p
  have h := congrFun planeMap_standardPlane.{max u v} p
  exact (congrArg surfacePoint (embeddedPlane_comp standardPlane.{max u v} _
    (planeCoord p))).trans (congrArg φ.toFun h)

end Hom

section Topology

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {r : ℕ} {U : Opens M}

/-- Near a disc and a point of it the discs lie in a chart, and their derivatives there are near
each other. -/
theorem eventually_norm_iteratedFDeriv_lt (e : DiscFamily r U) (i : Fin r) {p : ℝ × ℝ}
    {c : OpenPartialHomeomorph M (ℝ × ℝ)} (hc : c ∈ atlas (ℝ × ℝ) M) (hp : e.map i p ∈ c.source)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : DiscFamily r U × (ℝ × ℝ) in 𝓝 (e, p), q.1.map i q.2 ∈ c.source ∧
      ‖iteratedFDeriv ℝ n (c ∘ q.1.map i) q.2 - iteratedFDeriv ℝ n (c ∘ e.map i) q.2‖ < ε := by
  obtain ⟨K, hK, hpK, hKc⟩ := exists_compact_subset
    (c.open_source.preimage (e.contMDiff i).continuous) hp
  have hW : IsOpen {e' : DiscFamily r U | MapsTo (e'.map i) K c.source ∧ ∀ p ∈ K, ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m (c ∘ e'.map i) p - iteratedFDeriv ℝ m (c ∘ e.map i) p‖ < ε} :=
    isOpen_generateFrom_of_mem ⟨e, i, c, hc, K, n, ε, hK, hKc, hε, rfl⟩
  filter_upwards [prod_mem_nhds (hW.mem_nhds ⟨hKc, fun p _ m _ => by simpa using hε⟩)
    (mem_interior_iff_mem_nhds.1 hpK)] with q hq
  exact ⟨hq.1.1 hq.2, hq.1.2 _ hq.2 n le_rfl⟩

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

theorem continuousAt_iteratedFDeriv (e : DiscFamily r U) (i : Fin r) {p : ℝ × ℝ}
    {c : OpenPartialHomeomorph M (ℝ × ℝ)} (hc : c ∈ atlas (ℝ × ℝ) M) (hp : e.map i p ∈ c.source)
    (n : ℕ) : ContinuousAt (fun q : DiscFamily r U × (ℝ × ℝ) =>
      iteratedFDeriv ℝ n (c ∘ q.1.map i) q.2) (e, p) := by
  have hd : ContinuousAt (fun q : DiscFamily r U × (ℝ × ℝ) =>
      iteratedFDeriv ℝ n (c ∘ e.map i) q.2) (e, p) := by
    have h : ContDiffAt ℝ ∞ (c ∘ e.map i) p :=
      contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas hc) hp).comp p (e.contMDiff i p))
    have h2 : ContinuousAt (iteratedFDeriv ℝ n (c ∘ e.map i)) p := by
      exact (h.iteratedFDeriv_right (m := 0) (i := n)
        (by rw [zero_add]; exact mod_cast le_top)).continuousAt
    exact h2.comp (f := Prod.snd) (x := (e, p)) continuousAt_snd
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_norm_iteratedFDeriv_lt e i hc hp n (half_pos hε),
    Metric.tendsto_nhds.1 hd _ (half_pos hε)] with q h1 h2
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add (by rw [dist_eq_norm]; exact h1.2) h2).trans_eq
    (add_halves ε))

theorem continuous_map (i : Fin r) :
    Continuous fun q : DiscFamily r U × (ℝ × ℝ) => q.1.map i q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨e, p⟩ => ?_
  have hc := chart_mem_atlas (ℝ × ℝ) (e.map i p)
  have hp := mem_chart_source (ℝ × ℝ) (e.map i p)
  set c := chartAt (ℝ × ℝ) (e.map i p)
  have h : ContinuousAt (fun q : DiscFamily r U × (ℝ × ℝ) => c (q.1.map i q.2)) (e, p) := by
    have := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).continuous.continuousAt.comp
      (continuousAt_iteratedFDeriv e i hc hp 0)
    simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using this
  refine ((c.continuousAt_symm (c.map_source hp)).comp (x := (e, p)) h).congr ?_
  filter_upwards [eventually_norm_iteratedFDeriv_lt e i hc hp 0 one_pos] with q hq
  exact c.left_inv hq.1

theorem continuousAt_fderiv (e : DiscFamily r U) (i : Fin r) {p : ℝ × ℝ}
    {c : OpenPartialHomeomorph M (ℝ × ℝ)} (hc : c ∈ atlas (ℝ × ℝ) M)
    (hp : e.map i p ∈ c.source) : ContinuousAt (fun q : DiscFamily r U × (ℝ × ℝ) =>
      fderiv ℝ (c ∘ q.1.map i) q.2) (e, p) := by
  refine ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).continuous.continuousAt.comp
      (continuousAt_iteratedFDeriv e i hc hp 1)).congr (Eventually.of_forall fun q => ?_)
  exact ContinuousLinearMap.ext fun v => by simp [iteratedFDeriv_one_apply]

end Topology

section Space

variable {M : Type v} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {r : ℕ} {U : Opens M}

/-- A disc of a family as an embedding of the plane. -/
def disc (e : DiscFamily r U) (i : Fin r) : PlaneEmbedding M where
  toFun := e.map i
  contMDiff := e.contMDiff i
  injective p q h := (e.injective i i p q h).2
  det_pos := e.det_pos i

theorem planeEmbedding_planeHom (φ : PlaneEmbedding M) : planeEmbedding (planeHom.{u} φ) = φ := by
  have h : ∀ ψ : PlaneEmbedding M, ψ.toFun = φ.toFun → ψ = φ := fun ψ h => by
    cases ψ
    cases φ
    cases h
    rfl
  exact h _ (planeMap_planeHom φ)

theorem embeddedPlane_planeHom (φ : PlaneEmbedding M) (z : ℂ) :
    embeddedPlane (planeHom.{u} φ) z = orientedPoint (φ.toFun (planeCoord.symm z)) := by
  rw [← congrFun (planeMap_planeHom.{u} φ), planeMap, planeCoord.apply_symm_apply]
  rfl

/-- A family of discs as embedded planes of the oriented surface. -/
def discPlanes (e : DiscFamily r U) : TamePlanes (orientedSurface.{u} M) r :=
  ⟨⟨fun i => planeHom (disc e i), fun i j hij => by
    simp only [onFun, range_toContinuousMap]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    rw [embeddedPlane_planeHom, embeddedPlane_planeHom] at hw
    exact hij.symm (e.injective j i _ _ (ULift.up_injective hw)).1⟩⟩

theorem continuous_orientedPoint : Continuous (orientedPoint.{u} (M := M)) :=
  continuous_uliftUp

theorem continuous_discPlanes : Continuous (discPlanes.{u} (M := M) (r := r) (U := U)) := by
  refine TamePlanes.continuous_iff.2 ⟨continuous_planesInto fun i => ?_, fun χ i => ?_⟩
  · refine ((continuous_orientedPoint.{u} (M := M)).comp ((continuous_map i).comp
      (continuous_fst.prodMk (planeCoord.symm.continuous.comp continuous_snd)))).congr fun q => ?_
    exact (embeddedPlane_planeHom (disc q.1 i) q.2).symm
  · rintro ⟨e, z⟩ hz
    refine ContinuousAt.continuousWithinAt ?_
    have hc := chart_mem_atlas (ℝ × ℝ) (e.map i (planeCoord.symm z))
    have hp := mem_chart_source (ℝ × ℝ) (e.map i (planeCoord.symm z))
    set p := planeCoord.symm z with hpz
    set c := chartAt (ℝ × ℝ) (e.map i p)
    let G : ℝ × ℝ → ℂ := fun y => embeddedPlaneChart χ (orientedPoint (c.symm y))
    have hG : ContDiffAt ℝ ∞ G (c (e.map i p)) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ c.symm (c (e.map i p)) :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) (c.map_source hp)
      have h2 := contMDiff_orientedPoint.{u} (c.symm (c (e.map i p)))
      have h3 : ContMDiffAt (orientedSurface.{u} M).corners 𝓘(ℝ, ℂ) ∞ (embeddedPlaneChart χ)
          (orientedPoint (c.symm (c (e.map i p)))) := by
        refine (contMDiffOn_embeddedPlaneChart χ).contMDiffAt
          ((isOpenEmbedding_embeddedPlane χ).isOpen_range.mem_nhds ?_)
        rw [c.left_inv hp]
        exact (embeddedPlane_planeHom (disc e i) z) ▸ hz
      have h4 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (orientedSurface.{u} M).corners ∞
          (orientedPoint.{u} ∘ c.symm) (c (e.map i p)) := h2.comp _ h1
      exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := embeddedPlaneChart χ)
        (f := orientedPoint.{u} ∘ c.symm) _ h3 h4)
    have hq : ContinuousAt (fun q : DiscFamily r U × ℂ => (q.1, planeCoord.symm q.2)) (e, z) :=
      (continuous_fst.prodMk (planeCoord.symm.continuous.comp continuous_snd)).continuousAt
    have hev0 : ContinuousAt (fun q : DiscFamily r U × ℂ =>
        c (q.1.map i (planeCoord.symm q.2))) (e, z) :=
      (c.continuousAt hp).comp (f := fun q : DiscFamily r U × ℂ => q.1.map i (planeCoord.symm q.2))
        (x := (e, z)) ((continuous_map i).continuousAt.comp hq)
    have hev : ∀ᶠ q : DiscFamily r U × ℂ in 𝓝 (e, z),
        (fderiv ℝ G (c (q.1.map i (planeCoord.symm q.2)))).comp
          ((fderiv ℝ (c ∘ q.1.map i) (planeCoord.symm q.2)).comp
            (planeCoordVec.symm : ℂ →L[ℝ] ℝ × ℝ)) =
          fderiv ℝ (planeRead χ ((discPlanes.{u} q.1).planes.1 i)) q.2 := by
      have hd : ∀ᶠ y in 𝓝 (c (e.map i p)), DifferentiableAt ℝ G y :=
        ((hG.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy =>
          hy.differentiableAt (by simp)
      filter_upwards [hev0.eventually hd, hq.eventually
        (eventually_norm_iteratedFDeriv_lt e i hc hp 0 one_pos)] with q h1 h2
      have h3 : DifferentiableAt ℝ (c ∘ q.1.map i) (planeCoord.symm q.2) :=
        (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas hc) h2.1).comp _
            (q.1.contMDiff i _))).differentiableAt (by simp)
      refine ((h1.hasFDerivAt.comp q.2 (h3.hasFDerivAt.comp q.2
        (hasFDerivAt_planeCoord_symm q.2))).congr_of_eventuallyEq ?_).fderiv.symm
      filter_upwards [(((q.1.contMDiff i).continuous.comp
        planeCoord.symm.continuous).continuousAt.preimage_mem_nhds
          (c.open_source.mem_nhds h2.1))] with w hw
      show embeddedPlaneChart χ (embeddedPlane _ w) =
        embeddedPlaneChart χ (orientedPoint (c.symm (c (q.1.map i (planeCoord.symm w)))))
      rw [c.left_inv (show q.1.map i (planeCoord.symm w) ∈ c.source from hw)]
      exact congrArg _ (embeddedPlane_planeHom (disc q.1 i) w)
    refine ContinuousAt.congr ?_ hev
    refine ContinuousAt.clm_comp ?_ (ContinuousAt.clm_comp ?_ continuousAt_const)
    · exact ContinuousAt.comp (g := fderiv ℝ G) (f := fun q : DiscFamily r U × ℂ =>
        c (q.1.map i (planeCoord.symm q.2))) (hG.continuousAt_fderiv (by simp)) hev0
    · exact (continuousAt_fderiv e i hc hp).comp (f := fun q : DiscFamily r U × ℂ =>
        (q.1, planeCoord.symm q.2)) (x := (e, z)) hq

variable {S : Surface.{max u v} false} {ι : S ⟶ orientedSurface.{u} M}
  (hι : ∀ p ∈ U, ∃ y, surfacePoint (Surface.Hom.toContinuousMap ι y) = p)

include hι in
theorem exists_planes_comp_eq (e : DiscFamily r U) :
    ∃ g : TamePlanes S r, g.postcomp ι = discPlanes e := by
  have h : ∀ i, range (Surface.Hom.toContinuousMap ((discPlanes.{u} e).planes.1 i)) ⊆
      range (Surface.Hom.toContinuousMap ι) := fun i => by
    rw [range_toContinuousMap]
    rintro _ ⟨z, rfl⟩
    obtain ⟨y, hy⟩ := hι _ (e.mem i (planeCoord.symm z))
    exact ⟨y, (ULift.down_injective hy).trans (embeddedPlane_planeHom (disc e i) z).symm⟩
  choose j hj using fun i => Surface.exists_comp_eq_of_range_subset ι _ (h i)
  refine ⟨⟨⟨j, fun i i' hii => ?_⟩⟩, TamePlanes.ext (Subtype.ext (funext hj))⟩
  have h2 := (discPlanes.{u} e).planes.2 hii
  simp only [onFun, ← hj, Surface.Hom.toContinuousMap_comp, ContinuousMap.coe_comp,
    range_comp] at h2
  exact (disjoint_image_iff (Surface.Hom.injective ι)).1 h2

omit hι in
theorem boundarylessManifold_of_hom (ι : S ⟶ orientedSurface.{u} M) :
    BoundarylessManifold S.corners S :=
  ⟨fun x => (S.corners.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun h =>
    ((orientedSurface.{u} M).corners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      BoundarylessManifold.isInteriorPoint ((Surface.Hom.isBoundaryPoint_iff ι x).2 h)⟩

/-- **Families of discs as families of embedded planes**, in every surface that is mapped onto
the open set. -/
def toPlanes : C(DiscFamily r U, TamePlanes S r) where
  toFun e := (exists_planes_comp_eq hι e).choose
  continuous_toFun :=
    have := boundarylessManifold_of_hom ι
    TamePlanes.continuous_of_comp ι continuous_discPlanes fun e i =>
      congrArg (fun g : TamePlanes (orientedSurface.{u} M) r => g.planes.1 i)
        (exists_planes_comp_eq hι e).choose_spec

theorem toPlanes_postcomp (e : DiscFamily r U) : (toPlanes hι e).postcomp ι = discPlanes e :=
  (exists_planes_comp_eq hι e).choose_spec

/-- The planes of a family are its discs. -/
theorem planeFamily_toPlanes (e : DiscFamily r U) (i : Fin r) :
    planeFamily ((toPlanes hι e).postcomp ι) i = disc e i := by
  rw [toPlanes_postcomp]
  exact planeEmbedding_planeHom _

/-- Every family of embedded planes is one of discs in a unique way. -/
theorem bijective_toPlanes (hU : ∀ y, surfacePoint (Surface.Hom.toContinuousMap ι y) ∈ U) :
    Bijective (toPlanes (r := r) hι) := by
  refine ⟨fun e e' h => ?_, fun g => ?_⟩
  · have h1 : ∀ i, e.map i = e'.map i := fun i => congrArg PlaneEmbedding.toFun
      ((planeFamily_toPlanes hι e i).symm.trans ((congrArg (fun g : TamePlanes S r =>
        planeFamily (g.postcomp ι) i) h).trans (planeFamily_toPlanes hι e' i)))
    cases e
    cases e'
    cases funext h1
    rfl
  · let e : DiscFamily r U :=
      { map := fun i => (planeFamily (g.postcomp ι) i).toFun
        mem := fun i p => planesWithin_postcomp hU g i ((planeFamily (g.postcomp ι) i).mem_range p)
        contMDiff := fun i => (planeFamily (g.postcomp ι) i).contMDiff
        det_pos := fun i => (planeFamily (g.postcomp ι) i).det_pos
        injective := fun i j p q h => by
          obtain rfl : i = j := by
            by_contra hij
            exact disjoint_left.1 (pairwiseDisjoint_planeFamily (g.postcomp ι) hij) ⟨p, rfl⟩
              ⟨q, h.symm⟩
          exact ⟨rfl, (planeFamily (g.postcomp ι) i).injective h⟩ }
    refine ⟨e, TamePlanes.ext (planesInto_ext fun i v => Surface.Hom.injective ι ?_)⟩
    rw [← embeddedPlane_comp, ← embeddedPlane_comp]
    have h : planeMap ((toPlanes hι e).planes.1 i ≫ ι) (planeCoord.symm v) =
        planeMap (g.planes.1 i ≫ ι) (planeCoord.symm v) :=
      congrFun (congrArg PlaneEmbedding.toFun (planeFamily_toPlanes hι e i)) _
    rw [planeMap, planeMap, planeCoord.apply_symm_apply] at h
    exact ULift.down_injective h

end Space

end Links5.SkeinDiscs
