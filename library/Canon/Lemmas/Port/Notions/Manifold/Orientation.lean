import Canon.Lemmas.Port.Notions.Manifold.LinearOrientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Orientations of smooth manifolds

An orientation of a manifold modelled on a finite-dimensional model with corners is an orientation
of every tangent space which is locally constant in charts. Tangent spaces are read in the
preferred chart at their point, as in Mathlib, so the compatibility condition compares nearby
orientations by the derivative of the change of chart.

## Main definitions

* `Port.ManifoldOrientation I M`, with its opposite `-o`;
* `Port.IsSmoothlyOrientable I M`;
* `Port.IsOrientationPreserving o o' f`, `Port.IsOrientationReversing o o' f`;
* pullbacks along maps with bijective differentials, and glueing along open maps.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology ContDiff

namespace Port

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']

/-- An orientation of a manifold `M`: an orientation of each tangent space, such that near every
point `x` the derivative of the change to the preferred chart at `x` carries the orientation at
`y` to the one at `x`.

-/
@[ext]
structure ManifoldOrientation [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] where
  /-- The orientation of the tangent space at each point. -/
  orient : M → Orientation ℝ E (Fin (finrank ℝ E))
  /-- The orientations are locally constant in charts. -/
  eventually_preserves : ∀ x, ∀ᶠ y in 𝓝 x,
    PreservesOrientation (tangentCoordChange I y x y).toLinearMap (orient y) (orient x)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]

omit [FiniteDimensional ℝ E] in
/-- Tangent coordinate changes between two charts are inverse to one another. -/
theorem tangentCoordChange_symm {x y z : M} (hx : z ∈ (chartAt H x).source)
    (hy : z ∈ (chartAt H y).source) (v : E) :
    tangentCoordChange I x y z (tangentCoordChange I y x z v) = v := by
  rw [← extChartAt_source I] at hx hy
  rw [tangentCoordChange_comp ⟨⟨hy, hx⟩, hy⟩, tangentCoordChange_self hy]

/-- The differential of a map, as a linear map between the model vector spaces. -/
def differential (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H') (f : M → N) (x : M) :
    E →L[ℝ] F :=
  mfderiv I J f x

namespace ManifoldOrientation

/-- The opposite orientation, reversing the orientation of every tangent space. -/
instance : Neg (ManifoldOrientation I M) where
  neg o :=
    { orient := fun x => -o.orient x
      eventually_preserves := fun x =>
        (o.eventually_preserves x).mono fun _ h => preservesOrientation_neg_iff.2 h }

@[simp]
theorem neg_orient (o : ManifoldOrientation I M) (x : M) : (-o).orient x = -o.orient x := rfl

instance : InvolutiveNeg (ManifoldOrientation I M) where
  neg_neg o := by ext1; funext x; exact neg_neg (o.orient x)

/-- Near a point, the change from its chart to the chart at the nearby point preserves the
orientations. -/
theorem eventually_preserves' (o : ManifoldOrientation I M) (x : M) : ∀ᶠ y in 𝓝 x,
    PreservesOrientation (tangentCoordChange I x y y).toLinearMap (o.orient x) (o.orient y) := by
  filter_upwards [o.eventually_preserves x,
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x)]
    with y hy hys
  exact hy.symm fun v => tangentCoordChange_symm (mem_chart_source H y) hys v

end ManifoldOrientation

/-- A manifold is smoothly orientable if it has an orientation.
-/
def IsSmoothlyOrientable (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] : Prop :=
  Nonempty (ManifoldOrientation I M)

/-- A map between oriented manifolds preserves orientation if at every point its differential
carries the orientation of the source to that of the target.

-/
def IsOrientationPreserving (o : ManifoldOrientation I M) (o' : ManifoldOrientation J N)
    (f : M → N) : Prop :=
  ∀ x, PreservesOrientation (differential I J f x).toLinearMap (o.orient x)
    (o'.orient (f x))

/-- A map between oriented manifolds reverses orientation if it preserves orientation into the
opposite orientation of the target.
-/
def IsOrientationReversing (o : ManifoldOrientation I M) (o' : ManifoldOrientation J N)
    (f : M → N) : Prop :=
  IsOrientationPreserving o (-o') f

theorem isOrientationPreserving_id (o : ManifoldOrientation I M) :
    IsOrientationPreserving o o id := fun x => by
  rw [show differential I I (id : M → M) x = ContinuousLinearMap.id ℝ E from mfderiv_id]
  exact preservesOrientation_id _

theorem IsOrientationPreserving.comp {o : ManifoldOrientation I M}
    {o' : ManifoldOrientation J N} {o'' : ManifoldOrientation K P} {f : M → N} {g : N → P}
    (hg : IsOrientationPreserving o' o'' g) (hf : IsOrientationPreserving o o' f)
    (hgd : MDifferentiable J K g) (hfd : MDifferentiable I J f) :
    IsOrientationPreserving o o'' (g ∘ f) := fun x => by
  rw [show differential I K (g ∘ f) x = (differential J K g (f x)).comp (differential I J f x)
    from mfderiv_comp x (hgd _) (hfd _)]
  exact (hf x).comp (hg (f x))

theorem isOrientationPreserving_neg_neg_iff {o : ManifoldOrientation I M}
    {o' : ManifoldOrientation J N} {f : M → N} :
    IsOrientationPreserving (-o) (-o') f ↔ IsOrientationPreserving o o' f :=
  forall_congr' fun _ => preservesOrientation_neg_iff

section Charts

variable {f : M → N}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The differential of `f` at points near `x`, read in the charts at `x` and at `f x`. -/
theorem eventually_inTangentCoordinates_eq {x : M} (hf : ContinuousAt f x) :
    ∀ᶠ y in 𝓝 x, inTangentCoordinates I J id f (mfderiv I J f) x y =
      (tangentCoordChange J (f y) (f x) (f y)).comp
        ((differential I J f y).comp (tangentCoordChange I x y y)) := by
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x),
    hf.preimage_mem_nhds ((chartAt H' (f x)).open_source.mem_nhds (mem_chart_source H' (f x)))]
    with y hy hy'
  exact inTangentCoordinates_eq id f _ hy hy'

/-- If the differential at `x` preserves two given orientations, then so do the nearby
differentials read in the charts at `x` and `f x`. -/
theorem eventually_preserves_mfderiv {x : M} (hf : ContMDiffAt I J 1 f x)
    {a : Orientation ℝ E (Fin (finrank ℝ E))} {b : Orientation ℝ F (Fin (finrank ℝ F))}
    (hx : PreservesOrientation (differential I J f x).toLinearMap a b) :
    ∀ᶠ y in 𝓝 x, PreservesOrientation
      ((tangentCoordChange J (f y) (f x) (f y)).comp
        ((differential I J f y).comp (tangentCoordChange I x y y))).toLinearMap a b := by
  have hc : ContinuousAt (inTangentCoordinates I J id f (mfderiv I J f) x) x :=
    (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have h0 : inTangentCoordinates I J id f (mfderiv I J f) x x ∈
      {A : E →L[ℝ] F | PreservesOrientation A.toLinearMap a b} := by
    rw [(eventually_inTangentCoordinates_eq hf.continuousAt).self_of_nhds]
    show PreservesOrientation _ a b
    convert hx using 1
    ext v
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    show tangentCoordChange J (f x) (f x) (f x)
      (differential I J f x (tangentCoordChange I x x x v)) = differential I J f x v
    rw [tangentCoordChange_self (I := I) (mem_extChartAt_source (I := I) x),
      tangentCoordChange_self (I := J) (mem_extChartAt_source (I := J) (f x))]
  filter_upwards [eventually_inTangentCoordinates_eq (I := I) (J := J) hf.continuousAt,
    hc.preimage_mem_nhds ((isOpen_setOf_preservesOrientation a b).mem_nhds h0)] with y hy hy'
  rwa [← hy]

end Charts

namespace ManifoldOrientation

/-- Orientations of the tangent spaces of `M` carried by the differentials of a continuously
differentiable map to an orientation of the target are locally constant in charts. -/
theorem eventually_preserves_of_preserving (o : ManifoldOrientation J N) {f : M → N}
    (p : M → Orientation ℝ E (Fin (finrank ℝ E))) {x : M} (hf : ContMDiffAt I J 1 f x)
    (hp : ∀ y, PreservesOrientation (differential I J f y).toLinearMap (p y) (o.orient (f y))) :
    ∀ᶠ y in 𝓝 x, PreservesOrientation (tangentCoordChange I y x y).toLinearMap (p y) (p x) := by
  filter_upwards [eventually_preserves_mfderiv hf (hp x),
    hf.continuousAt.eventually (o.eventually_preserves (f x)),
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hA hC hy
  have h₂ : PreservesOrientation ((differential I J f y).toLinearMap ∘ₗ
      (tangentCoordChange I x y y).toLinearMap) (p x) (o.orient (f y)) :=
    hC.of_comp_left hA
  exact ((hp y).of_comp_left h₂).symm
    fun v => tangentCoordChange_symm hy (mem_chart_source H y) v

/-- The orientation pulled back along a continuously differentiable map with bijective
differentials (a local diffeomorphism, an open embedding, or an immersion of equal dimension).
-/
def comap (o : ManifoldOrientation J N) (f : M → N) (hf : ContMDiff I J 1 f)
    (hbij : ∀ x, Function.Bijective (differential I J f x)) :
    ManifoldOrientation I M where
  orient x := pushOrientation
    (LinearEquiv.ofBijective (differential I J f x).toLinearMap (hbij x)).symm (o.orient (f x))
  eventually_preserves x := o.eventually_preserves_of_preserving _ (hf x) fun _ =>
    (preservesOrientation_push _ _).symm fun v => LinearEquiv.symm_apply_apply _ v

theorem isOrientationPreserving_comap (o : ManifoldOrientation J N) (f : M → N)
    (hf : ContMDiff I J 1 f) (hbij : ∀ x, Function.Bijective (differential I J f x)) :
    IsOrientationPreserving (o.comap f hf hbij) o f := fun _ =>
  (preservesOrientation_push _ _).symm fun v => LinearEquiv.symm_apply_apply _ v

/-- Compatibility at `f x` of orientations `p` of the tangent spaces of `N`, if they are images
of an orientation of `M` under a continuously differentiable map which is open at `x`. -/
theorem eventually_preserves_of_map (o : ManifoldOrientation I M) {f : M → N} {x : M}
    (p : N → Orientation ℝ F (Fin (finrank ℝ F))) (hf : ContMDiffAt I J 1 f x)
    (hopen : 𝓝 (f x) ≤ map f (𝓝 x))
    (hp : ∀ᶠ y in 𝓝 x,
      PreservesOrientation (differential I J f y).toLinearMap (o.orient y) (p (f y))) :
    ∀ᶠ z in 𝓝 (f x),
      PreservesOrientation (tangentCoordChange J z (f x) z).toLinearMap (p z) (p (f x)) := by
  refine Eventually.filter_mono hopen (eventually_map.2 ?_)
  filter_upwards [eventually_preserves_mfderiv hf hp.self_of_nhds, hp, o.eventually_preserves x,
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hA hpy hC hy
  have h := hC.comp hA
  refine hpy.of_comp_right ?_
  convert h using 1
  ext v
  show _ = tangentCoordChange J (f y) (f x) (f y) (differential I J f y
    (tangentCoordChange I x y y (tangentCoordChange I y x y v)))
  rw [tangentCoordChange_symm hy (mem_chart_source H y)]
  rfl

/-- An orientation of `N` given pointwise is compatible if near every point it is the image of
an orientation along some open continuously differentiable map. -/
def ofMap (p : N → Orientation ℝ F (Fin (finrank ℝ F)))
    (hp : ∀ z, ∃ (o : ManifoldOrientation I M) (f : M → N) (x : M), f x = z ∧
      ContMDiffAt I J 1 f x ∧ 𝓝 (f x) ≤ map f (𝓝 x) ∧ ∀ᶠ y in 𝓝 x,
        PreservesOrientation (differential I J f y).toLinearMap (o.orient y) (p (f y))) :
    ManifoldOrientation J N where
  orient := p
  eventually_preserves z := by
    obtain ⟨o, f, x, rfl, h₁, h₂, h₃⟩ := hp z
    exact o.eventually_preserves_of_map p h₁ h₂ h₃

end ManifoldOrientation

end Port
