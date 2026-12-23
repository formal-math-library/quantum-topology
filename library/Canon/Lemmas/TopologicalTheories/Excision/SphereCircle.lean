/-
The product of the circle and the sphere with a circle through a pole, as a twisted link with an
atlas of whole-space charts, the product metric and the field of the circle.
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.TopologicalTheories.Excision.Setting
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.TopologicalTheories.Excision.ThreeTorusMaps
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.Knot.UnknotLiftSurgery
import Canon.Lemmas.Manifold.Integral.Properties

/-!
# The circle times the sphere

The curve is the circle over the south pole, so it meets each sphere once.  The charts are the
preferred ones, the products of two stereographic projections, with the first coordinate turned
over where this is needed for positivity; each fills space.

## Main definitions

* `FarTopology.Excision.SphereCircle.sphereLink`: the twisted link.
* `FarTopology.Excision.SphereCircle.sphereAtlas`: its atlas of positive charts.
* `FarTopology.Excision.SphereCircle.sphereMetric`, `fieldDir`: the metric and the components of
  the field.
-/

noncomputable section

namespace FarTopology.Excision.SphereCircle

open scoped Manifold ContDiff Matrix Topology
open Set Filter Module Metric
open InstantonWeb InstantonWeb.FlatModel
open TorusModel (spaceOrientation stdFrame stdFrame_apply frameSign_of_preservesAt)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- The sphere in space. -/
abbrev Sphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The circle times the sphere, charted over space. -/
abbrev Y : Type := Knot.UnknotSurgery.Carrier

/-- The point with the two components. -/
def point (p : Circle × Sphere) : Y := Knot.UnknotSurgery.toCarrier p

/-- The two components of a point. -/
def parts (y : Y) : Circle × Sphere := Knot.UnknotSurgery.toCarrier.symm y

/-- The components of a point with two components. -/
theorem parts_point (p : Circle × Sphere) : parts (point p) = p :=
  Knot.UnknotSurgery.toCarrier.symm_apply_apply p

/-- A point is given by its components. -/
theorem point_parts (y : Y) : point (parts y) = y :=
  Knot.UnknotSurgery.toCarrier.apply_symm_apply y

/-- The components are continuous. -/
theorem continuous_parts : Continuous parts := Knot.UnknotSurgery.toCarrier.symm.continuous

/-- The north pole. -/
def north : Sphere := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The curve: the circle over the south pole. -/
def curve : Set Y := {y | (parts y).2 = -north}

/-- The curve is closed. -/
theorem isClosed_curve : IsClosed curve :=
  isClosed_singleton.preimage (continuous_snd.comp continuous_parts)

/-! ### Preferred charts -/

/-- The preferred chart at a point. -/
def stdChart (c : Y) : OpenPartialHomeomorph Y (Coord 3) := chartAt (Coord 3) c

/-- The last two coordinates of the preferred chart come from the sphere. -/
theorem stdChart_succ (c y : Y) (k : Fin 2) :
    stdChart c y k.succ = chartAt (EuclideanSpace ℝ (Fin 2)) (parts c).2 (parts y).2 k := rfl

/-- The chart at a point is defined off the circle and the sphere opposite to it. -/
theorem mem_stdChart_source (c y : Y) :
    y ∈ (stdChart c).source ↔
      ((parts y).1 : ℂ) ≠ -((parts c).1 : ℂ) ∧ (parts y).2 ≠ -(parts c).2 := by
  have h : y ∈ (stdChart c).source ↔
      ((parts y).1 ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) (parts c).1).source ∧
        (parts y).2 ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) (parts c).2).source) ∧ True := Iff.rfl
  rw [h, and_true]
  refine and_congr ?_ ?_
  · show (parts y).1 ∈ (stereographic' 1 (-(show sphere (0 : ℂ) 1 from (parts c).1))).source ↔ _
    rw [stereographic'_source]
    exact not_congr (Subtype.ext_iff.trans Iff.rfl)
  · show (parts y).2 ∈ (stereographic' 2 (-(parts c).2)).source ↔ _
    rw [stereographic'_source, mem_compl_iff, mem_singleton_iff]

/-- The chart fills space. -/
theorem stdChart_target (c : Y) : (stdChart c).target = univ := by
  refine eq_univ_of_forall fun x => ?_
  refine ⟨mem_univ _, ?_⟩
  refine ⟨?_, ?_⟩
  · show _ ∈ (stereographic' 1 (-(show sphere (0 : ℂ) 1 from (parts c).1))).target
    rw [stereographic'_target]; trivial
  · show _ ∈ (stereographic' 2 (-(parts c).2)).target
    rw [stereographic'_target]; trivial

/-- A sphere's chart at a point has only that point over zero. -/
theorem chartAt_sphere_eq_zero_iff {p q : Sphere}
    (h : q ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) p).source) :
    chartAt (EuclideanSpace ℝ (Fin 2)) p q = 0 ↔ q = p := by
  have h0 : chartAt (EuclideanSpace ℝ (Fin 2)) p p = 0 := by
    show stereographic' 2 (-p) p = 0
    simp only [stereographic', OpenPartialHomeomorph.trans_apply]
    rw [stereographic_neg_apply p]
    exact (OrthonormalBasis.fromOrthogonalSpanSingleton 2
      (ne_zero_of_mem_unit_sphere (-p))).repr.map_zero
  refine ⟨fun e => (chartAt _ p).injOn h (mem_chart_source _ p) (e.trans h0.symm), ?_⟩
  rintro rfl
  exact h0

/-- The curve is a closed smooth curve. -/
theorem isLinkLocus_curve : InstantonFloer.IsLinkLocus (∅ : Set Y) curve := by
  refine ⟨isClosed_curve, fun x hx => ?_, fun k hk => hk.2.elim⟩
  refine ⟨stdChart x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source _ x, fun y hy => ?_⟩
  have hp : (parts x).2 = -north := hx.1
  have hs : (parts y).2 ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) (parts x).2).source := by
    show (parts y).2 ∈ (stereographic' 2 (-(parts x).2)).source
    rw [stereographic'_source]
    exact ((mem_stdChart_source x y).1 hy).2
  have e1 : stdChart x y 1 = chartAt (EuclideanSpace ℝ (Fin 2)) (parts x).2 (parts y).2 0 :=
    stdChart_succ x y 0
  have e2 : stdChart x y 2 = chartAt (EuclideanSpace ℝ (Fin 2)) (parts x).2 (parts y).2 1 :=
    stdChart_succ x y 1
  rw [e1, e2, show y ∈ curve ↔ (parts y).2 = -north from Iff.rfl, ← hp,
    ← chartAt_sphere_eq_zero_iff hs]
  refine ⟨fun e => by simp [e], fun e => coord_ext fun k => ?_⟩
  fin_cases k
  · simpa using e.1
  · simpa using e.2

/-! ### The orientation and the charts -/

/-- An orientation exists. -/
theorem exists_orientation : Nonempty (Manifold.Orientation (𝓡 3) Y) :=
  ⟨(Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp)
    (Surface.circleOrientation.prod (Manifold.sphereOrientation 2))
      Knot.UnknotSurgery.toCarrier).exists.choose⟩

/-- An orientation. -/
def orientation : Manifold.Orientation (𝓡 3) Y := Classical.choice exists_orientation

/-- The twisted link with no link and the circle over the pole. -/
abbrev sphereLink : TwistedLink where
  Y := Y
  orientation := orientation
  link := ∅
  curve := curve
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, iUnion_of_empty _⟩
  isLinkLocus := isLinkLocus_curve

/-- The inverse of a preferred chart. -/
def rawChart (c : Y) : Coord 3 → Y := (stdChart c).symm

/-- It is smooth. -/
theorem contMDiff_rawChart (c : Y) : ContMDiff (𝓡 3) (𝓡 3) ∞ (rawChart c) := by
  have h := contMDiffOn_chart_symm (I := 𝓡 3) (n := ∞) (x := c)
  rw [show (chartAt (Coord 3) c).target = univ from stdChart_target c] at h
  exact contMDiffOn_univ.1 h

/-- It lands in the domain of the chart, which gives back the point. -/
theorem stdChart_rawChart (c : Y) (x : Coord 3) :
    rawChart c x ∈ (stdChart c).source ∧ stdChart c (rawChart c x) = x :=
  ⟨(stdChart c).map_target (stdChart_target c ▸ mem_univ x),
    (stdChart c).right_inv (stdChart_target c ▸ mem_univ x)⟩

/-- The preferred chart is smooth on its domain. -/
theorem contMDiffOn_stdChart (c : Y) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (stdChart c) (stdChart c).source :=
  contMDiffOn_chart

/-- Its differential is bijective. -/
theorem bijective_rawChart (c : Y) (x : Coord 3) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (rawChart c) x) := by
  have hc : MDifferentiableAt (𝓡 3) (𝓡 3) (stdChart c) (rawChart c x) :=
    ((contMDiffOn_stdChart c).contMDiffAt
      ((stdChart c).open_source.mem_nhds (stdChart_rawChart c x).1)).mdifferentiableAt (by simp)
  have e : stdChart c ∘ rawChart c = id := funext fun z => (stdChart_rawChart c z).2
  have h := mfderiv_comp x hc ((contMDiff_rawChart c x).mdifferentiableAt (by simp))
  rw [e, mfderiv_id] at h
  let A : Coord 3 →L[ℝ] Coord 3 := mfderiv (𝓡 3) (𝓡 3) (rawChart c) x
  have hinj : Function.Injective A := fun v w hvw =>
    ((DFunLike.congr_fun h v).trans
      (congrArg (mfderiv (𝓡 3) (𝓡 3) (stdChart c) (rawChart c x)) hvw)).trans
        (DFunLike.congr_fun h w).symm
  have hsurj : Function.Surjective A := A.toLinearMap.injective_iff_surjective.1 hinj
  exact ⟨hinj, hsurj⟩

/-- The inverse of a preferred chart preserves or reverses orientation everywhere. -/
theorem preserves_or_reverses (c : Y) :
    (∀ x, spaceOrientation.PreservesAt orientation (rawChart c) x) ∨
      ∀ x, spaceOrientation.PreservesAt (-orientation) (rawChart c) x := by
  have key : ∀ o : Manifold.Orientation (𝓡 3) Y,
      spaceOrientation.PreservesAt o (rawChart c) 0 →
        ∀ x, spaceOrientation.PreservesAt o (rawChart c) x := fun o h x =>
    Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (contMDiff_rawChart c y).of_le (by simp)) (fun y _ => bijective_rawChart c y)
      (mem_univ 0) h (mem_univ x)
  rcases Manifold.Orientation.preservesAt_or_neg spaceOrientation orientation
    (bijective_rawChart c 0) with h | h
  · exact Or.inl (key _ h)
  · exact Or.inr (key _ h)

open Classical in
/-- The sign by which the first coordinate is multiplied in the chart at a point. -/
def turnSign (c : Y) : ℝ :=
  if ∀ x, spaceOrientation.PreservesAt orientation (rawChart c) x then 1 else -1

/-- The sign squares to one. -/
theorem turnSign_mul_self (c : Y) : turnSign c * turnSign c = 1 := by
  unfold turnSign
  split_ifs <;> norm_num

/-- The change of the first coordinate by the sign. -/
def turnOver (c : Y) : Coord 3 →L[ℝ] Coord 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => pt (turnSign c * x 0) (x 1) (x 2)
      map_add' := fun x y => coord_ext fun k => by fin_cases k <;> simp [mul_add]
      map_smul' := fun a x => coord_ext fun k => by fin_cases k <;> simp [mul_left_comm] }

/-- Its values. -/
theorem turnOver_apply (c : Y) (x : Coord 3) :
    turnOver c x = pt (turnSign c * x 0) (x 1) (x 2) := rfl

/-- It is its own inverse. -/
theorem turnOver_turnOver (c : Y) (x : Coord 3) : turnOver c (turnOver c x) = x :=
  coord_ext fun k => by
    fin_cases k <;> simp [turnOver_apply, ← mul_assoc, turnSign_mul_self]

/-- The positive chart at a point. -/
def chart (c : Y) (x : Coord 3) : Y := rawChart c (turnOver c x)

/-- Its inverse on the domain of the preferred chart. -/
def coord (c : Y) (y : Y) : Coord 3 := turnOver c (stdChart c y)

/-- The chart lands in the domain of its inverse. -/
theorem chart_mem (c : Y) (x : Coord 3) : chart c x ∈ (stdChart c).source :=
  (stdChart_rawChart c _).1

/-- The inverse gives back the coordinates. -/
theorem coord_chart (c : Y) (x : Coord 3) : coord c (chart c x) = x := by
  rw [coord, chart, (stdChart_rawChart c _).2, turnOver_turnOver]

/-- The chart gives back the point. -/
theorem chart_coord {c y : Y} (h : y ∈ (stdChart c).source) : chart c (coord c y) = y := by
  rw [coord, chart, turnOver_turnOver]
  exact (stdChart c).left_inv h

/-- The chart is smooth. -/
theorem contMDiff_chart (c : Y) : ContMDiff (𝓡 3) (𝓡 3) ∞ (chart c) :=
  (contMDiff_rawChart c).comp (turnOver c).contDiff.contMDiff

/-- Its inverse is smooth. -/
theorem contMDiffOn_coord (c : Y) : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (coord c) (stdChart c).source :=
  (turnOver c).contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_stdChart c)

/-- The differential of a chart is the turned differential. -/
theorem mfderiv_chart (c : Y) (x v : Coord 3) :
    mfderiv (𝓡 3) (𝓡 3) (chart c) x v =
      mfderiv (𝓡 3) (𝓡 3) (rawChart c) (turnOver c x) (turnOver c v) := by
  rw [show chart c = rawChart c ∘ turnOver c from rfl,
    mfderiv_comp x ((contMDiff_rawChart c _).mdifferentiableAt (by simp))
      ((turnOver c).differentiableAt.mdifferentiableAt), mfderiv_eq_fderiv,
    (turnOver c).fderiv]
  rfl

/-- It is bijective. -/
theorem bijective_chart (c : Y) (x : Coord 3) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (chart c) x) := by
  rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) (chart c) x) =
    ⇑(mfderiv (𝓡 3) (𝓡 3) (rawChart c) (turnOver c x)) ∘ ⇑(turnOver c) from
      funext (mfderiv_chart c x)]
  exact (bijective_rawChart c _).comp
    (Function.Involutive.bijective (turnOver_turnOver c))

/-- The coordinate frame carried by a linear bijection of space. -/
def pushFrame (L : Coord 3 →L[ℝ] Coord 3) (k : Fin (finrank ℝ (Coord 3))) : Coord 3 :=
  L (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))

/-- It is the basis carried by the bijection. -/
theorem pushFrame_eq (L : Coord 3 →L[ℝ] Coord 3) (hL : Function.Bijective L) :
    pushFrame L = ⇑(stdFrame.map (LinearEquiv.ofBijective L.toLinearMap hL)) :=
  funext fun k => by
    rw [Basis.map_apply, stdFrame_apply]
    rfl

/-- The opposite orientation gives it the opposite sign. -/
theorem frameSign_neg_pushFrame (o : _root_.Orientation ℝ (Coord 3) (Fin (finrank ℝ (Coord 3))))
    (L : Coord 3 →L[ℝ] Coord 3) (hL : Function.Bijective L) :
    Manifold.frameSign (-o) (pushFrame L) = -Manifold.frameSign o (pushFrame L) := by
  rw [pushFrame_eq L hL]
  exact Manifold.frameSign_neg_basis o _

/-- A map applied first multiplies the sign by that of its determinant. -/
theorem frameSign_pushFrame_comp (o : _root_.Orientation ℝ (Coord 3) (Fin (finrank ℝ (Coord 3))))
    (L : Coord 3 →L[ℝ] Coord 3) (hL : Function.Bijective L) (T : Coord 3 →L[ℝ] Coord 3)
    (hT : LinearMap.det T.toLinearMap ≠ 0) :
    Manifold.frameSign o (pushFrame (L.comp T)) =
      SignType.sign (LinearMap.det T.toLinearMap) * Manifold.frameSign o (pushFrame L) := by
  set E := LinearEquiv.ofBijective L.toLinearMap hL
  have e : pushFrame (L.comp T) = ⇑((E.toLinearMap ∘ₗ T.toLinearMap) ∘ₗ E.symm.toLinearMap) ∘
      ⇑(stdFrame.map E) := funext fun k => by
    simp only [Function.comp_apply, Basis.map_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, stdFrame_apply]
    rfl
  have hd : LinearMap.det ((E.toLinearMap ∘ₗ T.toLinearMap) ∘ₗ E.symm.toLinearMap) =
      LinearMap.det T.toLinearMap := LinearMap.det_conj _ E
  rw [e, Manifold.frameSign_comp_basis _ _ _ (by rw [hd]; exact hT), hd, pushFrame_eq L hL]

/-- The differential of a chart, as a map of coordinate vectors. -/
def chartDeriv (c : Y) (x : Coord 3) : Coord 3 →L[ℝ] Coord 3 :=
  mfderiv (𝓡 3) (𝓡 3) (chart c) x

/-- The differential of the inverse of a preferred chart, as a map of coordinate vectors. -/
def rawDeriv (c : Y) (x : Coord 3) : Coord 3 →L[ℝ] Coord 3 :=
  mfderiv (𝓡 3) (𝓡 3) (rawChart c) x

/-- A chart's differential is the preferred one after the turn. -/
theorem chartDeriv_eq (c : Y) (x : Coord 3) :
    chartDeriv c x = (rawDeriv c (turnOver c x)).comp (turnOver c) :=
  ContinuousLinearMap.ext (mfderiv_chart c x)

/-- The determinant of the turn is its sign. -/
theorem det_turnOver (c : Y) : LinearMap.det (turnOver c).toLinearMap = turnSign c := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, turnOver_apply]

/-- The coordinate frame of a chart is positive. -/
theorem frameSign_chartAt (c : Y) (x : Coord 3) :
    Manifold.frameSign (orientation.toFun (chart c x)) (fun k => mfderiv (𝓡 3) (𝓡 3) (chart c) x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1 := by
  classical
  show Manifold.frameSign (V := Coord 3) (orientation.toFun (chart c x))
    (pushFrame (chartDeriv c x)) = 1
  rw [chartDeriv_eq]
  refine (frameSign_pushFrame_comp (orientation.toFun (chart c x)) _ (bijective_rawChart c _) _
    (by rw [det_turnOver]; intro h; simpa [h] using turnSign_mul_self c)).trans ?_
  rw [det_turnOver]
  by_cases hc : ∀ z, spaceOrientation.PreservesAt orientation (rawChart c) z
  · have hs : turnSign c = 1 := if_pos hc
    have hr : Manifold.frameSign (V := Coord 3) (orientation.toFun (rawChart c (turnOver c x)))
        (pushFrame (rawDeriv c (turnOver c x))) = 1 := frameSign_of_preservesAt (hc _)
    rw [hs]
    norm_num
    exact hr
  · have hs : turnSign c = -1 := if_neg hc
    have hr : Manifold.frameSign (V := Coord 3) (-orientation.toFun (rawChart c (turnOver c x)))
        (pushFrame (rawDeriv c (turnOver c x))) = 1 :=
      frameSign_of_preservesAt ((preserves_or_reverses c).resolve_left hc _)
    rw [hs]
    norm_num
    exact (frameSign_neg_pushFrame (orientation.toFun (rawChart c (turnOver c x))) _
      (bijective_rawChart c _)).symm.trans hr

/-- Changes of charts are the composites. -/
theorem eq_coord_of_lift {i j : Y} {ψ : Coord 3 → Coord 3} {r : Coord 3}
    (h : chart j (ψ r) = chart i r) : ψ r = coord j (chart i r) := by
  rw [← h, coord_chart]

/-- The charts of the circle times the sphere. -/
abbrev sphereAtlas : BifoldAtlas 3 (𝓡 3) Y (∅ : Set Y) where
  Index := Y
  axes _ := ∅
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart := chart
  continuousOn_chart c := (contMDiff_chart c).continuous.continuousOn
  isOpen_image c U hU _ := by
    have e : chart c '' U = (stdChart c).source ∩ coord c ⁻¹' U := Subset.antisymm
      (image_subset_iff.2 fun x hx => ⟨chart_mem c x, by
        rw [mem_preimage, coord_chart]; exact hx⟩)
      fun y hy => ⟨coord c y, hy.2, chart_coord hy.1⟩
    rw [e]
    exact (contMDiffOn_coord c).continuousOn.isOpen_inter_preimage (stdChart c).open_source hU
  chart_eq_iff c x _ y _ := by
    constructor
    · intro h
      refine ⟨1, one_mem_signGroup _, ?_⟩
      rw [← coord_chart c x, h, coord_chart, signAct_one]
    · rintro ⟨g, hg, rfl⟩
      rw [mem_signGroup_empty.1 hg, signAct_one]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart m := ⟨m, coord m m, mem_univ _, chart_coord (mem_chart_source _ m)⟩
  contMDiffAt_chart c x _ _ := contMDiff_chart c x
  bijective_mfderiv c x _ _ := bijective_chart c x
  exists_lift i j x _ y _ h :=
    ⟨chart i ⁻¹' (stdChart j).source, coord j ∘ chart i,
      (stdChart j).open_source.preimage (contMDiff_chart i).continuous,
      by rw [mem_preimage, h]; exact chart_mem j y, subset_univ _,
      by rw [Function.comp_apply, h, coord_chart], mapsTo_univ _ _,
      contMDiffOn_iff_contDiffOn.1
        ((contMDiffOn_coord j).comp (contMDiff_chart i).contMDiffOn Subset.rfl),
      fun r hr => chart_coord hr⟩

/-- The differential of a map that factors near a point. -/
theorem mfderiv_eq_comp {f g : Coord 3 → Y} {ψ : Coord 3 → Coord 3} {r : Coord 3}
    (e : f =ᶠ[𝓝 r] g ∘ ψ) (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g (ψ r))
    (hψ : DifferentiableAt ℝ ψ r) (v : Coord 3) :
    mfderiv (𝓡 3) (𝓡 3) f r v = mfderiv (𝓡 3) (𝓡 3) g (ψ r) (fderiv ℝ ψ r v) := by
  rw [e.mfderiv_eq, mfderiv_comp r hg hψ.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- A change of charts gives back the point. -/
theorem chart_of_isLift {i j : Y} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : sphereAtlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    chart j (ψ r) = chart i r :=
  hl.2.2.2.2 r hr

/-- A change of charts is differentiable. -/
theorem differentiableAt_of_isLift {i j : Y} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : sphereAtlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) : DifferentiableAt ℝ ψ r :=
  (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)

/-- A change of charts differentiates to a change of the differentials. -/
theorem mfderiv_lift {i j : Y} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : sphereAtlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) (v : Coord 3) :
    chartDeriv i r v = chartDeriv j (ψ r) (fderiv ℝ ψ r v) :=
  mfderiv_eq_comp (f := chart i) (g := chart j) (ψ := ψ)
    (Filter.eventuallyEq_of_mem (hl.1.mem_nhds hr) fun _ hq => (chart_of_isLift hl hq).symm)
    ((contMDiff_chart j _).mdifferentiableAt (by simp)) (differentiableAt_of_isLift hl hr) v

/-- They preserve orientation among themselves. -/
theorem isOriented_sphereAtlas : sphereAtlas.IsOriented := by
  intro i j U ψ hl r hr
  set D : Coord 3 →L[ℝ] Coord 3 := fderiv ℝ ψ r
  have hdet : LinearMap.det D.toLinearMap = (jacobian ψ r).det := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis D.toLinearMap]
    congr 1
  have e : chartDeriv i r = (chartDeriv j (ψ r)).comp D :=
    ContinuousLinearMap.ext (mfderiv_lift hl hr)
  have hne : LinearMap.det D.toLinearMap ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have hker : D v = 0 := hv
    have h1 : chartDeriv i r v = chartDeriv i r 0 := by
      rw [e, ContinuousLinearMap.comp_apply, hker, map_zero, map_zero]
    exact hv0 ((bijective_chart i r).1 h1)
  have hi : Manifold.frameSign (V := Coord 3) (orientation.toFun (chart i r))
      (pushFrame (chartDeriv i r)) = 1 := frameSign_chartAt i r
  have hj : Manifold.frameSign (V := Coord 3) (orientation.toFun (chart j (ψ r)))
      (pushFrame (chartDeriv j (ψ r))) = 1 := frameSign_chartAt j (ψ r)
  rw [show chart j (ψ r) = chart i r from hl.2.2.2.2 r hr] at hj
  rw [e] at hi
  replace hi := (frameSign_pushFrame_comp (orientation.toFun (chart i r)) _
    (bijective_chart j _) D hne).symm.trans hi
  replace hi := (congrArg (fun a => _ * a) hj).symm.trans hi
  rw [mul_one] at hi
  rw [← hdet]
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with h | h
  · rw [sign_neg h] at hi
    norm_num at hi
  · exact hne h

/-! ### The metric -/

/-- The plane times space, with the norm of the sum of squares. -/
abbrev Ambient : Type := WithLp 2 (ℂ × EuclideanSpace ℝ (Fin 3))

/-- The point in the plane times space. -/
def embed (y : Y) : Ambient :=
  WithLp.toLp 2 (((parts y).1 : ℂ), ((parts y).2 : EuclideanSpace ℝ (Fin 3)))

/-- A point with given components in the plane times space. -/
theorem embed_point (p : Circle × Sphere) :
    embed (point p) = WithLp.toLp 2 ((p.1 : ℂ), (p.2 : EuclideanSpace ℝ (Fin 3))) := by
  rw [embed, parts_point]

/-- The linear map to the sum of squares norm. -/
def toAmbient : (ℂ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] Ambient :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap

/-- The embedding is smooth. -/
theorem contMDiff_embed : ContMDiff (𝓡 3) 𝓘(ℝ, Ambient) ∞ embed := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => ((parts y).1 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp Knot.UnknotSurgery.toCarrier.symm.contMDiff)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun y => ((parts y).2 : EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp Knot.UnknotSurgery.toCarrier.symm.contMDiff)
  exact toAmbient.contDiff.contMDiff.comp (h1.prodMk_space h2)

/-- A chart followed by the embedding. -/
def shape (c : Y) (x : Coord 3) : Ambient := embed (chart c x)

/-- It is smooth. -/
theorem contDiff_shape (c : Y) : ContDiff ℝ ∞ (shape c) :=
  contMDiff_iff_contDiff.1 (contMDiff_embed.comp (contMDiff_chart c))

/-- The embedding is an immersion. -/
theorem injective_mfderiv_embed (y : Y) :
    Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) embed y) := by
  let f : Circle → ℂ := fun z => (z : ℂ)
  let g : Sphere → EuclideanSpace ℝ (Fin 3) := fun p => (p : EuclideanSpace ℝ (Fin 3))
  have hf : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) f (parts y).1 :=
    (contMDiff_coe_sphere (m := ∞) _).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (parts y).2 :=
    (contMDiff_coe_sphere (m := ∞) _).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt (𝓡 3) ((𝓡 1).prod (𝓡 2)) parts y :=
    (Knot.UnknotSurgery.toCarrier.symm.contMDiff y).mdifferentiableAt (by simp)
  have hpm := hf.hasMFDerivAt.prodMap (p := parts y) hg.hasMFDerivAt
  have hall := (toAmbient.hasFDerivAt (x := Prod.map f g (parts y))).hasMFDerivAt.comp y
    (((hpm).congr_mfderiv rfl).comp y hs.hasMFDerivAt)
  intro v w hvw
  have e : mfderiv (𝓡 3) 𝓘(ℝ, Ambient) embed y =
      toAmbient.comp (((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) f (parts y).1).prodMap
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (parts y).2)).comp
          (mfderiv (𝓡 3) ((𝓡 1).prod (𝓡 2)) parts y)) := hall.mfderiv
  rw [e] at hvw
  have h1 := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ (EuclideanSpace ℝ (Fin 3))).symm.injective hvw
  have hb : Function.Bijective (mfderiv (𝓡 3) ((𝓡 1).prod (𝓡 2)) parts y) :=
    (Knot.UnknotSurgery.toCarrier.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)
  refine hb.1 (Prod.ext ?_ ?_)
  · exact injective_mvfderiv_subtypeVal_sphere _ (congrArg Prod.fst h1)
  · exact injective_mvfderiv_subtypeVal_sphere _ (congrArg Prod.snd h1)

/-- So is a chart followed by it. -/
theorem injective_fderiv_shape (c : Y) (x : Coord 3) :
    Function.Injective (fderiv ℝ (shape c) x) := by
  have h := mfderiv_comp x ((contMDiff_embed _).mdifferentiableAt (by simp))
    ((contMDiff_chart c x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  rw [show fderiv ℝ (shape c) x = _ from h]
  exact (injective_mfderiv_embed _).comp (bijective_chart c x).1

/-- A change of charts carries one coordinate vector to the combination of the others. -/
theorem fderiv_shape_lift {i j : Y} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : sphereAtlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) (v : Coord 3) :
    fderiv ℝ (shape i) r v = fderiv ℝ (shape j) (ψ r) (fderiv ℝ ψ r v) := by
  have hψ : DifferentiableAt ℝ ψ r :=
    (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)
  have e : shape i =ᶠ[𝓝 r] shape j ∘ ψ := by
    filter_upwards [hl.1.mem_nhds hr] with q hq
    exact (congrArg embed (hl.2.2.2.2 q hq)).symm
  rw [e.fderiv_eq, fderiv_comp r ((contDiff_shape j).differentiable (by simp) _) hψ]
  rfl

/-- The product of the round metrics, induced from the plane times space. -/
def sphereMetric : BifoldMetric sphereAtlas where
  gram c x := Matrix.gram ℝ fun μ => fderiv ℝ (shape c) x (EuclideanSpace.single μ 1)
  contDiffOn_gram c μ ν := by
    have h : ∀ a : Fin 3, ContDiff ℝ ∞ fun x =>
        fderiv ℝ (shape c) x (EuclideanSpace.single a 1) := fun a =>
      ((contDiff_shape c).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    exact ((h μ).inner ℝ (h ν)).contDiffOn
  posDef_gram c x _ := by
    refine Matrix.posDef_gram_of_linearIndependent ?_
    have hl := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.map'
      (fderiv ℝ (shape c) x).toLinearMap (LinearMap.ker_eq_bot.2 (injective_fderiv_shape c x))
    have e : (fun μ => fderiv ℝ (shape c) x (EuclideanSpace.single μ 1)) =
        ⇑(fderiv ℝ (shape c) x).toLinearMap ∘ ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis :=
      funext fun μ => by simp
    rw [e]
    exact hl
  gram_lift i j U ψ hl r hr := by
    have e : ∀ μ, fderiv ℝ ψ r (EuclideanSpace.single μ 1) =
        ∑ ν, jacobian ψ r ν μ • EuclideanSpace.single ν (1 : ℝ) := fun μ => coord_ext fun k => by
      simp [jacobian, Pi.single_apply]
    ext μ ν
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.gram_apply,
      fderiv_shape_lift hl hr, e, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_comm]
    ring

/-! ### The field -/

/-- The rotation of the circle factor. -/
def rotate (p : ℝ × Y) : Y := point (Circle.exp p.1 * (parts p.2).1, (parts p.2).2)

/-- It is smooth. -/
theorem contMDiff_rotate : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ rotate := by
  have hp := Knot.UnknotSurgery.toCarrier.symm.contMDiff
  exact Knot.UnknotSurgery.toCarrier.contMDiff.comp
    (((contMDiff_circleExp.comp contMDiff_fst).mul
      (contMDiff_fst.comp (hp.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp (hp.comp contMDiff_snd)))

/-- At the time zero nothing moves. -/
theorem rotate_zero (y : Y) : rotate (0, y) = y := by
  rw [rotate, Circle.exp_zero, one_mul]
  exact point_parts y

/-- The rotation read in a chart. -/
def flow (c : Y) (p : ℝ × Coord 3) : Coord 3 := coord c (rotate (p.1, chart c p.2))

/-- Where the rotation stays in the chart. -/
def flowDomain (c : Y) : Set (ℝ × Coord 3) :=
  (fun p : ℝ × Coord 3 => rotate (p.1, chart c p.2)) ⁻¹' (stdChart c).source

/-- The rotation of a point of a chart depends smoothly on time and point. -/
theorem contMDiff_rotate_chart (c : Y) :
    ContMDiff 𝓘(ℝ, ℝ × Coord 3) (𝓡 3) ∞
      fun p : ℝ × Coord 3 => rotate (p.1, chart c p.2) :=
  contMDiff_rotate.comp (contDiff_fst.contMDiff.prodMk
    ((contMDiff_chart c).comp contDiff_snd.contMDiff))

/-- That set is open. -/
theorem isOpen_flowDomain (c : Y) : IsOpen (flowDomain c) :=
  (stdChart c).open_source.preimage (contMDiff_rotate_chart c).continuous

/-- At the time zero it is everything. -/
theorem zero_mem_flowDomain (c : Y) (x : Coord 3) : ((0 : ℝ), x) ∈ flowDomain c := by
  show rotate (0, chart c x) ∈ (stdChart c).source
  rw [rotate_zero]
  exact chart_mem c x

/-- The rotation in a chart is smooth there. -/
theorem contDiffOn_flow (c : Y) : ContDiffOn ℝ ∞ (flow c) (flowDomain c) :=
  contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_coord c).comp (contMDiff_rotate_chart c).contMDiffOn Subset.rfl)

/-- The velocity of the rotation in a chart. -/
def fieldDir (c : Y) (x : Coord 3) : Coord 3 := fderiv ℝ (flow c) (0, x) (1, 0)

/-- It is the derivative in time. -/
theorem hasDerivAt_flow (c : Y) (x : Coord 3) :
    HasDerivAt (fun s => flow c (s, x)) (fieldDir c x) 0 := by
  have h : HasFDerivAt (flow c) (fderiv ℝ (flow c) (0, x)) (0, x) :=
    (((contDiffOn_flow c).contDiffAt ((isOpen_flowDomain c).mem_nhds
      (zero_mem_flowDomain c x))).differentiableAt (by simp)).hasFDerivAt
  exact h.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))

/-- The rotation in a chart starts at the point. -/
theorem flow_zero (c : Y) (x : Coord 3) : flow c (0, x) = x := by
  rw [flow, rotate_zero, coord_chart]

/-- The velocity of the embedded rotation is the unit tangent of the circle. -/
theorem fderiv_shape_fieldDir (c : Y) (x : Coord 3) :
    fderiv ℝ (shape c) x (fieldDir c x) =
      toAmbient (Complex.I * ((parts (chart c x)).1 : ℂ), 0) := by
  have hg : HasFDerivAt (shape c) (fderiv ℝ (shape c) x) (flow c (0, x)) := by
    rw [flow_zero]
    exact ((contDiff_shape c).differentiable (by simp) x).hasFDerivAt
  have hs : HasDerivAt (fun s => shape c (flow c (s, x))) (fderiv ℝ (shape c) x (fieldDir c x)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s => flow c (s, x)) (0 : ℝ) hg (hasDerivAt_flow c x)
  have he : (fun s : ℝ => toAmbient (Complex.exp (s * Complex.I) * ((parts (chart c x)).1 : ℂ),
      ((parts (chart c x)).2 : EuclideanSpace ℝ (Fin 3)))) =ᶠ[𝓝 (0 : ℝ)]
        fun s => shape c (flow c (s, x)) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      ((isOpen_flowDomain c).mem_nhds (zero_mem_flowDomain c x))] with s hs
    have hs' : rotate (s, chart c x) ∈ (stdChart c).source := hs
    show _ = embed (chart c (coord c (rotate (s, chart c x))))
    rw [chart_coord hs', rotate, embed_point]
    rfl
  have h1 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * ((parts (chart c x)).1 : ℂ))
      (Complex.I * ((parts (chart c x)).1 : ℂ)) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp).mul_const
      ((parts (chart c x)).1 : ℂ)
  exact (hs.congr_of_eventuallyEq he).unique (toAmbient.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h1.prodMk (hasDerivAt_const (0 : ℝ) _)))

/-- The velocity is smooth. -/
theorem contDiff_fieldDir (c : Y) : ContDiff ℝ ∞ (fieldDir c) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have hd := ((contDiffOn_flow c).fderiv_of_isOpen (isOpen_flowDomain c)
    (m := ∞) le_rfl).contDiffAt ((isOpen_flowDomain c).mem_nhds (zero_mem_flowDomain c x))
  exact (ContDiffAt.comp x hd (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const

/-- It has length one. -/
theorem unit_fieldDir (c : Y) (x : Coord 3) :
    ∑ μ, ∑ ν, sphereMetric.gram c x μ ν * fieldDir c x μ * fieldDir c x ν = 1 := by
  have e : fieldDir c x = ∑ μ, fieldDir c x μ • EuclideanSpace.single μ (1 : ℝ) :=
    coord_ext fun k => by simp [Pi.single_apply]
  have hn : ‖fderiv ℝ (shape c) x (fieldDir c x)‖ = 1 := by
    rw [fderiv_shape_fieldDir]
    show ‖WithLp.toLp 2 (Complex.I * ((parts (chart c x)).1 : ℂ),
      (0 : EuclideanSpace ℝ (Fin 3)))‖ = 1
    rw [WithLp.prod_norm_eq_of_L2]
    simp [Circle.norm_coe]
  have h2 : inner ℝ (fderiv ℝ (shape c) x (fieldDir c x))
      (fderiv ℝ (shape c) x (fieldDir c x)) = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [e] at h2
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right] at h2
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_) h2
  simp only [sphereMetric, Matrix.gram_apply]
  rw [real_inner_comm]
  ring

/-- The changes of charts carry it into itself. -/
theorem fderiv_lift_fieldDir {i j : Y} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : sphereAtlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    fderiv ℝ ψ r (fieldDir i r) = fieldDir j (ψ r) := by
  have hc : ContinuousAt (fun s : ℝ => flow i (s, r)) 0 := (hasDerivAt_flow i r).continuousAt
  have hU : ∀ᶠ s in 𝓝 (0 : ℝ), flow i (s, r) ∈ U :=
    hc.preimage_mem_nhds (hl.1.mem_nhds (by rwa [flow_zero]))
  have he : (fun s => flow j (s, ψ r)) =ᶠ[𝓝 (0 : ℝ)] ψ ∘ fun s => flow i (s, r) := by
    filter_upwards [hU, (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      ((isOpen_flowDomain i).mem_nhds (zero_mem_flowDomain i r))] with s hs hs'
    have hm : rotate (s, chart i r) ∈ (stdChart i).source := hs'
    show coord j (rotate (s, chart j (ψ r))) = ψ (flow i (s, r))
    rw [eq_coord_of_lift (hl.2.2.2.2 _ hs),
      show flow i (s, r) = coord i (rotate (s, chart i r)) from rfl, chart_coord hm,
      show chart j (ψ r) = chart i r from hl.2.2.2.2 r hr]
  have hψ : HasFDerivAt ψ (fderiv ℝ ψ r) (flow i (0, r)) := by
    rw [flow_zero]
    exact ((hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt
  exact (((HasFDerivAt.comp_hasDerivAt (f := fun s => flow i (s, r)) (0 : ℝ) hψ
    (hasDerivAt_flow i r))).congr_of_eventuallyEq he).unique (hasDerivAt_flow j (ψ r))

end FarTopology.Excision.SphereCircle

end
