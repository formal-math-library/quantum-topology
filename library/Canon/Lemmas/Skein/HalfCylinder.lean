/-
The half-cylinder `[0, ∞) × S¹`: the push into the interior and its level circles.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.SqrtSignCurves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The half-cylinder

The half-cylinder is the surface `EuclideanHalfSpace 1 × Circle`, the product of the half line
`[0, ∞)` with the circle.  Its boundary is the circle of the points with coordinate `0` in the
half line, and the sets of the points with a given coordinate `c ≥ 0` are its level circles.
Adding a smooth step to the coordinate pushes the half-cylinder into its interior: this is an
isotopy of embeddings which starts at the identity and moves the boundary circle to the level
circle of height `1`.  The level circles of positive height carry vertical framed links of the
thickened half-cylinder, and the classes of these links in the skein module are not the class of
the empty link.

## Main definitions

* `Skein.halfCylinderPush u`: the map `(t, z) ↦ (t + s u, z)` of the half-cylinder into itself,
  for the smooth step `s`.
* `Skein.halfCylinderCircle c`: the level circle of height `c`, as a knot of the half-cylinder.

## Main results

* `Skein.contMDiff_halfCylinderPush`, `Skein.halfCylinderPush_zero`,
  `Skein.injective_halfCylinderPush`, `Skein.injective_mfderiv_halfCylinderPush`,
  `Skein.isInteriorPoint_halfCylinderPush`: the push is smooth in time and point, the identity
  at time `0`, an injective immersion at every time, and has its values in the interior at
  positive times.
* `Skein.isBoundaryPoint_halfCylinder_iff`: the boundary points are those of coordinate `0`.
* `Skein.carrier_halfCylinderCircle`, `Skein.image_halfCylinderPush_one`: the image of the
  level circle of height `c`, and its image under the push at time `1`, the level circle of
  height `c + 1`.
* `Skein.mk_ofSet_halfCylinder_level_ne_mk_empty`: when `A + A⁻¹ = 1` and `2 ≠ 0`, the class of
  the vertical framed link over a level circle of positive height is not the class of the empty
  link.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace Skein

/-- The push of the half-cylinder `[0, ∞) × S¹` into itself at time `u`: the point `(t, z)` goes
to `(t + s u, z)`, where `s` is the smooth step `Real.smoothTransition`, which vanishes for
`u ≤ 0`, is positive for `u > 0` and is `1` for `u ≥ 1`. -/
def halfCylinderPush (u : ℝ) (p : EuclideanHalfSpace 1 × Circle) : EuclideanHalfSpace 1 × Circle :=
  (halfLineMk (halfLineCoord p.1 + Real.smoothTransition u), p.2)

/-- The coordinate of the image of a point under the push at time `u`. -/
theorem halfLineCoord_halfCylinderPush (u : ℝ) (p : EuclideanHalfSpace 1 × Circle) :
    halfLineCoord (halfCylinderPush u p).1 = halfLineCoord p.1 + Real.smoothTransition u :=
  halfLineCoord_mk_of_nonneg
    (add_nonneg (halfLineCoord_nonneg p.1) (Real.smoothTransition.nonneg u))

/-- The push of the half-cylinder is smooth in the time and the point together. -/
theorem contMDiff_halfCylinderPush :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 1))) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun p : ℝ × (EuclideanHalfSpace 1 × Circle) => halfCylinderPush p.1 p.2) := by
  refine ContMDiff.prodMk ?_ (contMDiff_snd.comp contMDiff_snd)
  refine contMDiff_halfLineMk_comp ?_ fun p =>
    add_nonneg (halfLineCoord_nonneg p.2.1) (Real.smoothTransition.nonneg p.1)
  exact (contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd)).add
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst)

/-- At time `0` the push is the identity. -/
theorem halfCylinderPush_zero (x : EuclideanHalfSpace 1 × Circle) : halfCylinderPush 0 x = x := by
  unfold halfCylinderPush
  rw [Real.smoothTransition.zero, add_zero, halfLineMk_coord]

/-- Each push of the half-cylinder is injective. -/
theorem injective_halfCylinderPush (u : ℝ) : Function.Injective (halfCylinderPush u) := by
  intro p q h
  have h1 := congrArg (fun x : EuclideanHalfSpace 1 × Circle => halfLineCoord x.1) h
  simp only [halfLineCoord_halfCylinderPush] at h1
  have h2 : (halfCylinderPush u p).2 = (halfCylinderPush u q).2 := congrArg Prod.snd h
  exact Prod.ext (halfLine_ext (add_right_cancel h1)) h2

/-- The differential of the map `(s, z) ↦ (s, z)` from the half-cylinder `[0, ∞) × S¹` to the
cylinder `ℝ × S¹` is bijective, at boundary points too. -/
theorem bijective_mfderiv_halfCylinder_coord (p : EuclideanHalfSpace 1 × Circle) :
    Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1))
      (Prod.map halfLineCoord (id : Circle → Circle)) p) := by
  have hcoord : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p.1
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasMFDerivAt.comp p.1
      (𝓡∂ 1).hasMFDerivAt
  have hk1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p.1 := hcoord.mdifferentiableAt
  have hk2 : MDifferentiableAt (𝓡 1) (𝓡 1) (id : Circle → Circle) p.2 := mdifferentiableAt_id
  have hproj : Function.Bijective
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    refine ⟨fun x y hxy => ?_, fun u => ⟨EuclideanSpace.single 0 u, by simp⟩⟩
    ext i
    rw [Subsingleton.elim i 0]
    exact hxy
  rw [mfderiv_prodMap hk1 hk2, hcoord.mfderiv, mfderiv_id]
  exact Function.Bijective.prodMap hproj Function.bijective_id

/-- The differential of each push of the half-cylinder is injective at every point: the push is
an immersion. -/
theorem injective_mfderiv_halfCylinderPush (u : ℝ) (x : EuclideanHalfSpace 1 × Circle) :
    Function.Injective
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) (halfCylinderPush u) x) := by
  set c : ℝ := Real.smoothTransition u with hc
  let π : EuclideanHalfSpace 1 × Circle → ℝ × Circle := Prod.map halfLineCoord id
  let τ : ℝ × Circle → ℝ × Circle := Prod.map (fun t : ℝ => t + c) id
  have hπ : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ π :=
    contMDiff_halfLineCoord.prodMap contMDiff_id
  have hpush : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ (halfCylinderPush u) :=
    contMDiff_halfCylinderPush.comp (contMDiff_const.prodMk contMDiff_id)
  have hadd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + c) (π x).1 :=
    ((contDiff_id.add contDiff_const).contMDiff (n := ∞)).mdifferentiableAt (by simp)
  have hid : MDifferentiableAt (𝓡 1) (𝓡 1) (id : Circle → Circle) (π x).2 :=
    mdifferentiableAt_id
  have hτ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) τ (π x) :=
    hadd.prodMap hid
  have hcomm : π ∘ halfCylinderPush u = τ ∘ π := by
    funext p
    exact Prod.ext (halfLineCoord_halfCylinderPush u p) rfl
  have h1 : mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) (π ∘ halfCylinderPush u) x =
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) π (halfCylinderPush u x)).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) (halfCylinderPush u) x) :=
    mfderiv_comp x (hπ.mdifferentiableAt (by simp)) (hpush.mdifferentiableAt (by simp))
  have h2 : mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) (τ ∘ π) x =
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) τ (π x)).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) π x) :=
    mfderiv_comp x hτ (hπ.mdifferentiableAt (by simp))
  have hτinj : Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) τ (π x)) := by
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + c) (π x).1 =
        ContinuousLinearMap.id ℝ ℝ := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id _).add_const c).fderiv
    rw [show τ = Prod.map (fun t : ℝ => t + c) id from rfl, mfderiv_prodMap hadd hid, hd,
      mfderiv_id]
    exact Function.Injective.prodMap Function.injective_id Function.injective_id
  intro v w hvw
  have e : ∀ v, mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) π (halfCylinderPush u x)
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) (halfCylinderPush u) x v) =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) τ (π x)
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) π x v) := by
    intro v
    have h3 := mfderiv_congr (I := (𝓡∂ 1).prod (𝓡 1)) (I' := 𝓘(ℝ, ℝ).prod (𝓡 1)) (x := x) hcomm
    rw [h1, h2] at h3
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin 1) => L v) h3
  have h4 := e v
  rw [hvw, e w] at h4
  exact (bijective_mfderiv_halfCylinder_coord x).1 (hτinj h4.symm)

/-- A point of the half-cylinder is a boundary point exactly when its coordinate in the half line
vanishes. -/
theorem isBoundaryPoint_halfCylinder_iff (p : EuclideanHalfSpace 1 × Circle) :
    ((𝓡∂ 1).prod (𝓡 1)).IsBoundaryPoint p ↔ halfLineCoord p.1 = 0 := by
  have h1 : ((𝓡∂ 1).prod (𝓡 1)).IsBoundaryPoint p ↔ (𝓡∂ 1).IsBoundaryPoint p.1 := by
    change p ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle) ↔ _
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  rw [h1, ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [mfld_simps]
  exact eq_comm

/-- For `u > 0` the push of the half-cylinder at time `u` takes its values in the interior. -/
theorem isInteriorPoint_halfCylinderPush {u : ℝ} (hu : 0 < u)
    (x : EuclideanHalfSpace 1 × Circle) :
    ((𝓡∂ 1).prod (𝓡 1)).IsInteriorPoint (halfCylinderPush u x) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_halfCylinder_iff,
    halfLineCoord_halfCylinderPush]
  have h1 := halfLineCoord_nonneg x.1
  have h2 := Real.smoothTransition.pos_of_pos hu
  linarith

/-- The level circle of height `c` of the half-cylinder, as a knot: the curve
`t ↦ (c, exp (i t))`.  For `c < 0` it is the boundary circle, as for `c = 0`. -/
def halfCylinderCircle (c : ℝ) :
    Knot.Link ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle) 1 where
  toFun _ t := (halfLineMk c, Circle.exp t)
  contMDiff' _ := contMDiff_const.prodMk contMDiff_circleExp
  periodic' _ t := congrArg (Prod.mk (halfLineMk c)) (Circle.periodic_exp t)
  mfderiv_ne_zero' _ t := by
    intro h
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun _ : ℝ => halfLineMk c) t :=
      mdifferentiableAt_const
    have h2 := mfderiv_prodMk h1 (mdifferentiableAt_circleExp t)
    rw [h] at h2
    apply circleExpVelocity_ne_zero t
    have h3 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      (L 1).2) h2
    exact h3.symm
  injective' i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    have h1 : Circle.exp s = Circle.exp t := congrArg Prod.snd h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨m, by rw [hm]; ring⟩

/-- The level circle `halfCylinderCircle c` is the curve `t ↦ (halfLineMk c, Circle.exp t)`. -/
@[simp] theorem halfCylinderCircle_apply (c : ℝ) (i : Fin 1) (t : ℝ) :
    halfCylinderCircle c i t = (halfLineMk c, Circle.exp t) := rfl

/-- For `c ≥ 0` the image of the level circle of height `c` is the set of the points of the
half-cylinder with coordinate `c` in the half line. -/
theorem carrier_halfCylinderCircle {c : ℝ} (hc : 0 ≤ c) :
    (halfCylinderCircle c).carrier = {p | halfLineCoord p.1 = c} := by
  ext p
  simp only [Knot.Link.carrier, mem_iUnion, mem_range, halfCylinderCircle_apply, mem_ofPred_eq]
  constructor
  · rintro ⟨_, t, rfl⟩
    exact halfLineCoord_mk_of_nonneg hc
  · intro hp
    obtain ⟨t, -, ht⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ p.2)
    refine ⟨0, t, Prod.ext (halfLine_ext ?_) ht⟩
    rw [halfLineCoord_mk_of_nonneg hc, hp]

/-- For `c ≥ 0` the push at time `1` carries the level circle of height `c` onto the level
circle of height `c + 1`. -/
theorem image_halfCylinderPush_one {c : ℝ} (hc : 0 ≤ c) :
    halfCylinderPush 1 '' {p | halfLineCoord p.1 = c} = {p | halfLineCoord p.1 = c + 1} := by
  ext p
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [halfLineCoord_halfCylinderPush, Real.smoothTransition.one, hq]
  · intro hp
    refine ⟨(halfLineMk c, p.2), halfLineCoord_mk_of_nonneg hc, ?_⟩
    refine Prod.ext (halfLine_ext ?_) rfl
    rw [halfLineCoord_halfCylinderPush, Real.smoothTransition.one, halfLineCoord_mk_of_nonneg hc,
      hp]

/-- For `c > 0` the level circle of height `c` lies in the interior of the half-cylinder. -/
theorem isInteriorPoint_halfCylinderCircle {c : ℝ} (hc : 0 < c) (i : Fin 1) (t : ℝ) :
    ((𝓡∂ 1).prod (𝓡 1)).IsInteriorPoint (halfCylinderCircle c i t) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_halfCylinder_iff,
    halfCylinderCircle_apply, halfLineCoord_mk_of_nonneg hc.le]
  exact hc.ne'

/-- For `c > 0` the product of the level circle of height `c` with the segment of heights
`[-1, 1]` is the underlying set of a framed link of the thickened half-cylinder. -/
theorem coe_ofSet_halfCylinder_level {c : ℝ} (hc : 0 < c) :
    ((FramedLink.ofSet (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        ({p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = c} ×ˢ Icc (-1 : ℝ) 1) :
      FramedLink (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((EuclideanHalfSpace 1 × Circle) × ℝ)) :
        Set ((EuclideanHalfSpace 1 × Circle) × ℝ)) =
      {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = c} ×ˢ Icc (-1 : ℝ) 1 := by
  rw [← carrier_halfCylinderCircle hc.le]
  exact FramedLink.coe_ofSet (exists_isBandFamily_carrier_prod_Icc (halfCylinderCircle c)
    (isInteriorPoint_halfCylinderCircle hc) (by norm_num))

/-- **The sign of the level circles of the half-cylinder.**  For `c ≥ 0`, a framed link of the
thickened half-cylinder whose underlying set is the product of the level circle of height `c`
with the segment of heights `[-1, 1]` has sign `-1` for the coordinate of the circle factor:
this coordinate winds once around the origin along the level circle, so it has no continuous
square root there. -/
theorem sqrtSign_eq_neg_one_of_coe_eq_halfCylinder_level {c : ℝ} (hc : 0 ≤ c)
    (L : FramedLink (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((EuclideanHalfSpace 1 × Circle) × ℝ))
    (hL : (L : Set ((EuclideanHalfSpace 1 × Circle) × ℝ)) =
      {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = c} ×ˢ Icc (-1 : ℝ) 1) :
    L.sqrtSign (fun p => ((p.1.2 : Circle) : ℂ)) = -1 := by
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  let γ : Fin 1 → C(Circle, EuclideanHalfSpace 1 × Circle) :=
    fun _ => ⟨fun z => (halfLineMk c, z), by fun_prop⟩
  have hinj : Function.Injective (γ 0) := fun z w h => congrArg Prod.snd h
  have hr : range (γ 0) = {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = c} := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact halfLineCoord_mk_of_nonneg hc
    · intro hp
      refine ⟨p.2, Prod.ext (halfLine_ext ?_) rfl⟩
      change halfLineCoord (halfLineMk c) = halfLineCoord p.1
      rw [halfLineCoord_mk_of_nonneg hc]
      exact hp.symm
  have hL' : (L : Set ((EuclideanHalfSpace 1 × Circle) × ℝ)) =
      (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [hL, ← hr]
    congr 1
    exact (iUnion_const _).symm
  rw [FramedLink.sqrtSign_eq_prod_range
    (fun p : EuclideanHalfSpace 1 × Circle => ((p.2 : Circle) : ℂ))
    (fun i j hij => absurd (Subsingleton.elim i j) hij) L hL', Fin.prod_univ_one]
  refine pieceSign_of_not_hasSqrtOn fun hs => ?_
  have h := (SqrtSection.hasSqrtOn_range_iff_even_degree
    (ContinuousMap.snd : C(EuclideanHalfSpace 1 × Circle, Circle)) (γ 0) hinj).1 hs
  have e : (ContinuousMap.snd : C(EuclideanHalfSpace 1 × Circle, Circle)).comp (γ 0) =
      ContinuousMap.id Circle := rfl
  rw [e, Circle.degree_id] at h
  exact absurd h (by decide)

/-- **A level circle of the half-cylinder is not the unit of the skein module.**  Let
`A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients, and let `c > 0`.  For every orientation
of the thickened half-cylinder, the class of the vertical framed link over the level circle of
height `c` differs from the class of the empty link: the sign functional for the coordinate of
the circle factor takes the value `-1` on the first and `1` on the second. -/
theorem mk_ofSet_halfCylinder_level_ne_mk_empty
    (o : Manifold.Orientation (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      ((EuclideanHalfSpace 1 × Circle) × ℝ))
    {R : Type*} [CommRing R] (A : Rˣ) (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    SkeinModule.mk o R A (FramedLink.ofSet (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        ({p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = c} ×ˢ Icc (-1 : ℝ) 1)) ≠
      SkeinModule.mk o R A ∅ := by
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have hu : Continuous fun p : (EuclideanHalfSpace 1 × Circle) × ℝ => ((p.1.2 : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hne : ∀ p : (EuclideanHalfSpace 1 × Circle) × ℝ, ((p.1.2 : Circle) : ℂ) ≠ 0 :=
    fun p => Circle.coe_ne_zero p.1.2
  intro h
  have h' := congrArg (SkeinModule.sqrtSignHom o R A _ hu hne hA) h
  rw [SkeinModule.sqrtSignHom_mk, SkeinModule.sqrtSignHom_mk, FramedLink.sqrtSign_empty,
    sqrtSign_eq_neg_one_of_coe_eq_halfCylinder_level hc.le _ (coe_ofSet_halfCylinder_level hc)]
    at h'
  apply h2
  push_cast at h'
  linear_combination -h'

end Skein
