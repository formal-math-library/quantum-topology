/-
Orientation of the polar collars of round circles in the plane.
-/
import Canon.Bordism.HalfLine
import Canon.Surface.Torus
import Canon.Lemmas.PlanarDomain.PolarDeriv
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.HalfLineDeriv
import Canon.Lemmas.LinearAlgebra.Orientation.ProdLine

/-!
# Orientation of the polar collars

A round circle in the complex plane has the polar collar `(t, w) ↦ a + r κ(t) w`, defined on the
half-infinite cylinder `[0, ∞) × S¹`.  This file shows that the collar preserves orientation, and
that the reflected collar `(t, w) ↦ a + r κ(-t) w`, which parametrises the inside of the circle,
reverses it.  Here the cylinder carries the product of the standard orientation of the half line
and the counterclockwise orientation of the circle, in this order, and the plane its standard
orientation, for which `(1, I)` is a positive basis.

The computation is made for any map of the cylinder given in angular coordinates: the
differential sends the frame of the cylinder to the two partial derivatives `u` and `v`, and the
map preserves or reverses orientation according to the sign of `im (conj u * v)`.

## Main definitions and results

* `PlanarDomain.complexOrientation`, `PlanarDomain.planeOrientation`: the standard orientation of
  the complex plane, as a vector space and as a manifold.
* `PlanarDomain.cylinderFrame`: the frame of the cylinder `[0, ∞) × S¹`.
* `PlanarDomain.mfderiv_cylinderFrame`: the differential of a map given in angular coordinates,
  on the frame.
* `PlanarDomain.preservesAt_of_im_pos`, `PlanarDomain.preservesAt_neg_of_im_neg`: the sign
  criterion.
* `PlanarDomain.preservesAt_polar`, `PlanarDomain.preservesAt_neg_polar`: the polar collar
  preserves orientation, the reflected polar collar reverses it.
-/

open Set Function Module
open scoped Topology ContDiff Manifold

noncomputable section

namespace PlanarDomain

open Manifold

/-- The standard orientation of the complex plane, for which `(1, I)` is a positive basis, with
the index type used for orientations of manifolds. -/
def complexOrientation : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) :=
  Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm) Complex.orientation

/-- The standard orientation of the complex plane as a manifold: every tangent plane is `ℂ` with
the orientation in which `(1, I)` is a positive basis. -/
def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) complexOrientation

/-- The frame of the half-infinite cylinder `[0, ∞) × S¹` at the point `p`: the coordinate
vector of the half line, followed by the counterclockwise tangent vector of the circle. -/
def cylinderFrame (p : EuclideanHalfSpace 1 × Circle) :
    Basis (Fin 2) ℝ (TangentSpace ((𝓡∂ 1).prod (𝓡 1)) p) :=
  ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.prod (Surface.circleFrame p.2)).reindex
    finSumFinEquiv

/-- The first vector of the frame of the half-infinite cylinder is the coordinate vector of the
half line. -/
theorem cylinderFrame_zero (p : EuclideanHalfSpace 1 × Circle) :
    cylinderFrame p 0 = ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0, 0) :=
  Orientation.prod_reindex_finSumFinEquiv_zero (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    (Surface.circleFrame p.2)

/-- The second vector of the frame of the half-infinite cylinder is the counterclockwise tangent
vector of the circle. -/
theorem cylinderFrame_one (p : EuclideanHalfSpace 1 × Circle) :
    cylinderFrame p 1 = (0, Surface.circleTangent p.2) :=
  (Orientation.prod_reindex_finSumFinEquiv_one (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    (Surface.circleFrame p.2)).trans
      (congrArg (Prod.mk (0 : EuclideanSpace ℝ (Fin 1))) (Surface.circleFrame_apply p.2 0))

/-- The half-infinite cylinder `[0, ∞) × S¹` has dimension two. -/
theorem finrank_cylinder :
    finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin]

/-- The product orientation of the half-infinite cylinder `[0, ∞) × S¹`, half line first, is the
orientation of its frame. -/
theorem halfLine_prod_circleOrientation_toFun (p : EuclideanHalfSpace 1 × Circle) :
    (BordismB.halfLine.prod Surface.circleOrientation).toFun p =
      ((cylinderFrame p).reindex (finCongr finrank_cylinder.symm)).orientation :=
  Orientation.prod_orientation_of_finrank_eq_one
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
    finrank_cylinder (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Surface.circleFrame p.2)
    (cylinderFrame p) (cylinderFrame_zero p)
    ((cylinderFrame_one p).trans (congrArg (Prod.mk 0) (Surface.circleFrame_apply p.2 0).symm))

/-- The differential of a map `K` of the half-infinite cylinder `[0, ∞) × S¹` into a vector
space, on the two vectors of the frame: if `K (s, exp (i θ)) = G (t, θ)`, where `t` is the
coordinate of `s`, and `G` has the partial derivatives `u` and `v` at `(t, θ)`, then the
differential of `K` sends the coordinate vector of the half line to `u` and the counterclockwise
tangent vector of the circle to `v`. -/
theorem mfderiv_cylinderFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : EuclideanHalfSpace 1 × Circle → V} {G : ℝ × ℝ → V} {u v : V}
    (s : EuclideanHalfSpace 1) (θ : ℝ)
    (hK : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, V) K (s, Circle.exp θ))
    (hKG : ∀ q : EuclideanHalfSpace 1 × ℝ, K (q.1, Circle.exp q.2) = G (halfLineCoord q.1, q.2))
    (hG : HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) (halfLineCoord s, θ)) :
    mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, V) K (s, Circle.exp θ)
        (cylinderFrame (s, Circle.exp θ) 0) = u ∧
      mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, V) K (s, Circle.exp θ)
        (cylinderFrame (s, Circle.exp θ) 1) = v := by
  have hΦ : HasMFDerivAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 1))
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) Circle.exp) (s, θ)
      ((mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) s).prodMap
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ)) :=
    HasMFDerivAt.prodMap (p := (s, θ)) (hasMFDerivAt_id s)
      (mdifferentiableAt_circleExp θ).hasMFDerivAt
  have hid : mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) s =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := mfderiv_id
  rw [hid] at hΦ
  have hcomp := HasMFDerivAt.comp (x := (s, θ)) (g := K)
    (f := Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) Circle.exp)
    hK.hasMFDerivAt hΦ
  have hfun : K ∘ Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) Circle.exp =
      fun q : EuclideanHalfSpace 1 × ℝ => G (halfLineCoord q.1, q.2) := funext hKG
  rw [hfun] at hcomp
  have hK' := hasMFDerivAt_comp_halfLineCoord_prod (F := G) ((s, θ) : EuclideanHalfSpace 1 × ℝ) hG
  have huniq := hasMFDerivAt_unique hcomp hK'
  have key : ∀ (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ),
      mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, V) K (s, Circle.exp θ)
        ((x, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ y) :
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = x 0 • u + y • v := by
    intro x y
    exact DFunLike.congr_fun huniq ((x, y) : EuclideanSpace ℝ (Fin 1) × ℝ)
  constructor
  · have h := key ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0) 0
    have e1 : cylinderFrame (s, Circle.exp θ) 0 =
        (((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0,
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ 0) :
            EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      (cylinderFrame_zero _).trans (congrArg (Prod.mk _)
        (map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ)).symm)
    have h2 : ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0) 0 • u + (0 : ℝ) • v = u := by
      simp
    exact (congrArg _ e1).trans (h.trans h2)
  · have h := key 0 1
    have e0 : (Surface.circleTangent (Circle.exp θ) : EuclideanSpace ℝ (Fin 1)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ (1 : ℝ) :=
      (Surface.circleTangent_exp θ).trans (one_smul ℝ _)
    have e1 : cylinderFrame (s, Circle.exp θ) 1 =
        (((0 : EuclideanSpace ℝ (Fin 1)), mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ (1 : ℝ)) :
            EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      (cylinderFrame_one _).trans (congrArg (Prod.mk (0 : EuclideanSpace ℝ (Fin 1))) e0)
    have h2 : (0 : EuclideanSpace ℝ (Fin 1)) 0 • u + (1 : ℝ) • v = v := by
      simp
    exact (congrArg _ e1).trans (h.trans h2)

/-- The determinant of two complex numbers with respect to the basis `(1, I)` of the complex
plane is the imaginary part of `conj z₀ * z₁`. -/
theorem basisOneI_det (f : Fin 2 → ℂ) :
    Complex.basisOneI.det f = ((starRingEnd ℂ) (f 0) * f 1).im := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, Complex.coe_basisOneI_repr]
  ring

/-- The orientation of the complex plane at every point is that of the basis `(1, I)`. -/
theorem planeOrientation_toFun (z : ℂ) :
    planeOrientation.toFun z =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation :=
  (Basis.orientation_reindex Complex.basisOneI
    (finCongr Complex.finrank_real_complex.symm)).symm

/-- A map `K` of the half-infinite cylinder `[0, ∞) × S¹` into the complex plane preserves the
orientation at a point where its partial derivatives `u`, in the direction of the half line, and
`v`, in the counterclockwise direction of the circle, form a positive basis of the plane:
`im (conj u * v) > 0`.  The map is given in angular coordinates:
`K (s, exp (i θ)) = G (t, θ)` with `t` the coordinate of `s`. -/
theorem preservesAt_of_im_pos {K : EuclideanHalfSpace 1 × Circle → ℂ} {G : ℝ × ℝ → ℂ} {u v : ℂ}
    (s : EuclideanHalfSpace 1) (θ : ℝ)
    (hK : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) K (s, Circle.exp θ))
    (hKG : ∀ q : EuclideanHalfSpace 1 × ℝ, K (q.1, Circle.exp q.2) = G (halfLineCoord q.1, q.2))
    (hG : HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) (halfLineCoord s, θ))
    (h : 0 < ((starRingEnd ℂ) u * v).im) :
    (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt planeOrientation K
      (s, Circle.exp θ) := by
  obtain ⟨h0, h1⟩ := mfderiv_cylinderFrame s θ hK hKG hG
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_cylinder
    Complex.finrank_real_complex (cylinderFrame _) Complex.basisOneI
    (halfLine_prod_circleOrientation_toFun _) (planeOrientation_toFun _) ?_
  have hd : Complex.basisOneI.det (fun i =>
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) K (s, Circle.exp θ)
        (cylinderFrame (s, Circle.exp θ) i) : ℂ)) = ((starRingEnd ℂ) u * v).im :=
    (basisOneI_det _).trans (congrArg₂ (fun x y : ℂ => ((starRingEnd ℂ) x * y).im) h0 h1)
  exact lt_of_lt_of_eq h hd.symm

/-- A map `K` of the half-infinite cylinder `[0, ∞) × S¹` into the complex plane reverses the
orientation at a point where its partial derivatives `u`, in the direction of the half line, and
`v`, in the counterclockwise direction of the circle, form a negative basis of the plane:
`im (conj u * v) < 0`. -/
theorem preservesAt_neg_of_im_neg {K : EuclideanHalfSpace 1 × Circle → ℂ} {G : ℝ × ℝ → ℂ}
    {u v : ℂ} (s : EuclideanHalfSpace 1) (θ : ℝ)
    (hK : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) K (s, Circle.exp θ))
    (hKG : ∀ q : EuclideanHalfSpace 1 × ℝ, K (q.1, Circle.exp q.2) = G (halfLineCoord q.1, q.2))
    (hG : HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) (halfLineCoord s, θ))
    (h : ((starRingEnd ℂ) u * v).im < 0) :
    (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt (-planeOrientation) K
      (s, Circle.exp θ) := by
  obtain ⟨h0, h1⟩ := mfderiv_cylinderFrame s θ hK hKG hG
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg finrank_cylinder
    Complex.finrank_real_complex (cylinderFrame _) Complex.basisOneI
    (halfLine_prod_circleOrientation_toFun _) (planeOrientation_toFun _) ?_
  have hd : Complex.basisOneI.det (fun i =>
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) K (s, Circle.exp θ)
        (cylinderFrame (s, Circle.exp θ) i) : ℂ)) = ((starRingEnd ℂ) u * v).im :=
    (basisOneI_det _).trans (congrArg₂ (fun x y : ℂ => ((starRingEnd ℂ) x * y).im) h0 h1)
  exact lt_of_eq_of_lt hd h

/-- The polar collar of a round circle, on the half-infinite cylinder, is smooth. -/
theorem contMDiff_polar_halfLineCoord (a : ℂ) (r : ℝ) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : EuclideanHalfSpace 1 × Circle => polar a r (halfLineCoord p.1, p.2)) :=
  (contMDiff_polar a r).comp
    ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The reflected polar collar of a round circle, on the half-infinite cylinder, is smooth. -/
theorem contMDiff_polar_neg_halfLineCoord (a : ℂ) (r : ℝ) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : EuclideanHalfSpace 1 × Circle => polar a r (-halfLineCoord p.1, p.2)) :=
  (contMDiff_polar a r).comp
    (((contDiff_neg.contMDiff.comp contMDiff_halfLineCoord).comp contMDiff_fst).prodMk
      contMDiff_snd)

/-- The polar collar `(s, w) ↦ a + r κ(t) w` of the circle of radius `r` about `a`, `t ≥ 0` the
coordinate of `s`, preserves the orientation from the half-infinite cylinder `[0, ∞) × S¹`, half
line first and circle counterclockwise, to the complex plane: it parametrises the outside of the
circle, radius increasing. -/
theorem preservesAt_polar (a : ℂ) {r : ℝ} (hr : 0 < r) (p : EuclideanHalfSpace 1 × Circle) :
    (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt planeOrientation
      (fun p : EuclideanHalfSpace 1 × Circle => polar a r (halfLineCoord p.1, p.2)) p := by
  obtain ⟨s, w⟩ := p
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  refine preservesAt_of_im_pos (G := polarExp a r) s θ
    ((contMDiff_polar_halfLineCoord a r).mdifferentiableAt (by simp)) (fun q => rfl)
    (hasFDerivAt_polarExp a r (halfLineCoord s) θ) ?_
  rw [im_conj_radial_mul_tangential]
  have h1 := deriv_kappa_pos (halfLineCoord s)
  have h2 := kappa_pos (halfLineCoord s)
  positivity

/-- The reflected polar collar `(s, w) ↦ a + r κ(-t) w` of the circle of radius `r` about `a`,
`t ≥ 0` the coordinate of `s`, reverses the orientation from the half-infinite cylinder
`[0, ∞) × S¹`, half line first and circle counterclockwise, to the complex plane: it
parametrises the inside of the circle, radius decreasing. -/
theorem preservesAt_neg_polar (a : ℂ) {r : ℝ} (hr : 0 < r) (p : EuclideanHalfSpace 1 × Circle) :
    (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt (-planeOrientation)
      (fun p : EuclideanHalfSpace 1 × Circle => polar a r (-halfLineCoord p.1, p.2)) p := by
  obtain ⟨s, w⟩ := p
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  set t := halfLineCoord s with ht
  have hneg : HasFDerivAt (fun q : ℝ × ℝ => (-q.1, q.2))
      ((-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, θ) :=
    (hasFDerivAt_fst.neg).prodMk hasFDerivAt_snd
  have hG : HasFDerivAt (fun q : ℝ × ℝ => polarExp a r (-q.1, q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (-((((r * (1 / (1 + (-t) ^ 2) / Real.pi) : ℝ) : ℂ)) * Complex.exp (θ * Complex.I))) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (((r * kappa (-t) : ℝ) : ℂ) * Complex.I * Complex.exp (θ * Complex.I))) (t, θ) := by
    have h := HasFDerivAt.comp (g := polarExp a r) (t, θ) (hasFDerivAt_polarExp a r (-t) θ) hneg
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    simp
  refine preservesAt_neg_of_im_neg (G := fun q : ℝ × ℝ => polarExp a r (-q.1, q.2)) s θ
    ((contMDiff_polar_neg_halfLineCoord a r).mdifferentiableAt (by simp)) (fun q => rfl) hG ?_
  rw [map_neg, neg_mul, Complex.neg_im, im_conj_radial_mul_tangential]
  have h1 := deriv_kappa_pos (-t)
  have h2 := kappa_pos (-t)
  have h3 : 0 < r * (1 / (1 + (-t) ^ 2) / Real.pi) * (r * kappa (-t)) := by positivity
  linarith

end PlanarDomain
