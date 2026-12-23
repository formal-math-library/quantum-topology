/-
A small sphere inside the closed ball, with a product neighbourhood.
-/
import Canon.Manifold.ModelChangeEuclidean
import Canon.Sutured.Models.BallLevels
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A small sphere inside the ball

The sphere of radius `1/4` about the point `(0, 0, 1/2)` is a closed surface in the interior of the
closed 3-ball.  It is charted here over the half-plane, as the surfaces with boundary are, and has
the product neighbourhood that changes the radius.

## Main definitions

* `FurtherNotions.InnerSphere.Sphere`: the unit sphere of space, charted over the half-plane.
* `FurtherNotions.InnerSphere.tube`: the product neighbourhood of the small sphere.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold Sutured.Test

noncomputable section

namespace FurtherNotions.InnerSphere

/-- The unit sphere of space, charted over the half-plane: a closed surface. -/
abbrev Sphere : Type :=
  OverHalfSpace 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The unit sphere, as a diffeomorphism onto the sphere charted over the half-plane. -/
def ofUnit : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ Sphere :=
  OverHalfSpace.diffeomorph 2 _ ∞

/-- The unit vector that a point of the sphere is. -/
def direction (x : Sphere) : EuclideanSpace ℝ (Fin 3) := (ofUnit.symm x).val

/-- The direction of a point of the sphere is a unit vector. -/
theorem norm_direction (x : Sphere) : ‖direction x‖ = 1 :=
  norm_eq_of_mem_sphere _

/-- The direction is a smooth map from the sphere to space. -/
theorem contMDiff_direction : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ direction := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (contMDiff_coe_sphere (n := 2) (E := EuclideanSpace ℝ (Fin 3))).comp ofUnit.symm.contMDiff

/-- The derivative of the direction is injective. -/
theorem injective_mfderiv_direction (x : Sphere) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) direction x) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := mfderiv_comp x
    ((contMDiff_coe_sphere (m := ∞) (n := 2) (E := EuclideanSpace ℝ (Fin 3))
      (ofUnit.symm x)).mdifferentiableAt (by simp))
    (ofUnit.symm.contMDiff.mdifferentiableAt (by simp))
  rw [show direction = Subtype.val ∘ ofUnit.symm from rfl, h]
  exact (show Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val
    (ofUnit.symm x)) from injective_mvfderiv_subtypeVal_sphere (n := 2) (ofUnit.symm x)).comp
    (ofUnit.symm.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The centre of the small sphere. -/
def centre : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 / 2)

/-- The centre has distance `1/2` from the origin. -/
theorem norm_centre : ‖centre‖ = 1 / 2 := by simp [centre]

/-- The radius at the time `s`. -/
def radius (s : ℝ) : ℝ := 1 / 4 + meridianWidth s / 2

/-- The radius is positive at all times. -/
theorem radius_pos (s : ℝ) : 0 < radius s := by
  have := (abs_lt.1 (abs_meridianWidth_lt s)).1
  rw [radius]; linarith

/-- The radius is less than `3/8` at all times. -/
theorem radius_lt (s : ℝ) : radius s < 3 / 8 := by
  have := (abs_lt.1 (abs_meridianWidth_lt s)).2
  rw [radius]; linarith

/-- The radius times a direction has the radius as its length. -/
theorem norm_radius_smul (p : Sphere × ℝ) : ‖radius p.2 • direction p.1‖ = radius p.2 := by
  rw [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg (radius_pos _).le]

/-- The points at distance the radius from the centre lie in the open unit ball. -/
theorem norm_centre_add_lt (p : Sphere × ℝ) : ‖centre + radius p.2 • direction p.1‖ < 1 := by
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_centre, norm_radius_smul]
  linarith [radius_lt p.2]

/-- The product neighbourhood of the small sphere in the ball. -/
def tube (p : Sphere × ℝ) : ClosedBall 3 :=
  ClosedBall.mk (centre + radius p.2 • direction p.1) (norm_centre_add_lt p).le

/-- The neighbourhood sends a direction and a time to the centre plus the radius times the
direction. -/
theorem val_tube (p : Sphere × ℝ) : (tube p).val = centre + radius p.2 • direction p.1 := rfl

/-- The distance of a point of the neighbourhood from the centre is the radius at its time. -/
theorem norm_tube_sub (p : Sphere × ℝ) : ‖(tube p).val - centre‖ = radius p.2 := by
  rw [val_tube, add_sub_cancel_left, norm_radius_smul]

/-- The neighbourhood does not meet the boundary of the ball. -/
theorem tube_notMem_boundary (p : Sphere × ℝ) : tube p ∉ (𝓡∂ 3).boundary (ClosedBall 3) := by
  rw [ClosedBall.boundary_eq]
  exact (norm_centre_add_lt p).ne

/-- The neighbourhood of the small sphere lies above the height `1/8`. -/
theorem lt_tube_two (p : Sphere × ℝ) : 1 / 8 < (tube p).val 2 := by
  have h := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le
    (PiLp.norm_apply_le (p := 2) ((tube p).val - centre) 2))).1
  rw [norm_tube_sub] at h
  have hc : ((tube p).val - centre) 2 = (tube p).val 2 - 1 / 2 := by simp [centre]
  rw [hc] at h
  linarith [radius_lt p.2]

/-- The neighbourhood is smooth. -/
theorem contMDiff_tube : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ tube :=
  ClosedBall.contMDiff_mk (m := ⊤) (contMDiff_const.add
    (((contDiff_const.add (contDiff_meridianWidth.div_const 2)).comp_contMDiff contMDiff_snd).smul
      (contMDiff_direction.comp contMDiff_fst))) _

/-- The layer of the ball that the neighbourhood fills. -/
def layer : Set (ClosedBall 3) := {q | (2 * (‖q.val - centre‖ - 1 / 4)) ^ 2 < 1 / 16}

/-- The layer is open. -/
theorem isOpen_layer : IsOpen layer :=
  isOpen_lt ((continuous_const.mul ((ClosedBall.continuous_val.sub continuous_const).norm.sub
    continuous_const)).pow 2) continuous_const

/-- The points of the layer are different from the centre. -/
theorem norm_pos_of_mem_layer {q : ClosedBall 3} (hq : q ∈ layer) : 0 < ‖q.val - centre‖ := by
  have h : (2 * (‖q.val - centre‖ - 1 / 4)) ^ 2 < 1 / 16 := hq
  nlinarith [norm_nonneg (q.val - centre)]

/-- Twice the difference of the radius from `1/4` is the width at the time. -/
theorem two_mul_radius_sub (s : ℝ) : 2 * (radius s - 1 / 4) = meridianWidth s := by
  rw [radius]; ring

/-- The neighbourhood lies in the layer. -/
theorem tube_mem_layer (p : Sphere × ℝ) : tube p ∈ layer := by
  show (2 * (‖(tube p).val - centre‖ - 1 / 4)) ^ 2 < 1 / 16
  rw [norm_tube_sub, two_mul_radius_sub]
  exact sq_meridianWidth_lt _

/-- The unit vector and the time of a point of the layer. -/
def back (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (‖v - centre‖⁻¹ • (v - centre), meridianTime (2 * (‖v - centre‖ - 1 / 4)))

/-- The direction and the time of a point of the neighbourhood are those that it comes from. -/
theorem back_tube (p : Sphere × ℝ) : back (tube p).val = (direction p.1, p.2) := by
  rw [back, norm_tube_sub, two_mul_radius_sub, meridianTime_meridianWidth, val_tube,
    add_sub_cancel_left, inv_smul_smul₀ (radius_pos _).ne']

/-- The direction and the time are smooth functions on the layer. -/
theorem contDiffAt_back {q : ClosedBall 3} (hq : q ∈ layer) : ContDiffAt ℝ ∞ back q.val := by
  have h0 := norm_pos_of_mem_layer hq
  have hs : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v - centre) q.val :=
    contDiffAt_id.sub contDiffAt_const
  have hn : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => ‖v - centre‖) q.val :=
    hs.norm ℝ (norm_pos_iff.1 h0)
  exact ((hn.inv h0.ne').smul hs).prodMk
    (ContDiffAt.comp (g := meridianTime) _ (contDiffAt_meridianTime hq)
      (contDiffAt_const.mul (hn.sub contDiffAt_const)))

/-- The neighbourhood, as a homeomorphism onto the layer. -/
def homeomorphLayer : Sphere × ℝ ≃ₜ layer where
  toFun p := ⟨tube p, tube_mem_layer p⟩
  invFun q := (ofUnit ⟨(back q.1.val).1, by
    rw [mem_sphere_zero_iff_norm, back, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos_of_mem_layer q.2).ne']⟩, (back q.1.val).2)
  left_inv p := by
    refine Prod.ext (ofUnit.symm.injective (Subtype.ext ?_))
      (show (back (tube p).val).2 = p.2 from congrArg Prod.snd (back_tube p))
    show (ofUnit.symm (ofUnit _)).val = direction p.1
    rw [ofUnit.symm_apply_apply]
    exact congrArg Prod.fst (back_tube p)
  right_inv q := by
    refine Subtype.ext (ClosedBall.ext ?_)
    rw [val_tube, direction, ofUnit.symm_apply_apply]
    show centre + radius (meridianTime (2 * (‖q.1.val - centre‖ - 1 / 4))) •
      (‖q.1.val - centre‖⁻¹ • (q.1.val - centre)) = q.1.val
    rw [radius, meridianWidth_meridianTime q.2, mul_div_cancel_left₀ _ two_ne_zero, add_sub_cancel,
      smul_inv_smul₀ (norm_pos_of_mem_layer q.2).ne', add_sub_cancel]
  continuous_toFun := contMDiff_tube.continuous.subtype_mk tube_mem_layer
  continuous_invFun := by
    have hb : Continuous fun q : layer => back q.1.val := continuous_iff_continuousAt.2 fun q =>
      (contDiffAt_back q.2).continuousAt.comp (f := fun q : layer => q.1.val)
        (ClosedBall.continuous_val.comp continuous_subtype_val).continuousAt
    exact (ofUnit.continuous.comp (hb.fst.subtype_mk _)).prodMk hb.snd

/-- The neighbourhood is an open embedding. -/
theorem isOpenEmbedding_tube : Topology.IsOpenEmbedding tube :=
  isOpen_layer.isOpenEmbedding_subtypeVal.comp homeomorphLayer.isOpenEmbedding

/-- The derivative of the neighbourhood is bijective. -/
theorem bijective_mfderiv_tube (p : Sphere × ℝ) :
    Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) tube p) := by
  set L := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) tube p
  have hs : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) tube p :=
    (contMDiff_tube p).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
      (fun q => back q.val) (tube p) :=
    ((contDiffAt_back (tube_mem_layer p)).comp_contMDiffAt
      (ClosedBall.contMDiff_val (tube p))).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun q => (back q.val).1) (tube p) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).differentiableAt.comp_mdifferentiableAt
      hg
  have h2 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (back q.val).2) (tube p) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).differentiableAt.comp_mdifferentiableAt
      hg
  have e1 := mfderiv_comp p h1 hs
  have e2 := mfderiv_comp p h2 hs
  rw [show (fun q : ClosedBall 3 => (back q.val).1) ∘ tube = direction ∘ Prod.fst from
    funext fun q => congrArg Prod.fst (back_tube q),
    mfderiv_comp p ((contMDiff_direction p.1).mdifferentiableAt (by simp)) mdifferentiableAt_fst,
    mfderiv_fst] at e1
  rw [show (fun q : ClosedBall 3 => (back q.val).2) ∘ tube = Prod.snd from
    funext fun q => congrArg Prod.snd (back_tube q), mfderiv_snd] at e2
  have hinj : Function.Injective L := by
    intro a a' h
    refine Prod.ext (injective_mfderiv_direction p.1 ?_) ?_
    · exact (congrArg (fun T => T a) e1).trans ((congrArg
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun q => (back q.val).1) (tube p)) h).trans
        (congrArg (fun T => T a') e1).symm)
    · exact (congrArg (fun T => T a) e2).trans ((congrArg
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (back q.val).2) (tube p)) h).trans
        (congrArg (fun T => T a') e2).symm)
  refine ⟨hinj, ?_⟩
  let L' : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := L.toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L') (by simp)).1 hinj

end FurtherNotions.InnerSphere
