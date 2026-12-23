/-
Coordinates of the trefoil and the axes of its Seifert fibration.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Piece
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SurgeryDrilling
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The coordinates of the trefoil

The matrix `(1 2; 1 3)` on the tori of the sphere less the unknot and its axis carries the circle
over `1` of the pair of pants times the circle onto the trefoil `{(a ^ 2, a ^ 3) / √2}`, and the
fibres onto the orbits of `(a ^ 2, a ^ 3)`.  The small solid torus about the circle over `1` so
gives a tube of the trefoil, which preserves orientation.

## Main definitions

* `SeibergWitten.TorsionSide.Trefoil.twist`: the diffeomorphism of the cylinder.
* `SeibergWitten.TorsionSide.Trefoil.place`: the coordinates in the sphere.
* `SeibergWitten.TorsionSide.Trefoil.tube`: the tube of the trefoil.

## Main results

* `SeibergWitten.TorsionSide.Trefoil.preserves_twist`: orientation.
* `SeibergWitten.TorsionSide.Trefoil.preservesOrientation_tube`: orientation of the tube.
-/

open scoped Manifold ContDiff
open Set Knot Knot.SphereTube

noncomputable section

namespace SeibergWitten.TorsionSide.Trefoil

open Unknot (S3 exchange linePoint cylinder cylinderCoordinates)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The matrix `(1 2; 1 3)` on the torus. -/
def slope : TorusDiffeomorph :=
  slopeDiffeomorph 3 2 1 1 (by norm_num)

theorem slope_apply (a b : Circle) : slope (a, b) = (a * b ^ 2, a * b ^ 3) := by
  show (a ^ (1 : ℤ) * b ^ (2 : ℤ), a ^ (1 : ℤ) * b ^ (3 : ℤ)) = _
  rw [zpow_one, zpow_ofNat, zpow_ofNat]

/-- The diffeomorphism of the cylinder by the matrix. -/
def twist : Diffeomorph (𝓡 3) (𝓡 3) cylinder.carrier cylinder.carrier ∞ :=
  cylinderCoordinates.coord.symm.trans
    ((slope.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans cylinderCoordinates.coord)

theorem twist_coord (p : Torus × ℝ) :
    twist (cylinderCoordinates.coord p) = cylinderCoordinates.coord (slope p.1, p.2) :=
  congrArg (fun r : Torus × ℝ => cylinderCoordinates.coord (slope r.1, r.2))
    (cylinderCoordinates.coord.symm_apply_apply p)

/-- **The twist preserves orientation**: the matrix has determinant one. -/
theorem preserves_twist : cylinder.orientation.Preserves cylinder.orientation twist := by
  set oT := Surface.torusOrientation.prod
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) (Module.finBasis ℝ ℝ).orientation)
  have hmid : oT.Preserves oT (slope.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)) := by
    refine Manifold.Orientation.Preserves.prodMap (f := ⇑slope) (g := id) ?_
      (fun x => Manifold.Orientation.preservesAt_id _ x)
      (slope.contMDiff.mdifferentiable (by simp)) mdifferentiable_id
    rw [show ⇑slope = Torus.linMap 1 2 1 3 from rfl]
    exact Surface.preserves_torusOrientation_linMap (by norm_num)
  have : ConnectedSpace (Torus × ℝ) := inferInstance
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg oT cylinder.orientation
    (n := ∞) (by simp) isPreconnected_univ (f := ⇑cylinderCoordinates.coord)
    (fun x _ => cylinderCoordinates.coord.isLocalDiffeomorph x) with h | h
  · have hc : oT.Preserves cylinder.orientation cylinderCoordinates.coord :=
      fun x => h x (mem_univ x)
    exact hc.diffeomorph_symm.diffeomorph_trans (hmid.diffeomorph_trans hc)
  · have hc : oT.Preserves (-cylinder.orientation) cylinderCoordinates.coord :=
      fun x => h x (mem_univ x)
    exact Manifold.Orientation.preserves_neg_neg_iff.1
      (hc.diffeomorph_symm.diffeomorph_trans (hmid.diffeomorph_trans hc))

/-- The inclusion of the cylinder in the sphere. -/
def cylinderVal : C(cylinder.carrier, S3) :=
  ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩

theorem cylinderVal_coord (p : Torus × ℝ) :
    cylinderVal (cylinderCoordinates.coord p) = linePoint p :=
  rfl

theorem isLocalDiffeomorph_cylinderVal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ cylinderVal :=
  (Manifold.isLocalDiffeomorph_subtype_val Knot.unknot.toSphere.complement).comp'
    (Manifold.isLocalDiffeomorph_subtype_val Unknot.axisTubes.complement)

theorem preserves_cylinderVal :
    cylinder.orientation.Preserves (Manifold.sphereOrientation 3) cylinderVal :=
  ((Manifold.sphereOrientation 3).restrictOpens_preserves Knot.unknot.toSphere.complement).comp
    (Unknot.piece.orientation.restrictOpens_preserves Unknot.axisTubes.complement)
    ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞)
      Knot.unknot.toSphere.complement).contMDiff.mdifferentiable (by simp))
    ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞)
      Unknot.axisTubes.complement).contMDiff.mdifferentiable (by simp))

/-- The coordinates in the sphere. -/
def place : C(cylinder.carrier, S3) :=
  cylinderVal.comp ⟨twist, twist.continuous⟩

theorem place_coord (p : Torus × ℝ) :
    place (cylinderCoordinates.coord p) = linePoint (slope p.1, p.2) :=
  (congrArg cylinderVal (twist_coord p)).trans (cylinderVal_coord _)

theorem isLocalDiffeomorph_place : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ place :=
  isLocalDiffeomorph_cylinderVal.comp' twist.isLocalDiffeomorph

theorem injective_place : Function.Injective place :=
  (Subtype.val_injective.comp Subtype.val_injective).comp twist.injective

theorem preserves_place :
    cylinder.orientation.Preserves (Manifold.sphereOrientation 3) place :=
  preserves_cylinderVal.comp preserves_twist
    (isLocalDiffeomorph_cylinderVal.contMDiff.mdifferentiable (by simp))
    (twist.contMDiff.mdifferentiable (by simp))

/-! ### The tube -/

/-- The solid torus about the circle over `1`, by the angle. -/
def angleTube (x : ℝ × ℂ) : cylinder.carrier :=
  Pants.tube (Circle.exp x.1, x.2)

theorem isLocalDiffeomorph_angleTube :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ angleTube :=
  Pants.isLocalDiffeomorph_tube.comp' (Manifold.isLocalDiffeomorph_circleExp.prodMap'
    (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph)

/-- The point of the small solid torus in the sphere is in the standard tube, exchanged. -/
theorem cylinderVal_angleTube (x : ℝ × ℂ) :
    cylinderVal (angleTube x) =
      exchange (tubeMap 0 (x.1, (Pants.tubeModel (Circle.exp x.1, x.2)).2)) := by
  set z := (Pants.tubeModel (Circle.exp x.1, x.2)).2
  have hz : 0 < ‖z‖ := norm_pos_iff.2 (Pants.tubeModel_snd_ne_zero _)
  show linePoint ((Pants.direction z, Circle.exp x.1), Real.log ‖z‖) = _
  rw [← neg_neg (Real.log ‖z‖), ← Unknot.exchange_punctMap]
  refine congrArg exchange ((Knot.SphereTube.tube 0).apply_eq_iff.2 ⟨rfl, ?_, ?_⟩)
  · show Real.exp (- -Real.log ‖z‖) • (Pants.direction z : ℂ) = z
    rw [neg_neg, Real.exp_log hz, Pants.norm_smul_direction]
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x.1))
    exact ⟨m, by linarith⟩

/-- The trefoil, on the torus `|z| = |w|`. -/
theorem place_angleTube_zero (t : ℝ) :
    place (angleTube (t, 0)) = Knot.torusKnot 3 2 (by decide) 0 t := by
  have h1 : (Pants.tubeModel (Circle.exp t, 0)).2 = 1 :=
    (Pants.tubeModel_snd_eq_one_iff _).2 rfl
  have e : angleTube (t, 0) = cylinderCoordinates.coord (((1 : Circle), Circle.exp t), 0) := by
    show cylinderCoordinates.coord ((Pants.direction (Pants.tubeModel (Circle.exp t, 0)).2,
      Circle.exp t), Real.log ‖(Pants.tubeModel (Circle.exp t, 0)).2‖) = _
    rw [h1, Pants.direction_one, norm_one, Real.log_one]
  rw [e, place_coord, slope_apply, one_mul, one_mul, ← Circle.exp_natCast_mul,
    ← Circle.exp_natCast_mul]
  refine Subtype.ext ?_
  show _ = Knot.torusCurve 3 2 0 t
  have hs : (√(1 + Real.exp (-(0 : ℝ)) ^ 2))⁻¹ = 1 / √2 := by
    rw [neg_zero, Real.exp_zero]; norm_num
  have hz := Unknot.zCoord_punctMap (Circle.exp ((2 : ℕ) * t)) (Circle.exp ((3 : ℕ) * t)) 0
  have hw := Unknot.wCoord_punctMap (Circle.exp ((2 : ℕ) * t)) (Circle.exp ((3 : ℕ) * t)) 0
  rw [hs, Circle.coe_exp] at hz hw
  refine euclidean_four_ext_iff.2 ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg Complex.re hz
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    simpa [zCoord, Knot.torusCurve, Complex.exp_ofReal_mul_I_re, Int.gcd] using this
  · have := congrArg Complex.im hz
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
    simpa [zCoord, Knot.torusCurve, Complex.exp_ofReal_mul_I_im, Int.gcd] using this
  · have := congrArg Complex.re hw
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    simpa [wCoord, Knot.torusCurve, Complex.exp_ofReal_mul_I_re, Int.gcd] using this
  · have := congrArg Complex.im hw
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
    simpa [wCoord, Knot.torusCurve, Complex.exp_ofReal_mul_I_im, Int.gcd] using this

/-- **The tube of the trefoil.** -/
def tube : Tube (Knot.torusKnot 3 2 (by decide)) where
  toFun _ x := place (angleTube x)
  contMDiff' _ := (isLocalDiffeomorph_place.comp' isLocalDiffeomorph_angleTube).contMDiff
  periodic' _ t w := congrArg (fun a => place (Pants.tube (a, w))) (Circle.exp_add_two_pi t)
  mfderiv_injective' _ p := ((isLocalDiffeomorph_place.comp' isLocalDiffeomorph_angleTube p
    ).mfderivToContinuousLinearEquiv (by simp)).injective
  injective' i j s t w w' h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (((Pants.tubes).isOpenEmbedding_tube 0).injective
      (injective_place h))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨Subsingleton.elim _ _, h2, m, by linarith⟩
  core' i t := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact place_angleTube_zero t

theorem tube_apply (x : ℝ × ℂ) : tube 0 x = place (angleTube x) :=
  rfl

/-- The coordinates of the inclusion of the small solid torus. -/
private theorem frameDet_cylinderVal_angleTube :
    0 < Tube.frameDet (fun y => (cylinderVal (angleTube y) : EuclideanSpace ℝ (Fin 4)))
      ((0 : ℝ), (0 : ℂ)) := by
  set B := OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4)
  have hB : HasFDerivAt B ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
    have h : HasFDerivAt OpenPartialHomeomorph.univUnitBall (ContinuousLinearMap.id ℝ ℂ) 0 := by
      have hc : HasFDerivAt (fun w : ℂ => (√(1 + ‖w‖ ^ 2))⁻¹) _ 0 :=
        ((((contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt fun w : ℂ =>
          (by positivity : (1 + ‖w‖ ^ 2) ≠ 0)).inv
            fun w => (by positivity : √(1 + ‖w‖ ^ 2) ≠ 0)).differentiable
              (by simp : (∞ : WithTop ℕ∞) ≠ 0) 0).hasFDerivAt
      refine ((hc.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv ?_).congr_of_eventuallyEq ?_
      · exact ContinuousLinearMap.ext fun v => by simp
      · exact Filter.Eventually.of_forall fun w => OpenPartialHomeomorph.univUnitBall_apply w
    have hb : ⇑B = fun w => (1 / 4 : ℝ) • OpenPartialHomeomorph.univUnitBall w + 1 := by
      funext w
      simp [B, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall_apply,
        OpenPartialHomeomorph.unitBallBall, add_comm]
    rw [hb]
    exact (h.const_smul (1 / 4 : ℝ)).add_const 1
  let P : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    Manifold.swapPairs.toContinuousLinearEquiv.toContinuousLinearMap
  have hf : (fun y => (cylinderVal (angleTube y) : EuclideanSpace ℝ (Fin 4))) =
      fun y => P (tubeFun 0 (y.1, B y.2)) := funext fun y => by
    rw [cylinderVal_angleTube]
    rfl
  have hB0 : B 0 = 1 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hin : HasFDerivAt (fun y : ℝ × ℂ => (y.1, B y.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
      ((0 : ℝ), (0 : ℂ)) :=
    hasFDerivAt_fst.prodMk
      (HasFDerivAt.comp (f := (Prod.snd : ℝ × ℂ → ℂ)) ((0 : ℝ), (0 : ℂ)) hB hasFDerivAt_snd)
  have h0 : HasFDerivAt (tubeFun 0) (fderiv ℝ (tubeFun 0) ((0 : ℝ), (1 : ℂ)))
      ((fun y : ℝ × ℂ => (y.1, B y.2)) ((0 : ℝ), (0 : ℂ))) := by
    rw [show (fun y : ℝ × ℂ => (y.1, B y.2)) ((0 : ℝ), (0 : ℂ)) = ((0 : ℝ), (1 : ℂ)) from
      Prod.ext rfl hB0]
    exact ((contDiff_tubeFun 0).differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : ℝ × ℂ => P (tubeFun 0 (y.1, B y.2)))
      (P.comp ((fderiv ℝ (tubeFun 0) ((0 : ℝ), (1 : ℂ))).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))))
      ((0 : ℝ), (0 : ℂ)) :=
    HasFDerivAt.comp (g := ⇑P) (f := fun y : ℝ × ℂ => tubeFun 0 (y.1, B y.2))
      ((0 : ℝ), (0 : ℂ)) P.hasFDerivAt (HasFDerivAt.comp (g := tubeFun 0)
        (f := fun y : ℝ × ℂ => (y.1, B y.2)) ((0 : ℝ), (0 : ℂ)) h0 hin)
  rw [hf, Tube.frameDet, hcomp.fderiv]
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b =>
    (![tubeFun 0 ((0 : ℝ), (1 : ℂ)), fderiv ℝ (tubeFun 0) ((0 : ℝ), (1 : ℂ)) (1, 0),
      fderiv ℝ (tubeFun 0) ((0 : ℝ), (1 : ℂ)) (0, 1),
      fderiv ℝ (tubeFun 0) ((0 : ℝ), (1 : ℂ)) (0, Complex.I)] a) b
  have hM : 0 < M.det := by
    rw [det_tubeFun]
    exact pow_pos (inv_pos.2 (rho_pos _)) 4
  have hP : ∀ (v : EuclideanSpace ℝ (Fin 4)) (b : Fin 4), P v b = v (π b) := fun v b => by
    show Manifold.swapPairs v b = _
    rw [Manifold.swapPairs_apply]
    fin_cases b <;> rfl
  refine lt_of_lt_of_eq (mul_pos (show (0 : ℝ) < (Matrix.diagonal ![1, 1, 1 / 4, 1 / 4]).det by
    rw [Matrix.det_diagonal, Fin.prod_univ_four]; simp) hM) ?_
  rw [← Matrix.det_mul]
  have hperm : ((Matrix.diagonal ![1, 1, 1 / 4, 1 / 4] * M).submatrix id π).det =
      (Matrix.diagonal ![1, 1, 1 / 4, 1 / 4] * M).det := by
    rw [Matrix.det_permute', show Equiv.Perm.sign π = 1 by decide]
    simp
  rw [← hperm]
  congr 1
  ext a b
  rw [Matrix.submatrix_apply, id, Matrix.diagonal_mul]
  have hL : ∀ v : ℂ, fderiv ℝ (tubeFun 0) ((0 : ℝ), (1 : ℂ)) ((0 : ℝ), (1 / 4 : ℝ) • v) =
      (1 / 4 : ℝ) • fderiv ℝ (tubeFun 0) ((0 : ℝ), (1 : ℂ)) ((0 : ℝ), v) := fun v => by
    rw [← map_smul, Prod.smul_mk, smul_zero]
  fin_cases a
  · simp [M, hP, hB0]
  · simp [M, hP]
  · show _ = P (fderiv ℝ (tubeFun 0) ((0 : ℝ), (1 : ℂ)) ((0 : ℝ), (1 / 4 : ℝ) • (1 : ℂ))) b
    rw [hL, hP]
    simp [M]
  · show _ = P (fderiv ℝ (tubeFun 0) ((0 : ℝ), (1 : ℂ)) ((0 : ℝ), (1 / 4 : ℝ) • Complex.I)) b
    rw [hL, hP]
    simp [M]

/-- **The tube of the trefoil preserves orientation.** -/
theorem preservesOrientation_tube :
    tube.PreservesOrientation (Manifold.sphereOrientation 3) := by
  set w := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ angleTube := by
    have h := isLocalDiffeomorph_angleTube
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  have hdiff : ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) angleTube x := fun x =>
    (hloc x).mdifferentiableAt (by simp)
  have hval : w.PreservesAt (Manifold.sphereOrientation 3) (cylinderVal ∘ angleTube) 0 :=
    (Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff
      (((isLocalDiffeomorph_cylinderVal _).mdifferentiableAt (by simp)).comp 0 (hdiff 0))).2
      frameDet_cylinderVal_angleTube
  have hang : w.PreservesAt cylinder.orientation angleTube 0 := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg w cylinder.orientation
      (n := ∞) (by simp) isPreconnected_univ (fun x _ => hloc x) with h | h
    · exact h 0 (mem_univ _)
    · exact absurd ((Manifold.Orientation.preservesAt_neg_neg_iff.2
        (preserves_cylinderVal (angleTube 0))).comp (h 0 (mem_univ _))
          ((isLocalDiffeomorph_cylinderVal _).mdifferentiableAt (by simp)) (hdiff 0))
        hval.not_neg
  refine (Tube.preservesOrientation_iff_forall_exists tube _).2 fun i => ⟨0, ?_⟩
  exact (preserves_place (angleTube 0)).comp hang
    ((isLocalDiffeomorph_place _).mdifferentiableAt (by simp)) (hdiff 0)

end SeibergWitten.TorsionSide.Trefoil

end
