import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.PeripheralPair
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.Tube
import Canon.Other.Proofs.Lemmas.Manifold.StandardTubeSmooth
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Reparametrisation

/-!
# The tube about the model of `T(2, 2n + 1)` is a smooth Seifert-framed tube

In coordinates the tube is the standard tube after `modelCoordinates`, whose differential is
bijective as it has a differentiable left inverse, and of positive determinant as it is so at
the origin.

## Main results

* `Canon.TwoStrandTorusKnot.isOrientedTube_modelTubeMap`
* `Canon.TwoStrandTorusKnot.isSeifertFramedTube_modelTubeMap`
-/

noncomputable section

open Filter Topology Module Set
open scoped Manifold ContDiff

namespace Canon.TwoStrandTorusKnot

variable (n : ℕ)

/-- The scale of the tube at the point `v`. -/
private abbrev scale (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / 8 * (√(1 + v 1 ^ 2 + v 2 ^ 2))⁻¹

/-- The coordinate map of the model tube is smooth. -/
theorem contDiff_modelCoordinates : ContDiff ℝ ∞ (modelCoordinates n) := by
  have h : ∀ i, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
    contDiff_piLp_apply (p := 2)
  have he : ContDiff ℝ ∞ scale :=
    contDiff_const.mul ((((contDiff_const.add ((h 1).pow 2)).add ((h 2).pow 2)).sqrt
      fun v => by positivity).inv fun v => Real.sqrt_ne_zero'.2 (by positivity))
  have hk : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => (2 * n + 1 : ℝ) * v 0 :=
    contDiff_const.mul (h 0)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [modelCoordinates]
  · exact contDiff_const.mul (h 0)
  · exact (contDiff_const.mul hk.cos).add (he.mul ((hk.sin.mul (h 1)).sub (hk.cos.mul (h 2))))
  · exact (contDiff_const.mul hk.sin).add (he.mul ((hk.cos.mul (h 1)).add (hk.sin.mul (h 2))))

/-- The coordinate map of the model tube has bijective differential. -/
theorem bijective_fderiv_modelCoordinates (v : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (fderiv ℝ (modelCoordinates n) v) := by
  let a : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => w 1 - radius * Real.cos ((2 * n + 1 : ℝ) / 2 * w 0)
  let b : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => w 2 - radius * Real.sin ((2 * n + 1 : ℝ) / 2 * w 0)
  let S : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => (√(1 / 64 - a w ^ 2 - b w ^ 2))⁻¹
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w =>
    !₂[w 0 / 2, (Real.sin ((2 * n + 1 : ℝ) / 2 * w 0) * a w + Real.cos ((2 * n + 1 : ℝ) / 2 * w 0) * b w) * S w,
      (Real.sin ((2 * n + 1 : ℝ) / 2 * w 0) * b w - Real.cos ((2 * n + 1 : ℝ) / 2 * w 0) * a w) * S w]
  have hk : ∀ x : ℝ, (2 * n + 1 : ℝ) / 2 * (2 * x) = (2 * n + 1 : ℝ) * x := fun x => by ring
  have hab : ∀ u, 1 / 64 - a (modelCoordinates n u) ^ 2 - b (modelCoordinates n u) ^ 2 =
      scale u ^ 2 := fun u => by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + u 1 ^ 2 + u 2 ^ 2 by positivity)
    have hne : √(1 + u 1 ^ 2 + u 2 ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
    simp only [a, b, scale, modelCoordinates]
    simp [hk, mul_pow, inv_pow]
    have hcs := Real.sin_sq_add_cos_sq ((2 * n + 1 : ℝ) * u 0)
    field_simp
    linear_combination 64 * hsq - 64 * (u 1 ^ 2 + u 2 ^ 2) * hcs
  have hleft : ∀ u, g (modelCoordinates n u) = u := fun u => by
    have he : 0 < scale u := by unfold scale; positivity
    have hS : S (modelCoordinates n u) = (scale u)⁻¹ := by
      simp only [S, hab, Real.sqrt_sq he.le]
    have hcs := Real.sin_sq_add_cos_sq ((2 * n + 1 : ℝ) * u 0)
    ext i
    fin_cases i <;> simp only [g, hS] <;> simp [a, b, modelCoordinates, hk]
    · have : 0 < √(1 + u 1 ^ 2 + u 2 ^ 2) := Real.sqrt_pos.2 (by positivity)
      field_simp
      linear_combination u 1 * hcs
    · have : 0 < √(1 + u 1 ^ 2 + u 2 ^ 2) := Real.sqrt_pos.2 (by positivity)
      field_simp
      linear_combination u 2 * hcs
  have hd : DifferentiableAt ℝ g (modelCoordinates n v) := by
    have hpos : 0 < 1 / 64 - a (modelCoordinates n v) ^ 2 - b (modelCoordinates n v) ^ 2 := by
      rw [hab]; unfold scale; positivity
    have hi : ∀ i, DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) => w i)
        (modelCoordinates n v) := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    have hh := (hi 0).const_mul ((2 * n + 1 : ℝ) / 2)
    have ha : DifferentiableAt ℝ a (modelCoordinates n v) := (hi 1).sub (hh.cos.const_mul _)
    have hb : DifferentiableAt ℝ b (modelCoordinates n v) := (hi 2).sub (hh.sin.const_mul _)
    have hS : DifferentiableAt ℝ S (modelCoordinates n v) :=
      ((((ha.pow 2).const_sub _).sub (hb.pow 2)).sqrt hpos.ne').inv (Real.sqrt_ne_zero'.2 hpos)
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [g]
    · simp only [div_eq_mul_inv]
      exact (hi 0).mul_const _
    · exact ((hh.sin.mul ha).add (hh.cos.mul hb)).mul hS
    · exact ((hh.sin.mul hb).sub (hh.cos.mul ha)).mul hS
  exact bijective_fderiv_of_eventually_leftInverse
    ((contDiff_modelCoordinates n).differentiable (by simp) v) hd (.of_forall hleft)

/-- The coordinate map of the model tube has positive determinant. -/
theorem det_fderiv_modelCoordinates_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (modelCoordinates n) v).det := by
  have hc : Continuous fun w => (fderiv ℝ (modelCoordinates n) w).det :=
    ContinuousLinearMap.continuous_det.comp
      ((contDiff_modelCoordinates n).continuous_fderiv (by simp))
  have hne : ∀ w, (fderiv ℝ (modelCoordinates n) w).det ≠ 0 := fun w h => by
    obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (ne_of_gt (LinearMap.bot_lt_ker_of_det_eq_zero h))
    exact hx' ((bijective_fderiv_modelCoordinates n w).1
      ((LinearMap.mem_ker.1 hx).trans (map_zero _).symm))
  have h0 : 0 < (fderiv ℝ (modelCoordinates n) 0).det := by
    rw [(hasFDerivAt_modelCoordinates n).fderiv]
    exact det_modelDerivative_pos n
  by_contra hle
  obtain ⟨w, hw⟩ := intermediate_value_univ v 0 hc ⟨not_lt.1 hle, h0.le⟩
  exact hne w hw

/-- The model tube in coordinates. -/
theorem modelTubeMap_solidTorusCoord :
    modelTubeMap n ∘ solidTorusCoord = toSphereThree ∘ standardTubeChart ∘ modelCoordinates n :=
  funext fun v => by
    show modelTubeMap n (Circle.exp (v 0), ⟨v 1, v 2⟩) =
      toSphereThree (standardTubeChart (modelCoordinates n v))
    rw [← modelTubeMap_chart]
    exact (toSphereThree_ofSphereThree (standardTubeMap_ne_northPole _)).symm

/-- In coordinates the model tube preserves orientation. -/
theorem preservesOrientationAt_modelChart (v : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (standardTubeChart ∘ modelCoordinates n) v := by
  have h1 : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (modelCoordinates n) v := by
    unfold PreservesOrientationAt
    rw [differential, mfderiv_eq_fderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 (det_fderiv_modelCoordinates_pos n v)
  refine PreservesOrientationAt.comp ?_ h1
    (contDiff_standardTubeChart.contMDiff.mdifferentiableAt (by simp))
    ((contDiff_modelCoordinates n).contMDiff.mdifferentiableAt (by simp))
  set w := modelCoordinates n v
  let L := (LinearEquiv.ofBijective (fderiv ℝ standardTubeChart w).toLinearMap
    (bijective_fderiv_standardTubeChart w)).toContinuousLinearEquiv
  have hd : HasFDerivAt standardTubeChart (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) w :=
    (contDiff_standardTubeChart.differentiable (by simp) w).hasFDerivAt
  unfold PreservesOrientationAt
  rw [show differential (𝓡 3) (𝓡 3) standardTubeChart w = _ from hd.hasMFDerivAt.mfderiv]
  exact (preservesOrientation_self_iff_det_pos _ _).2 ((isOrientationPreservingAt_iff_det_pos
    (L := L) hd (.of_forall fun _ => continuous_standardTubeChart.continuousAt)).1
      (isOrientationPreservingAt_standardTubeChart w))

/-- The open tube about the model knot is an oriented tube. -/
theorem isOrientedTube_modelTubeMap :
    IsOrientedTube (ManifoldOrientation.sphere 3) (knot n) (modelTubeMap n) where
  isOpenEmbedding := isOpenEmbedding_modelTubeMap n
  isLocalDiffeomorph p := by
    obtain ⟨v, rfl⟩ : ∃ v, solidTorusCoord v = p :=
      ⟨!₂[Complex.arg p.1, p.2.re, p.2.im],
        Prod.ext (by simp [solidTorusCoord, Circle.exp_arg]) (by simp [solidTorusCoord])⟩
    refine (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).of_comp_right ?_
    rw [modelTubeMap_solidTorusCoord]
    refine IsLocalDiffeomorphAt.comp _ _ ?_ (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
    obtain ⟨r, hr, hi⟩ := locally_injective_modelChart n v
    refine isLocalDiffeomorphAt_of_injOn Metric.isOpen_ball
      (contDiff_standardTubeChart.comp (contDiff_modelCoordinates n)).contMDiff.contMDiffOn hi
      (fun y _ => ?_) (Metric.mem_ball_self hr)
    rw [mfderiv_eq_fderiv, fderiv_comp y (contDiff_standardTubeChart.differentiable (by simp) _)
      ((contDiff_modelCoordinates n).differentiable (by simp) y)]
    exact (bijective_fderiv_standardTubeChart _).comp (bijective_fderiv_modelCoordinates n y)
  range_core := by
    rw [← tubeCore_modelTube n]
    exact congrArg range (funext fun z => by simp [modelTube, SolidTorus.core])
  orientation v := by
    refine ⟨finrank_euclideanSpace_fin, ?_⟩
    have h := (preservesOrientationAt_toSphereThree _).comp (preservesOrientationAt_modelChart n v)
      ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
      ((contDiff_standardTubeChart.comp (contDiff_modelCoordinates n)).differentiable
        (by simp) v).mdifferentiableAt
    rw [modelTubeMap_solidTorusCoord, show modelTubeMap n (solidTorusCoord v) =
      (toSphereThree ∘ standardTubeChart ∘ modelCoordinates n) v from
        congrFun (modelTubeMap_solidTorusCoord n) v]
    exact isPositiveFrame_differential_single h

/-- The open tube about the model knot is Seifert framed. -/
theorem isSeifertFramedTube_modelTubeMap :
    IsSeifertFramedTube (ManifoldOrientation.sphere 3) (knot n) (modelTubeMap n) := by
  refine ⟨isOrientedTube_modelTubeMap n, ?_⟩
  have key : ∀ {A B : Set SphereThree} (f : C(Circle, ↥A)) (g : C(Circle, ↥B)), A = B →
      (∀ z, (f z : SphereThree) = g z) → IsNullHomologousCurve f → IsNullHomologousCurve g := by
    rintro A _ f g rfl e hf
    rwa [show g = f from ContinuousMap.ext fun z => Subtype.ext (e z).symm]
  obtain ⟨hτ, h⟩ := isSeifertFramed_modelTube n
  exact key hτ.longitudeLoop _ (congrArg compl (tubeCore_modelTube n))
    (fun z => by
      show modelTube n (SolidTorus.boundaryMap (z, 1)) = modelTubeMap n (z, 1)
      simp [modelTube, SolidTorus.boundaryMap]) h

end Canon.TwoStrandTorusKnot

end
