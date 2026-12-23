import Canon.Other.Proofs.Lemmas.Knot.Trefoil.TubeGroup
import Canon.Other.Proofs.Lemmas.Manifold.StandardTubeSmooth
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Reparametrisation

/-!
# The open tube about the trefoil is a smooth oriented Seifert-framed tube

In coordinates the tube is the standard tube after the two-strand shear, both local
diffeomorphisms preserving orientation, and its longitude is null-homologous.
-/

noncomputable section

open Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.KnotExample

/-- The scale of the tube at the point `v`. -/
private abbrev scale (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / 8 * (√(1 + v 1 ^ 2 + v 2 ^ 2))⁻¹

theorem contDiff_trefoilCoordinates : ContDiff ℝ ∞ trefoilCoordinates := by
  have h : ∀ i, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
    contDiff_piLp_apply (p := 2)
  have he : ContDiff ℝ ∞ scale :=
    contDiff_const.mul ((((contDiff_const.add ((h 1).pow 2)).add ((h 2).pow 2)).sqrt
      fun v => by positivity).inv fun v => Real.sqrt_ne_zero'.2 (by positivity))
  have h3 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => (3 : ℝ) * v 0 :=
    contDiff_const.mul (h 0)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [trefoilCoordinates]
  · exact contDiff_const.mul (h 0)
  · exact (contDiff_const.mul h3.cos).add (he.mul ((h3.cos.mul (h 1)).add (h3.sin.mul (h 2))))
  · exact (contDiff_const.mul h3.sin).add (he.mul ((h3.cos.mul (h 2)).sub (h3.sin.mul (h 1))))

theorem bijective_fderiv_trefoilCoordinates (v : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (fderiv ℝ trefoilCoordinates v) := by
  let a : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => w 1 - 3 / 4 * Real.cos (3 / 2 * w 0)
  let b : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => w 2 - 3 / 4 * Real.sin (3 / 2 * w 0)
  let S : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => (√(1 / 64 - a w ^ 2 - b w ^ 2))⁻¹
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w =>
    !₂[w 0 / 2, (Real.cos (3 / 2 * w 0) * a w - Real.sin (3 / 2 * w 0) * b w) * S w,
      (Real.sin (3 / 2 * w 0) * a w + Real.cos (3 / 2 * w 0) * b w) * S w]
  have hab : ∀ u, 1 / 64 - a (trefoilCoordinates u) ^ 2 - b (trefoilCoordinates u) ^ 2 =
      scale u ^ 2 := fun u => by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + u 1 ^ 2 + u 2 ^ 2 by positivity)
    have hne : √(1 + u 1 ^ 2 + u 2 ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
    simp only [a, b, scale, trefoilCoordinates]
    simp [show (3 / 2 : ℝ) * (2 * u 0) = 3 * u 0 by ring, mul_pow, inv_pow]
    have hcs := Real.sin_sq_add_cos_sq (3 * u 0)
    field_simp
    linear_combination 64 * hsq - 64 * (u 1 ^ 2 + u 2 ^ 2) * hcs
  have hleft : ∀ u, g (trefoilCoordinates u) = u := fun u => by
    have he : 0 < scale u := by unfold scale; positivity
    have hS : S (trefoilCoordinates u) = (scale u)⁻¹ := by
      simp only [S, hab, Real.sqrt_sq he.le]
    have hcs := Real.sin_sq_add_cos_sq (3 * u 0)
    ext i
    fin_cases i <;> simp only [g, hS] <;>
      simp [a, b, trefoilCoordinates, show (3 / 2 : ℝ) * (2 * u 0) = 3 * u 0 by ring]
    · have : 0 < √(1 + u 1 ^ 2 + u 2 ^ 2) := Real.sqrt_pos.2 (by positivity)
      field_simp
      linear_combination u 1 * hcs
    · have : 0 < √(1 + u 1 ^ 2 + u 2 ^ 2) := Real.sqrt_pos.2 (by positivity)
      field_simp
      linear_combination u 2 * hcs
  have hd : DifferentiableAt ℝ g (trefoilCoordinates v) := by
    have hpos : 0 < 1 / 64 - a (trefoilCoordinates v) ^ 2 - b (trefoilCoordinates v) ^ 2 := by
      rw [hab]; unfold scale; positivity
    have hi : ∀ i, DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) => w i)
        (trefoilCoordinates v) := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    have h32 := (hi 0).const_mul (3 / 2 : ℝ)
    have ha : DifferentiableAt ℝ a (trefoilCoordinates v) :=
      (hi 1).sub (h32.cos.const_mul _)
    have hb : DifferentiableAt ℝ b (trefoilCoordinates v) :=
      (hi 2).sub (h32.sin.const_mul _)
    have hS : DifferentiableAt ℝ S (trefoilCoordinates v) :=
      ((((ha.pow 2).const_sub _).sub (hb.pow 2)).sqrt hpos.ne').inv (Real.sqrt_ne_zero'.2 hpos)
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [g]
    · simp only [div_eq_mul_inv]
      exact (hi 0).mul_const _
    · exact ((h32.cos.mul ha).sub (h32.sin.mul hb)).mul hS
    · exact ((h32.sin.mul ha).add (h32.cos.mul hb)).mul hS
  exact bijective_fderiv_of_eventually_leftInverse
    (contDiff_trefoilCoordinates.differentiable (by simp) v) hd (.of_forall hleft)

theorem trefoilTubeMap_solidTorusCoord :
    trefoilTubeMap ∘ solidTorusCoord = toSphereThree ∘ standardTubeChart ∘ trefoilCoordinates :=
  funext fun v => by
    show trefoilTubeMap (Circle.exp (v 0), ⟨v 1, v 2⟩) =
      toSphereThree (standardTubeChart (trefoilCoordinates v))
    rw [← trefoilTubeMap_chart]
    exact (toSphereThree_ofSphereThree (standardTubeMap_ne_northPole _)).symm

theorem preservesOrientationAt_trefoilChart (v : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (standardTubeChart ∘ trefoilCoordinates) v := by
  have hd : HasFDerivAt (standardTubeChart ∘ trefoilCoordinates)
      ((fderiv ℝ standardTubeChart (trefoilCoordinates v)).comp (fderiv ℝ trefoilCoordinates v)) v :=
    ((contDiff_standardTubeChart.differentiable (by simp)) _).hasFDerivAt.comp v
      ((contDiff_trefoilCoordinates.differentiable (by simp)) v).hasFDerivAt
  have hb := (bijective_fderiv_standardTubeChart (trefoilCoordinates v)).comp
    (bijective_fderiv_trefoilCoordinates v)
  have ht := isOrientationPreservingAt_trefoilTubeMap v
  rw [funext trefoilTubeMap_chart] at ht
  let L := (LinearEquiv.ofBijective
    ((fderiv ℝ standardTubeChart (trefoilCoordinates v)).comp
      (fderiv ℝ trefoilCoordinates v)).toLinearMap hb).toContinuousLinearEquiv
  have hL : (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (fderiv ℝ standardTubeChart (trefoilCoordinates v)).comp (fderiv ℝ trefoilCoordinates v) :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [← hL] at hd
  have hdet := (isOrientationPreservingAt_iff_det_pos (L := L) hd
    (.of_forall fun _ => (continuous_standardTubeChart.comp
      continuous_trefoilCoordinates).continuousAt)).1 ht
  unfold PreservesOrientationAt
  rw [show differential (𝓡 3) (𝓡 3) (standardTubeChart ∘ trefoilCoordinates) v = _ from
    hd.hasMFDerivAt.mfderiv]
  exact (preservesOrientation_self_iff_det_pos _ _).2 hdet

/-- The open tube about the trefoil is an oriented tube in the sphere. -/
theorem isOrientedTube_trefoilTubeMap :
    IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle trefoilTubeMap) trefoilTubeMap where
  isOpenEmbedding := isOpenEmbedding_trefoilTubeMap
  isLocalDiffeomorph p := by
    obtain ⟨v, rfl⟩ : ∃ v, solidTorusCoord v = p :=
      ⟨!₂[Complex.arg p.1, p.2.re, p.2.im],
        Prod.ext (by simp [solidTorusCoord, Circle.exp_arg]) (by simp [solidTorusCoord])⟩
    refine (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).of_comp_right ?_
    rw [trefoilTubeMap_solidTorusCoord]
    refine IsLocalDiffeomorphAt.comp _ _ ?_ (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
    obtain ⟨r, hr, hi⟩ := locally_injective_trefoilChart v
    refine isLocalDiffeomorphAt_of_injOn Metric.isOpen_ball
      (contDiff_standardTubeChart.comp contDiff_trefoilCoordinates).contMDiff.contMDiffOn hi
      (fun y _ => ?_) (Metric.mem_ball_self hr)
    rw [mfderiv_eq_fderiv, fderiv_comp y (contDiff_standardTubeChart.differentiable (by simp) _)
      (contDiff_trefoilCoordinates.differentiable (by simp) y)]
    exact (bijective_fderiv_standardTubeChart _).comp (bijective_fderiv_trefoilCoordinates y)
  range_core := rfl
  orientation v := by
    refine ⟨finrank_euclideanSpace_fin, ?_⟩
    have h := (preservesOrientationAt_toSphereThree _).comp (preservesOrientationAt_trefoilChart v)
      ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
      ((contDiff_standardTubeChart.comp contDiff_trefoilCoordinates).differentiable
        (by simp) v).mdifferentiableAt
    rw [trefoilTubeMap_solidTorusCoord, show trefoilTubeMap (solidTorusCoord v) =
      (toSphereThree ∘ standardTubeChart ∘ trefoilCoordinates) v from
        congrFun trefoilTubeMap_solidTorusCoord v]
    exact isPositiveFrame_differential_single h

/-- The open tube about the trefoil is Seifert framed. -/
theorem isSeifertFramedTube_trefoilTubeMap :
    IsSeifertFramedTube (ManifoldOrientation.sphere 3) (coreCircle trefoilTubeMap)
      trefoilTubeMap := by
  refine ⟨isOrientedTube_trefoilTubeMap, ?_⟩
  have hcore : coreCircle trefoilTubeMap = tubeCore trefoilTube :=
    congrArg Set.range (funext fun z => by simp [trefoilTube, SolidTorus.core])
  have key : ∀ {A B : Set SphereThree} (f : C(Circle, ↥A)) (g : C(Circle, ↥B)), A = B →
      (∀ z, (f z : SphereThree) = g z) → IsNullHomologousCurve f → IsNullHomologousCurve g := by
    rintro A _ f g rfl e hf
    rwa [show g = f from ContinuousMap.ext fun z => Subtype.ext (e z).symm]
  exact key _ isOrientedTube_trefoilTubeMap.longitude (congrArg compl hcore).symm
    (fun z => by
      show trefoilTube (SolidTorus.boundaryMap (z, 1)) = trefoilTubeMap (z, 1)
      simp [trefoilTube, SolidTorus.boundaryMap])
    isNullHomologousCurve_trefoilLongitude

end Canon.KnotExample

end
