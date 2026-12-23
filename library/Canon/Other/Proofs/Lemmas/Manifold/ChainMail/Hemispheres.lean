import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Determinant

/-!
# Two discs on the two sides of the equator of the three-sphere

Smooth discs with the two open hemispheres of the first coordinate as open balls and the equator
as common boundary sphere, of opposite orientations, each in a thin enlargement of its side.

## Main results

* `Canon.exists_hemisphere_discs`
-/

noncomputable section

open Set Metric Module
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev S := EuclideanSpace ℝ (Fin 4)

/-- The exchange of the first and the last coordinate. -/
private def endsExchange : S ≃ₗᵢ[ℝ] S :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 4) 3)

/-- The reflection in the first coordinate. -/
private def firstReflection : S ≃ₗᵢ[ℝ] S :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private lemma endsExchange_apply (v : S) : endsExchange v = !₂[v 3, v 1, v 2, v 0] := by
  ext i
  fin_cases i <;> simp [endsExchange, Equiv.swap_apply_def]

private lemma firstReflection_apply (v : S) : firstReflection v = !₂[-v 0, v 1, v 2, v 3] := by
  ext i
  fin_cases i <;> simp [firstReflection]

private lemma det_endsExchange : LinearMap.det endsExchange.toLinearEquiv.toLinearMap < 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis endsExchange.toLinearEquiv.toLinearMap =
      !![0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0] by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, endsExchange_apply]]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

private lemma det_firstReflection :
    LinearMap.det firstReflection.toLinearEquiv.toLinearMap < 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis firstReflection.toLinearEquiv.toLinearMap =
      !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, firstReflection_apply]]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- Space squeezed radially into the ball of radius `√(1 + η)`, the unit sphere staying. -/
private def squeezeSpace (η : ℝ) (v : E) : E :=
  OpenPartialHomeomorph.univBall (0 : E) (√(1 + η)) ((√η)⁻¹ • v)

private lemma squeezeSpace_eq {η : ℝ} (hη : 0 < η) (v : E) :
    squeezeSpace η v = (√(1 + η) * (√(η + ‖v‖ ^ 2))⁻¹) • v := by
  have hr : 0 < √(1 + η) := Real.sqrt_pos.2 (by linarith)
  have h : η * (1 + ‖(√η)⁻¹ • v‖ ^ 2) = η + ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hη.le]
    field_simp
  rw [squeezeSpace, OpenPartialHomeomorph.univBall, dif_pos hr, ← h, Real.sqrt_mul hη.le]
  simp [OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.unitBallBall, smul_smul,
    mul_comm, mul_left_comm]

private lemma norm_squeezeSpace_sq {η : ℝ} (hη : 0 < η) (v : E) :
    ‖squeezeSpace η v‖ ^ 2 = (1 + η) * ‖v‖ ^ 2 / (η + ‖v‖ ^ 2) := by
  rw [squeezeSpace_eq hη, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
  ring

/-- For every `η > 0` there are smooth discs in the three-sphere with the hemispheres `x₀ > 0`
and `x₀ < 0` as open balls, equal on the unit sphere, the first preserving and the second
reversing orientation, inside `x₀ > -η` and `x₀ < η`. -/
theorem exists_hemisphere_discs {η : ℝ} (hη : 0 < η) :
    ∃ i j : E → SphereThree,
      ((∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i v) ∧ Function.Injective i ∧
        IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3) i ∧
        i '' ball 0 1 = {q | 0 < q.1 0} ∧ ∀ v, -η < (i v).1 0) ∧
      ((∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j v) ∧ Function.Injective j ∧
        IsOrientationPreserving (standardOrientation 3) (-ManifoldOrientation.sphere 3) j ∧
        j '' ball 0 1 = {q | q.1 0 < 0} ∧ ∀ v, (j v).1 0 < η) ∧
      (∀ v ∈ sphere (0 : E) 1, i v = j v) ∧ i '' sphere 0 1 = {q | q.1 0 = 0} := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set X := sphereIsometryMap (n := 3) endsExchange
  set R := sphereIsometryMap (n := 3) firstReflection
  set c := squeezeSpace η
  set j : E → SphereThree := fun v => X (toSphereThree (c v))
  set i : E → SphereThree := fun v => R (j v)
  -- the radial squeeze
  have hr : 0 < √(1 + η) := Real.sqrt_pos.2 (by linarith)
  have hcS : ContDiff ℝ ∞ c :=
    OpenPartialHomeomorph.contDiff_univBall.comp (contDiff_id.const_smul _)
  have hcl : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c v := fun v => by
    set b := OpenPartialHomeomorph.univBall (0 : E) (√(1 + η)) with hb
    let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E E ∞ :=
      { toPartialEquiv := b.toPartialEquiv
        open_source := b.open_source
        open_target := b.open_target
        contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
        contMDiffOn_invFun := by
          refine (OpenPartialHomeomorph.contDiffOn_univBall_symm.mono ?_).contMDiffOn
          rw [OpenPartialHomeomorph.univBall_target _ hr] }
    let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft
      (Units.mk0 ((√η)⁻¹) (inv_ne_zero (Real.sqrt_pos.2 hη).ne'))
    exact (A.toDiffeomorph.isLocalDiffeomorph v).comp (g := b)
      (hg := ⟨Φ, by simp [Φ, b, OpenPartialHomeomorph.univBall_source], fun _ _ => rfl⟩)
  have hci : Function.Injective c := fun v w e => by
    have h := (OpenPartialHomeomorph.univBall (0 : E) (√(1 + η))).injOn
      (by simp [OpenPartialHomeomorph.univBall_source])
      (by simp [OpenPartialHomeomorph.univBall_source]) e
    exact smul_right_injective E (inv_ne_zero (Real.sqrt_pos.2 hη).ne') h
  have hc0 : ∀ v, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) c v := by
    intro v
    refine PreservesOrientationAt.of_isPreconnected (x := 0) isPreconnected_univ
      (fun y _ => (hcS.contMDiff.of_le (by simp)) y)
      (fun y _ => bijective_differential (hcl y) (by simp)) (mem_univ _) ?_ (mem_univ v)
    have hd : HasFDerivAt c ((√(1 + η) * (√η)⁻¹) • ContinuousLinearMap.id ℝ E) 0 := by
      have hg : DifferentiableAt ℝ (fun v : E => √(1 + η) * (√(η + ‖v‖ ^ 2))⁻¹) 0 :=
        (differentiableAt_const _).mul ((((differentiableAt_const η).add
          ((differentiableAt_id (𝕜 := ℝ) (x := (0 : E))).norm_sq ℝ)).sqrt (by simp [hη.ne'])).inv
            (by simp [(Real.sqrt_pos.2 hη).ne']))
      have h := hg.hasFDerivAt.fun_smul (hasFDerivAt_id (0 : E))
      rw [show c = fun v : E => (√(1 + η) * (√(η + ‖v‖ ^ 2))⁻¹) • v from
        funext (squeezeSpace_eq hη)]
      refine h.congr_fderiv ?_
      ext w : 1
      simp
    show PreservesOrientation _ _ _
    rw [show differential (𝓡 3) (𝓡 3) c 0 = fderiv ℝ c 0 from mfderiv_eq_fderiv, hd.fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp only [finrank_euclideanSpace_fin]
    exact mul_pos (pow_pos (mul_pos hr (inv_pos.2 (Real.sqrt_pos.2 hη))) 3) (by simp)
  -- into the sphere
  have htl : ∀ x : E, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree x := fun x =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
      toSphereThree_injective.injOn
      (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ _)
  have hXl : ∀ e : S ≃ₗᵢ[ℝ] S, ∀ q, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (sphereIsometryMap (n := 3) e) q := fun e q =>
    ({ toEquiv := (sphereIsometryMap (n := 3) e).toEquiv
       contMDiff_toFun := contMDiff_sphereIsometryMap e
       contMDiff_invFun := contMDiff_sphereIsometryMap e.symm } :
      SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree).isLocalDiffeomorph q
  have hjl : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j v := fun v =>
    ((hcl v).comp (hg := htl (c v))).comp (hg := hXl endsExchange _)
  have hil : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i v := fun v =>
    (hjl v).comp (hg := hXl firstReflection _)
  have hji : Function.Injective j := X.injective.comp (toSphereThree_injective.comp hci)
  have hjo : IsOrientationPreserving (standardOrientation 3) (-ManifoldOrientation.sphere 3) j :=
    fun v => PreservesOrientationAt.comp (g := X)
      (isOrientationReversing_sphereIsometryMap endsExchange det_endsExchange _)
      (PreservesOrientationAt.comp (preservesOrientationAt_toSphereThree (c v)) (hc0 v)
        ((htl _).mdifferentiableAt (by simp)) ((hcl v).mdifferentiableAt (by simp)))
      ((hXl _ _).mdifferentiableAt (by simp))
      (((hcl v).comp (hg := htl (c v))).mdifferentiableAt (by simp))
  have hio : IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3) i :=
    fun v => PreservesOrientationAt.comp (g := R)
      (by
        have h := isOrientationReversing_sphereIsometryMap firstReflection det_firstReflection
          (j v)
        simpa using preservesOrientationAt_neg_neg_iff.2 h)
      (hjo v) ((hXl _ _).mdifferentiableAt (by simp)) ((hjl v).mdifferentiableAt (by simp))
  -- the first coordinate
  set f : E → ℝ := fun v => ((1 + η) * ‖v‖ ^ 2 / (η + ‖v‖ ^ 2) - 1) /
    ((1 + η) * ‖v‖ ^ 2 / (η + ‖v‖ ^ 2) + 1)
  have hj0 : ∀ v, (j v).1 0 = f v := fun v => by
    show (endsExchange (toSphereThree (c v)).1) 0 = _
    rw [endsExchange_apply]
    have hs : sqLength (c v) = ‖c v‖ ^ 2 := by
      simp [sqLength, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [toSphereThree, SphereThree.mk', hs, c, norm_squeezeSpace_sq hη, f]
  have hi0 : ∀ v, (i v).1 0 = -(j v).1 0 := fun v => by
    show (firstReflection (j v).1) 0 = _
    rw [firstReflection_apply]
    simp
  have hsign : ∀ v, (f v < 0 ↔ ‖v‖ < 1) ∧ (f v = 0 ↔ ‖v‖ = 1) ∧ f v < η := fun v => by
    have hd : 0 < η + ‖v‖ ^ 2 := by positivity
    have e : f v = η * (‖v‖ ^ 2 - 1) / ((1 + η) * ‖v‖ ^ 2 + (η + ‖v‖ ^ 2)) := by
      simp only [f]
      field_simp
      ring
    have hD : 0 < (1 + η) * ‖v‖ ^ 2 + (η + ‖v‖ ^ 2) := by positivity
    rw [e, div_lt_iff₀ hD, div_eq_zero_iff, div_lt_iff₀ hD]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · rw [zero_mul] at h
      exact (sq_lt_one_iff₀ (norm_nonneg v)).1
        (by linarith [neg_of_mul_neg_right h hη.le])
    · rw [zero_mul]
      exact mul_neg_of_pos_of_neg hη (by linarith [(sq_lt_one_iff₀ (norm_nonneg v)).2 h])
    · have := h.resolve_right hD.ne'
      rw [mul_eq_zero, sub_eq_zero] at this
      exact (sq_eq_one_iff.1 (this.resolve_left hη.ne')).resolve_right
        (by linarith [norm_nonneg v])
    · exact .inl (by rw [h]; ring)
    · exact mul_lt_mul_of_pos_left (by nlinarith [sq_nonneg ‖v‖, hη]) hη
  -- every point of a hemisphere is reached
  have hjr : ∀ q : SphereThree, q.1 0 ≤ 0 → ∃ v, j v = q := fun q hq => by
    set p := X.symm q
    have hp3 : p.1 3 ≤ 0 := by
      show (endsExchange.symm q.1) 3 ≤ 0
      rwa [show (endsExchange.symm q.1) 3 = q.1 0 by simp [endsExchange]]
    have hne : p ≠ SphereThree.northPole := fun h => by
      rw [(SphereThree.eq_northPole_iff p).1 h] at hp3
      linarith
    have hball : ofSphereThree p ∈ ball (0 : E) (√(1 + η)) := by
      have e := congrArg (fun q : SphereThree => q.1 3) (toSphereThree_ofSphereThree hne)
      simp [toSphereThree, SphereThree.mk'] at e
      have hs : sqLength (ofSphereThree p) = ‖ofSphereThree p‖ ^ 2 := by
        simp [sqLength, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      rw [← e, div_le_iff₀ (sqLength_add_one_pos _), zero_mul, hs] at hp3
      rw [mem_ball_zero_iff]
      exact (Real.lt_sqrt (norm_nonneg _)).2 (by linarith)
    refine ⟨√η • (OpenPartialHomeomorph.univBall (0 : E) (√(1 + η))).symm (ofSphereThree p), ?_⟩
    show X (toSphereThree (c _)) = q
    rw [show c (√η • (OpenPartialHomeomorph.univBall (0 : E) (√(1 + η))).symm (ofSphereThree p)) =
        ofSphereThree p by
      simp only [c, squeezeSpace, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hη).ne', one_smul]
      exact (OpenPartialHomeomorph.univBall (0 : E) (√(1 + η))).right_inv
        (by rwa [OpenPartialHomeomorph.univBall_target _ hr]),
      toSphereThree_ofSphereThree hne, Homeomorph.apply_symm_apply]
  have hRR : ∀ q, R (R q) = q := fun q => Subtype.ext <| by
    show firstReflection (firstReflection q.1) = q.1
    ext a
    fin_cases a <;> simp [firstReflection_apply]
  have hR0 : ∀ q, (R q).1 0 = -q.1 0 := fun q => by
    show (firstReflection q.1) 0 = _
    rw [firstReflection_apply]
    simp
  refine ⟨i, j, ⟨hil, R.injective.comp hji, hio, ?_, fun v => ?_⟩,
    ⟨hjl, hji, hjo, ?_, fun v => (hj0 v).trans_lt (hsign v).2.2⟩, fun v hv => ?_, ?_⟩
  · ext q
    refine ⟨?_, fun (hq : 0 < q.1 0) => ?_⟩
    · rintro ⟨v, hv, rfl⟩
      show 0 < (i v).1 0
      rw [hi0, hj0, Left.neg_pos_iff, (hsign v).1]
      exact mem_ball_zero_iff.1 hv
    · obtain ⟨v, hv⟩ := hjr (R q) (by rw [hR0]; linarith)
      refine ⟨v, mem_ball_zero_iff.2 ((hsign v).1.1 ?_), by rw [← hRR q, ← hv]⟩
      rw [← hj0, hv, hR0]
      linarith
  · rw [hi0, hj0]
    linarith [(hsign v).2.2]
  · ext q
    refine ⟨?_, fun (hq : q.1 0 < 0) => ?_⟩
    · rintro ⟨v, hv, rfl⟩
      show (j v).1 0 < 0
      rw [hj0, (hsign v).1]
      exact mem_ball_zero_iff.1 hv
    · obtain ⟨v, rfl⟩ := hjr q hq.le
      exact ⟨v, mem_ball_zero_iff.2 ((hsign v).1.1 ((hj0 v).symm.trans_lt hq)), rfl⟩
  · have h0 : (j v).1 0 = 0 := by rw [hj0, (hsign v).2.1]; exact mem_sphere_zero_iff_norm.1 hv
    refine Subtype.ext ?_
    show firstReflection (j v).1 = (j v).1
    ext a
    fin_cases a <;> simp [firstReflection_apply, h0]
  · ext q
    refine ⟨?_, fun (hq : q.1 0 = 0) => ?_⟩
    · rintro ⟨v, hv, rfl⟩
      show (i v).1 0 = 0
      rw [hi0, hj0, (hsign v).2.1.2 (mem_sphere_zero_iff_norm.1 hv), neg_zero]
    · obtain ⟨v, rfl⟩ := hjr q hq.le
      have hn : ‖v‖ = 1 := (hsign v).2.1.1 ((hj0 v).symm.trans hq)
      refine ⟨v, mem_sphere_zero_iff_norm.2 hn, Subtype.ext ?_⟩
      show firstReflection (j v).1 = (j v).1
      ext a
      fin_cases a <;> simp [firstReflection_apply, hq]

end Canon

end
