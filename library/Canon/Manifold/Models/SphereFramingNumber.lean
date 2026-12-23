/-
Smooth framings of the three-sphere have Pontryagin numbers.
-/
import Canon.Manifold.FramingNumber
import Canon.Manifold.Models.FourBallBounding
import Canon.Lemmas.Manifold.ImmersionConnection

/-!
# Pontryagin numbers of framings of the three-sphere

The four-ball bounds the three-sphere, and the trivialisation of its tangent bundle by the outward
normal and a smooth framing, defined without the centre, is parallel near the boundary for the
connection `d - χ dG G⁻¹`, `G` being the trivialisation and `χ` a cutoff which is zero near the
centre and one near the boundary.

## Main result

* `Manifold.isParallelNearBoundary_fourBall`.
* `Manifold.exists_isFramingNumber_sphere`.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

open BordismB.Bounding

variable (τ : (p : Sphere3) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)

/-- The image in four-space of the vector of coordinates `b` in the frame at `z`. -/
def frameVec (z : Sphere3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    ((mvfderiv (𝓡 3) (Subtype.val : Sphere3 → EuclideanSpace ℝ (Fin 4)) z).toLinearMap ∘ₗ
      (τ z).toLinearMap)

/-- The trivialisation of four-space without the origin by `|y| y` and the frame at `y / |y|`
scaled by `|y|`. -/
def radialFrame (y : EuclideanSpace ℝ (Fin 4)) : BoundingModel →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))).smulRight
        (‖y‖ • y) +
    (‖y‖ • frameVec τ (Schoenflies.sphereRetraction 3 y)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))

theorem radialFrame_apply (y : EuclideanSpace ℝ (Fin 4)) (b : BoundingModel) :
    radialFrame τ y b = b.1 0 • (‖y‖ • y) +
      ‖y‖ • frameVec τ (Schoenflies.sphereRetraction 3 y) b.2 :=
  rfl

variable {τ}

/-- Where the fields of a frame are smooth, their images in four-space are. -/
theorem contMDiff_frameVec
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)) ∞
      (frameVec τ) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hi : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun z => frameVec τ z (EuclideanSpace.single i 1) := fun i =>
    contMDiff_mvfderiv_section (contMDiff_coe_sphere (n := 3))
      (contMDiffOn_univ.1 (hτ.contMDiffOn i))
  have hrec : frameVec τ = fun z => ∑ i : Fin 3,
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (frameVec τ z (EuclideanSpace.single i 1)) := by
    funext z
    refine ContinuousLinearMap.ext fun b => ?_
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr b]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
    rfl
  rw [hrec]
  refine contMDiff_finsetSum fun i _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.proj i)).contDiff).comp_contMDiff (hi i)

theorem injective_frameVec (z : Sphere3) : Function.Injective (frameVec τ z) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact (injective_mvfderiv_subtypeVal_sphere (n := 3) z).comp (τ z).injective

theorem inner_frameVec (z : Sphere3) (b : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (z : EuclideanSpace ℝ (Fin 4)) (frameVec τ z b) = 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h : frameVec τ z b ∈ (mvfderiv (𝓡 3) (Subtype.val : Sphere3 → EuclideanSpace ℝ (Fin 4))
      z).toLinearMap.range := ⟨τ z b, rfl⟩
  rw [range_mvfderiv_subtypeVal (n := 3) z] at h
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

/-- Off the origin the radial frame is a basis of four-space. -/
theorem isInvertible_radialFrame {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) :
    (radialFrame τ y).IsInvertible := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hinj : Function.Injective (radialFrame τ y).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ h
    replace h : radialFrame τ y (a, b) = 0 := h
    rw [radialFrame_apply] at h
    set z := Schoenflies.sphereRetraction 3 y
    have hyz : y = ‖y‖ • (z : EuclideanSpace ℝ (Fin 4)) := by
      rw [Schoenflies.coe_sphereRetraction hy, smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hin := congrArg (fun u => inner ℝ y u) h
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      inner_zero_right] at hin
    have h0 : inner ℝ y (frameVec τ z b) = 0 := by
      rw [hyz, inner_smul_left, inner_frameVec, mul_zero]
    rw [h0, mul_zero, add_zero] at hin
    have ha : a 0 = 0 := by
      rcases mul_eq_zero.1 hin with h1 | h1
      · exact h1
      · exact absurd h1 (mul_ne_zero hn (pow_ne_zero 2 hn))
    rw [ha, zero_smul, zero_add, smul_eq_zero] at h
    refine Prod.ext ?_ (injective_frameVec z ((h.resolve_left hn).trans (map_zero _).symm))
    ext i
    rw [Subsingleton.elim i 0]
    exact ha
  have hdim : finrank ℝ BoundingModel = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  exact ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- Off the origin the radial frame of a smooth frame is smooth. -/
theorem contDiffAt_radialFrame
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (radialFrame τ) y := by
  have hn : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖) y := contDiffAt_norm ℝ hy
  have hv : ContDiffAt ℝ ∞ (fun y => frameVec τ (Schoenflies.sphereRetraction 3 y)) y :=
    contMDiffAt_iff_contDiffAt.1
      ((contMDiff_frameVec hτ _).comp y (Manifold.contMDiffAt_sphereRetraction hy))
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] BoundingModel →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearMap.smulRightL ℝ BoundingModel (EuclideanSpace ℝ (Fin 4))
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))))
  have h₁ : ContDiffAt ℝ ∞ (fun y => L (‖y‖ • y)) y :=
    L.contDiff.contDiffAt.comp y (hn.smul contDiffAt_id)
  exact h₁.add ((hn.smul hv).clm_comp contDiffAt_const)

/-- A cutoff on four-space which is zero near the origin and one near the unit sphere. -/
def ringCutoff (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.smoothTransition (16 * ‖y‖ ^ 2 - 4)

/-- The one-form of the flat connection of the radial frame, cut off near the origin. -/
def frameForm (τ : (p : Sphere3) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (flatForm (radialFrame τ) y).comp (ringCutoff y • ContinuousLinearMap.id ℝ _)

theorem contDiff_frameForm
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) :
    ContDiff ℝ ∞ (frameForm τ) := by
  refine contDiff_smul_flatForm ?_ fun y => ?_
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  by_cases hy : y = 0
  · subst hy
    refine Or.inl ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
      (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
    rw [mem_ball_zero_iff] at hz
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg z])
  · exact Or.inr ⟨contDiffAt_radialFrame hτ hy, isInvertible_radialFrame hy⟩

/-- Near the unit sphere the fields of the radial frame are annihilated by `d + frameForm`. -/
theorem frameForm_apply {y : EuclideanSpace ℝ (Fin 4)} (hy : 3 / 4 < ‖y‖)
    (v : EuclideanSpace ℝ (Fin 4)) (b : BoundingModel) :
    frameForm τ y v (radialFrame τ y b) = -fderiv ℝ (radialFrame τ) y v b := by
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; linarith
  have h1 : ringCutoff y = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
  exact smul_flatForm_apply h1 (isInvertible_radialFrame hy0) v b

/-- The collar carries the outward normal and the frame to the radial frame. -/
theorem mvfderiv_fourBallVal_collarFrame (p : EuclideanHalfSpace 1 × Sphere3) (i : Fin 4) :
    mvfderiv ((𝓡∂ 1).prod (𝓡 3)) fourBallVal (fourCollar p)
        (mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) fourCollar p (collarFrame τ p i)) =
      radialFrame τ (fourBallVal (fourCollar p)) (boundingBasis i) := by
  have h0 : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  have hs : 1 - -(halfLineCoord p.1) ≠ 0 := by
    have := halfLineCoord_nonneg p.1
    linarith
  let σ : EuclideanHalfSpace 1 → ℝ := fun t => collarRadius (-halfLineCoord t)
  have hσ : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) σ p.1
      ((-((1 - -halfLineCoord p.1) ^ 2)⁻¹) •
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := by
    have h := ((hasDerivAt_collarRadius hs).comp (halfLineCoord p.1)
      (hasDerivAt_id _).neg).hasFDerivAt.hasMFDerivAt.comp p.1 (hasMFDerivAt_halfLineCoord p.1)
    refine h.congr_mfderiv ?_
    ext v
    simp [mul_comm]
    exact mul_comm (G := ℝ) _ _
  have hd : ∀ (a : EuclideanSpace ℝ (Fin 1)) (w : TangentSpace (𝓡 3) p.2),
      mfderiv ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) fourCollarVec p
        ((a, w) : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) p) =
      (-((1 + p.1.1 0) ^ 2)⁻¹ * a 0) • (p.2 : EuclideanSpace ℝ (Fin 4)) +
        (1 + p.1.1 0)⁻¹ •
          mvfderiv (𝓡 3) (Subtype.val : Sphere3 → EuclideanSpace ℝ (Fin 4)) p.2 w := by
    intro a w
    show mfderiv ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (radial ∘ Prod.map σ id) p
      ((a, w) : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) p) = _
    rw [mfderiv_comp p ((contMDiff_radial _).mdifferentiableAt (by simp))
      (hσ.mdifferentiableAt.prodMap mdifferentiableAt_id),
      mfderiv_prodMap hσ.mdifferentiableAt mdifferentiableAt_id, hσ.mfderiv, mfderiv_id]
    refine (mfderiv_radial _ _ _).trans ?_
    show (-((1 - -(p.1.1 0)) ^ 2)⁻¹ * a 0) • (p.2 : EuclideanSpace ℝ (Fin 4)) +
      (1 + ((1 - -(p.1.1 0))⁻¹ - 1)) •
        mvfderiv (𝓡 3) (Subtype.val : Sphere3 → EuclideanSpace ℝ (Fin 4)) p.2 w = _
    simp only [sub_neg_eq_add, add_sub_cancel]
  have hcomp : mvfderiv ((𝓡∂ 1).prod (𝓡 3)) fourBallVal (fourCollar p)
      (mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) fourCollar p (collarFrame τ p i)) =
      mfderiv ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) fourCollarVec p
        (collarFrame τ p i) := by
    have h := mfderiv_comp p ((contMDiff_fourBallVal _).mdifferentiableAt (n := ∞) (by simp))
      ((contMDiff_fourCollar p).mdifferentiableAt (n := ∞) (by simp))
    exact (congrArg (fun L => L (collarFrame τ p i)) h).symm
  have hr : Schoenflies.sphereRetraction 3 (fourCollarVec p) = p.2 := by
    have hne : fourCollarVec p ≠ 0 := by
      rw [fourCollarVec_eq, smul_ne_zero_iff]
      exact ⟨inv_ne_zero (by linarith), ne_zero_of_mem_unit_sphere p.2⟩
    refine Subtype.ext ?_
    rw [Schoenflies.coe_sphereRetraction hne, norm_fourCollarVec, inv_inv, fourCollarVec_eq,
      smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  rw [hcomp, fourBallVal_fourCollar, radialFrame_apply, norm_fourCollarVec, hr]
  induction i using Fin.cases with
  | zero =>
    have hb : boundingBasis (0 : Fin 4) = (EuclideanSpace.single 0 1, 0) := by
      have h : (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm 0 = Sum.inl 0 :=
        (Equiv.symm_apply_eq _).2 rfl
      exact (Basis.reindex_apply _ _ _).trans (by rw [h]; simp)
    rw [hb]
    refine (hd _ _).trans ?_
    simp [fourCollarVec_eq, smul_smul, sq]
    exact add_eq_left.2 ((congrArg _ (map_zero _)).trans (smul_zero _))
  | succ k =>
    have hb : boundingBasis k.succ = (0, EuclideanSpace.single k 1) := by
      have h : (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm k.succ = Sum.inr k :=
        (Equiv.symm_apply_eq _).2 (Fin.ext (Nat.add_comm k.val 1))
      exact (Basis.reindex_apply _ _ _).trans (by rw [h]; simp)
    rw [hb]
    refine (hd _ _).trans ?_
    simp [frameVec]
    rfl

/-- A connection on the four-ball which, read in four-space, is `d + frameForm τ` makes the
trivialisation by the outward normal and `τ` parallel near the boundary. -/
theorem isParallelNearBoundary_fourBall
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    {cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
      (fun x : FourBall => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x)}
    (hcov : ∀ (s : (x : FourBall) → TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x) (x : FourBall)
      (v : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x),
        mvfderiv ((𝓡∂ 1).prod (𝓡 3)) fourBallVal x (cov s x v) =
          mvfderiv ((𝓡∂ 1).prod (𝓡 3)) (fun y => mvfderiv ((𝓡∂ 1).prod (𝓡 3)) fourBallVal y (s y))
              x v +
            frameForm τ (fourBallVal x) (mvfderiv ((𝓡∂ 1).prod (𝓡 3)) fourBallVal x v)
              (mvfderiv ((𝓡∂ 1).prod (𝓡 3)) fourBallVal x (s x))) :
    IsParallelNearBoundary fourBall τ cov := by
  refine ⟨1 / 3, by norm_num, fun i s hs p hp => ?_⟩
  refine ContinuousLinearMap.ext fun v => (fourBallDeriv (fourCollar p)).injective ?_
  refine Eq.trans ?_ (map_zero (fourBallDeriv (fourCollar p))).symm
  refine (hcov s (fourCollar p) v).trans ?_
  have hev : (fun x => mvfderiv ((𝓡∂ 1).prod (𝓡 3)) fourBallVal x (s x)) =ᶠ[𝓝 (fourCollar p)]
      fun x => radialFrame τ (fourBallVal x) (boundingBasis i) := by
    have ho : IsOpen {a : EuclideanHalfSpace 1 × Sphere3 | a.1.1 0 < 1 / 3} :=
      isOpen_Iio.preimage
        (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val).comp
          continuous_fst)
    filter_upwards [isLocalDiffeomorph_fourCollar.isOpenMap.image_mem_nhds (ho.mem_nhds hp)]
      with x hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact (congrArg _ (hs a ha)).trans (mvfderiv_fourBallVal_collarFrame a i)
  have hy : 3 / 4 < ‖fourBallVal (fourCollar p)‖ := by
    have h0 : (0 : ℝ) ≤ p.1.1 0 := p.1.2
    rw [fourBallVal_fourCollar, norm_fourCollarVec, lt_inv_comm₀ (by norm_num) (by linarith)]
    linarith [hp]
  have hy0 : fourBallVal (fourCollar p) ≠ 0 := fun h => by rw [h, norm_zero] at hy; linarith
  have hG : HasFDerivAt (fun y => radialFrame τ y (boundingBasis i))
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 4)) (boundingBasis i)).comp
        (fderiv ℝ (radialFrame τ) (fourBallVal (fourCollar p))))
      (fourBallVal (fourCollar p)) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 4)) (boundingBasis i)).hasFDerivAt.comp _
      ((contDiffAt_radialFrame hτ hy0).differentiableAt (by simp)).hasFDerivAt
  have hd : mvfderiv ((𝓡∂ 1).prod (𝓡 3))
      (fun x => mvfderiv ((𝓡∂ 1).prod (𝓡 3)) fourBallVal x (s x)) (fourCollar p) v =
      fderiv ℝ (radialFrame τ) (fourBallVal (fourCollar p))
        (mvfderiv ((𝓡∂ 1).prod (𝓡 3)) fourBallVal (fourCollar p) v) (boundingBasis i) := by
    have h := ((hG.hasMFDerivAt).comp (fourCollar p)
      ((contMDiff_fourBallVal _).mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
        hev
    exact congrArg (fun L => L v) h.mfderiv
  rw [hd, hev.eq_of_nhds, frameForm_apply hy]
  exact add_neg_cancel _

/-- **Every smooth positive framing of the three-sphere has a Pontryagin number.** -/
theorem exists_isFramingNumber_sphere (hF : IsFraming (sphereOrientation 3) τ)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) :
    ∃ q, IsFramingNumber (sphereOrientation 3) τ q := by
  obtain ⟨cov, hsm, hcov⟩ := exists_covariantDerivative_of_immersion contMDiff_fourBallVal
    fourBallDeriv fourBallDeriv_apply (contDiff_frameForm hτ)
  exact ⟨_, hF, hτ, fourBall, 0, cov, isSignature_fourBall, hsm,
    isParallelNearBoundary_fourBall hτ hcov, rfl⟩

end Manifold

end
