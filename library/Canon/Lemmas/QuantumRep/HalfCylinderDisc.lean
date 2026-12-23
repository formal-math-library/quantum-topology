/-
A disc in the half-cylinder, an annulus around its centre and the framed link over its boundary.
-/
import Canon.Lemmas.QuantumRep.HalfCylinder
import Canon.Lemmas.Skein.CircleBand

/-!
# A disc in the half-cylinder

The relations of the operator space that fix the curves parallel to a boundary component are
written with collars of that component.  To see what the condition that the collar starts on
the boundary component is for, one needs an annulus of the surface which is not a collar of any
boundary component.  This file provides one in the half-cylinder `[0, ∞) × S¹`, together with
the disc that its inner boundary circle bounds and the framed link over its outer boundary
circle.  Nothing here refers to the operator space.

## Main definitions and results

* `QuantumRep.halfCylinderDisc`: the map `z ↦ (3 + re z, exp (i im z))` of the plane to the
  half-cylinder; it is continuous, and injective on the closed unit disc, whose image is a disc
  far from the boundary circle.
* `QuantumRep.halfCylinderDiscCollar`: the annulus `(ζ, s) ↦ ((1 + s) / 2) ζ` between the radii
  `1 / 2` and `1` of that disc; it is continuous, it is injective on `Circle × [0, 1]`, and its
  circle at the level `1` is the boundary circle of the disc.
* `QuantumRep.exists_framedLink_halfCylinder_disc`: an open subset of the half-cylinder
  containing the boundary circle of the disc carries the framed link over it in its thickening.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Manifold (halfLineCoord halfLineMk)

/-! ### The disc -/

/-- The map `z ↦ (3 + re z, exp (i im z))` of the plane to the half-cylinder `[0, ∞) × S¹`.  It
maps the closed unit disc onto a disc about the point `(3, 1)`. -/
def halfCylinderDisc (z : ℂ) : EuclideanHalfSpace 1 × Circle :=
  (halfLineMk (3 + z.re), Circle.exp z.im)

/-- The map of the disc is continuous. -/
theorem continuous_halfCylinderDisc : Continuous halfCylinderDisc :=
  (Manifold.continuous_halfLineMk.comp (continuous_const.add Complex.continuous_re)).prodMk
    (Circle.exp.continuous.comp Complex.continuous_im)

/-- On the closed unit disc the half-line coordinate of the map is `3 + re z`. -/
theorem halfLineCoord_halfCylinderDisc {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    halfLineCoord (halfCylinderDisc z).1 = 3 + z.re := by
  have h : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
  exact Manifold.halfLineCoord_mk_of_nonneg (by linarith [(abs_le.1 h).1])

/-- The map of the disc is injective on the closed unit disc. -/
theorem injOn_halfCylinderDisc : InjOn halfCylinderDisc (closedBall 0 1) := by
  intro z hz w hw h
  have h1 : 3 + z.re = 3 + w.re := by
    rw [← halfLineCoord_halfCylinderDisc hz, ← halfLineCoord_halfCylinderDisc hw, h]
  have hzi : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
  have hwi : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.1 hw)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h : Circle.exp z.im = Circle.exp w.im)
  have hm0 : m = 0 := by
    by_contra hne
    have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    have h3 : |(m : ℝ) * (2 * Real.pi)| ≤ 2 := by
      have e : (m : ℝ) * (2 * Real.pi) = z.im - w.im := by linarith
      rw [e]
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h3
    nlinarith [Real.pi_gt_three]
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  exact Complex.ext (by linarith) hm

/-! ### The annulus -/

/-- The annulus between the radii `1 / 2` and `1` of the disc: the point `(ζ, s)` of the
cylinder goes to the image of `((1 + s) / 2) ζ`.  It is not a collar of the boundary circle of
the half-cylinder. -/
def halfCylinderDiscCollar (p : Circle × ℝ) : EuclideanHalfSpace 1 × Circle :=
  halfCylinderDisc ((((1 + p.2) / 2 : ℝ) : ℂ) * (p.1 : ℂ))

/-- The annulus is continuous. -/
theorem continuous_halfCylinderDiscCollar : Continuous halfCylinderDiscCollar :=
  continuous_halfCylinderDisc.comp ((Complex.continuous_ofReal.comp
    ((continuous_const.add continuous_snd).div_const 2)).mul
      (continuous_subtype_val.comp continuous_fst))

/-- The annulus is injective on the cylinder `Circle × [0, 1]`. -/
theorem injOn_halfCylinderDiscCollar :
    InjOn halfCylinderDiscCollar (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hnorm : ∀ (ζ : Circle) (s : ℝ), 0 ≤ s →
      ‖(((1 + s) / 2 : ℝ) : ℂ) * (ζ : ℂ)‖ = (1 + s) / 2 := fun ζ s hs => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  rintro ⟨ζ, s⟩ ⟨-, hs⟩ ⟨ζ', s'⟩ ⟨-, hs'⟩ h
  have hs : s ∈ Icc (0 : ℝ) 1 := hs
  have hs' : s' ∈ Icc (0 : ℝ) 1 := hs'
  have h1 : (((1 + s) / 2 : ℝ) : ℂ) * (ζ : ℂ) = (((1 + s') / 2 : ℝ) : ℂ) * (ζ' : ℂ) :=
    injOn_halfCylinderDisc
      (mem_closedBall_zero_iff.2 (by rw [hnorm ζ s hs.1]; linarith [hs.2]))
      (mem_closedBall_zero_iff.2 (by rw [hnorm ζ' s' hs'.1]; linarith [hs'.2])) h
  have h2 : (1 + s) / 2 = (1 + s') / 2 := by
    rw [← hnorm ζ s hs.1, ← hnorm ζ' s' hs'.1, h1]
  have hss : s = s' := by linarith
  subst hss
  have hne : ((((1 + s) / 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by linarith [hs.1])
  exact Prod.ext (Circle.ext (mul_left_cancel₀ hne h1)) rfl

/-- The circle at the level `1` of the annulus is the boundary circle of the disc. -/
theorem image_halfCylinderDiscCollar_one :
    halfCylinderDiscCollar '' (univ ×ˢ {1}) = halfCylinderDisc '' sphere 0 1 := by
  have h : ∀ ζ : Circle, halfCylinderDiscCollar (ζ, 1) = halfCylinderDisc (ζ : ℂ) := fun ζ => by
    simp [halfCylinderDiscCollar]
  ext p
  constructor
  · rintro ⟨⟨ζ, s⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨(ζ : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe ζ), (h ζ).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(⟨z, hz⟩, 1), ⟨mem_univ _, rfl⟩, h ⟨z, hz⟩⟩

/-! ### The framed link over the boundary circle of the disc -/

/-- The boundary circle of the disc, as a curve of period `1`. -/
def halfCylinderDiscCurve (t : ℝ) : EuclideanHalfSpace 1 × Circle :=
  halfCylinderDisc (Skein.CircleBand.curve t)

/-- The points of the curve `t ↦ exp (2πit)` lie in the closed unit disc. -/
theorem circleBandCurve_mem_closedBall (t : ℝ) :
    Skein.CircleBand.curve t ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (Skein.CircleBand.norm_curve t).le

/-- The curve runs through the boundary circle of the disc. -/
theorem range_halfCylinderDiscCurve :
    range halfCylinderDiscCurve = halfCylinderDisc '' sphere 0 1 := by
  have h : sphere (0 : ℂ) 1 = range Skein.CircleBand.curve := by
    rw [Skein.CircleBand.range_curve]
    ext z
    simp
  rw [h, ← range_comp]
  rfl

/-- The curve is smooth. -/
theorem contMDiff_halfCylinderDiscCurve :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞ halfCylinderDiscCurve := by
  have hre : ContDiff ℝ ∞ fun t : ℝ => 3 + (Skein.CircleBand.curve t).re :=
    contDiff_const.add (Complex.reCLM.contDiff.comp Skein.CircleBand.contDiff_curve)
  have him : ContDiff ℝ ∞ fun t : ℝ => (Skein.CircleBand.curve t).im :=
    Complex.imCLM.contDiff.comp Skein.CircleBand.contDiff_curve
  refine (Manifold.contMDiff_halfLineMk_comp hre.contMDiff fun t => ?_).prodMk
    (contMDiff_circleExp.comp him.contMDiff)
  rw [← halfLineCoord_halfCylinderDisc (circleBandCurve_mem_closedBall t)]
  exact Manifold.halfLineCoord_nonneg _

/-- The curve is an immersion. -/
theorem mfderiv_halfCylinderDiscCurve_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) halfCylinderDiscCurve t ≠ 0 := by
  intro h0
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) halfCylinderDiscCurve t :=
    contMDiff_halfCylinderDiscCurve.mdifferentiableAt (by simp)
  have hd := Skein.CircleBand.hasDerivAt_curve t
  -- the coordinate in the half line
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 3 + (Skein.CircleBand.curve t).re) t = 0 := by
    have hf : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ)
        (fun p : EuclideanHalfSpace 1 × Circle => halfLineCoord p.1)
        (halfCylinderDiscCurve t) :=
      ((Manifold.contMDiff_halfLineCoord (n := 1)).comp contMDiff_fst).mdifferentiableAt
        one_ne_zero
    have e : (fun t : ℝ => 3 + (Skein.CircleBand.curve t).re) =
        (fun p : EuclideanHalfSpace 1 × Circle => halfLineCoord p.1) ∘ halfCylinderDiscCurve :=
      funext fun s => (halfLineCoord_halfCylinderDisc (circleBandCurve_mem_closedBall s)).symm
    rw [e, mfderiv_comp t hf hγ, h0]
    exact ContinuousLinearMap.comp_zero _
  have hre : (Skein.CircleBand.curve t * (2 * Real.pi * Complex.I)).re = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => 3 + (Skein.CircleBand.curve t).re)
        (Skein.CircleBand.curve t * (2 * Real.pi * Complex.I)).re t :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).const_add 3
    rw [← h2.deriv, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, h1]
    rfl
  -- the coordinate in the circle
  have him' : ContDiff ℝ ∞ fun t : ℝ => (Skein.CircleBand.curve t).im :=
    Complex.imCLM.contDiff.comp Skein.CircleBand.contDiff_curve
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (Skein.CircleBand.curve t).im) t = 0 := by
    have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (Skein.CircleBand.curve t).im :=
      (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
    have e2 := mfderiv_comp t hexp (him'.contMDiff.mdifferentiableAt (by simp))
    have e3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
        (Circle.exp ∘ fun t : ℝ => (Skein.CircleBand.curve t).im) t = 0 := by
      have e : (Circle.exp ∘ fun t : ℝ => (Skein.CircleBand.curve t).im) =
          Prod.snd ∘ halfCylinderDiscCurve := rfl
      rw [e, mfderiv_comp t mdifferentiableAt_snd hγ, h0]
      exact ContinuousLinearMap.comp_zero _
    have hbij := (Manifold.isLocalDiffeomorph_circleExp (n := ∞)
      (Skein.CircleBand.curve t).im).bijective_mfderiv (by simp)
    refine ContinuousLinearMap.ext fun v => hbij.1 ?_
    rw [← ContinuousLinearMap.comp_apply, ← e2, e3]
    simp
  have him : (Skein.CircleBand.curve t * (2 * Real.pi * Complex.I)).im = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (Skein.CircleBand.curve t).im)
        (Skein.CircleBand.curve t * (2 * Real.pi * Complex.I)).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
    rw [← h2.deriv, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, h3]
    rfl
  -- the velocity of the curve `t ↦ exp (2πit)` does not vanish
  have hc : Skein.CircleBand.curve t ≠ 0 := by
    intro h
    have := Skein.CircleBand.norm_curve t
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  exact mul_ne_zero hc hpi (Complex.ext hre him)

/-- An open subset of the half-cylinder which contains the boundary circle of the disc carries,
in its thickening, the framed link over that circle at height `0` with its vertical framing:
the band of height `[-1, 1]` over the circle. -/
theorem exists_framedLink_halfCylinder_disc
    (U : TopologicalSpace.Opens (EuclideanHalfSpace 1 × Circle))
    (hU : halfCylinderDisc '' sphere 0 1 ⊆ U) :
    ∃ K : Skein.FramedLink (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (U × ℝ),
      Prod.map Subtype.val id '' (K : Set (U × ℝ)) =
        (halfCylinderDisc '' sphere 0 1) ×ˢ Icc (-1 : ℝ) 1 := by
  have hmem : ∀ t : ℝ, halfCylinderDiscCurve t ∈ U := fun t =>
    hU (range_halfCylinderDiscCurve ▸ mem_range_self t)
  let γ : ℝ → U := fun t => ⟨halfCylinderDiscCurve t, hmem t⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff U γ).1 contMDiff_halfCylinderDiscCurve
  have hb : Skein.IsBandFamily (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1 := by
    refine Skein.isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => 0)
      (r := fun _ => 1) (fun _ => one_pos) (fun _ => hγ)
      (fun _ t => Subtype.ext (congrArg halfCylinderDisc (Skein.CircleBand.periodic_curve t)))
      (fun _ t h0 => ?_)
      (fun _ t t' h => Skein.CircleBand.curve_eq_imp (injOn_halfCylinderDisc
        (circleBandCurve_mem_closedBall t) (circleBandCurve_mem_closedBall t')
        (congrArg Subtype.val h)))
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ t => ?_)
    · apply mfderiv_halfCylinderDiscCurve_ne_zero t
      have h1 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1))
          (Subtype.val : U → EuclideanHalfSpace 1 × Circle) (γ t) :=
        (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) γ t :=
        hγ.mdifferentiableAt (by simp)
      have h3 : mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) halfCylinderDiscCurve t =
          (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1))
            (Subtype.val : U → EuclideanHalfSpace 1 × Circle) (γ t)).comp
            (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) γ t) := mfderiv_comp t h1 h2
      rw [h3, h0]
      exact ContinuousLinearMap.comp_zero _
    · refine (Skein.isInteriorPoint_opens_iff (γ t)).2 ?_
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
        Skein.isBoundaryPoint_halfCylinder_iff]
      change ¬ halfLineCoord (halfCylinderDisc (Skein.CircleBand.curve t)).1 = 0
      rw [halfLineCoord_halfCylinderDisc (circleBandCurve_mem_closedBall t)]
      have h : |(Skein.CircleBand.curve t).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (Skein.CircleBand.norm_curve t).le
      linarith [(abs_le.1 h).1]
  refine ⟨⟨Skein.bandSet fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1, 1, _, hb, rfl⟩, ?_⟩
  change Prod.map Subtype.val id ''
    Skein.bandSet (fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1) = _
  rw [Skein.bandSet_verticalBand_const_const (fun _ : Fin 1 => γ) 0 one_pos, iUnion_const,
    prodMap_image_prod, image_id]
  have hr : Subtype.val '' range γ = halfCylinderDisc '' sphere 0 1 := by
    rw [← range_comp]
    exact range_halfCylinderDiscCurve
  rw [hr]
  norm_num

end QuantumRep
