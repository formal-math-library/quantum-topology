/-
Shears of the flat torus and turns about a point.
-/
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Shears of the flat torus and turns about a point

The shear that adds `c sin (2 π y) / (2 π)` to one coordinate of the torus `ℝ² / ℤ²`, where `y` is
the other coordinate, fixes the class of the origin, and its differential there is a linear shear.
A composite of three shears turns the tangent plane at the class of the origin by any angle
between `-π` and `π`, and its fourth power by four times that angle.

## Main definitions and results

* `Manifold.FlatTorus.shearDiffeo i c`: the shear of the coordinate `i`;
  `Manifold.FlatTorus.turn a`: the composite of three shears that turns the tangent plane at the
  class of the origin by the angle whose half has the tangent `a`;
  `Manifold.FlatTorus.fullTurn a`: its fourth power.
* `Manifold.FlatTorus.toNumber_mfderiv_fullTurn`: the differential of `fullTurn a` at the class of
  the origin; `Manifold.FlatTorus.contMDiff_fullTurn`: these diffeomorphisms form smooth families;
  `Manifold.FlatTorus.preserves_fullTurn`: they preserve the orientation.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold.FlatTorus

/-- The shear of the plane that adds `c sin (2 π y) / (2 π)` to the coordinate `i`, where `y` is
the other coordinate. -/
def planeShear (i : Fin 2) (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x + (c * (Real.sin (2 * Real.pi * x i.rev) / (2 * Real.pi))) • EuclideanSpace.single i (1 : ℝ)

/-- The other coordinate of the plane is another one. -/
theorem rev_ne (i : Fin 2) : i.rev ≠ i := by
  fin_cases i <;> decide

/-- A shear keeps the other coordinate. -/
theorem planeShear_apply_rev (i : Fin 2) (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeShear i c x i.rev = x i.rev := by
  simp [planeShear, rev_ne i]

/-- The parameters of the shears of one coordinate add up. -/
theorem planeShear_planeShear (i : Fin 2) (c c' : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeShear i c (planeShear i c' x) = planeShear i (c + c') x := by
  rw [planeShear, planeShear_apply_rev, planeShear, planeShear, add_assoc, ← add_smul]
  congr 2
  ring

/-- The shear with parameter zero is the identity. -/
theorem planeShear_zero (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : planeShear i 0 x = x := by
  simp [planeShear]

/-- The shears of the plane fix the origin. -/
theorem planeShear_apply_zero (i : Fin 2) (c : ℝ) : planeShear i c 0 = 0 := by
  simp [planeShear]

/-- The shears of the plane depend smoothly on the parameter and the point. -/
theorem contDiff_planeShear (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeShear i p.1 p.2) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 i.rev :=
    contDiff_euclidean.1 contDiff_snd i.rev
  exact contDiff_snd.add ((contDiff_fst.mul
    ((Real.contDiff_sin.comp (contDiff_const.mul h)).div_const _)).smul contDiff_const)

/-- The linear map that adds `c` times the other coordinate to the coordinate `i`. -/
def linearShear (i : Fin 2) (c : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ _ +
    (c • EuclideanSpace.proj i.rev).smulRight (EuclideanSpace.single i (1 : ℝ))

/-- The value of the linear shear. -/
theorem linearShear_apply (i : Fin 2) (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    linearShear i c v = v + (c * v i.rev) • EuclideanSpace.single i (1 : ℝ) :=
  rfl

/-- A linear shear has determinant one. -/
theorem det_linearShear (i : Fin 2) (c : ℝ) :
    LinearMap.det (linearShear i c : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      1 := by
  have h : (linearShear i c : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      LinearMap.transvection ((c • EuclideanSpace.proj i.rev : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) := by
    ext v j
    rfl
  rw [h, LinearMap.transvection.det]
  simp [rev_ne i]

/-- The derivative of a shear of the plane is a linear shear. -/
theorem hasFDerivAt_planeShear (i : Fin 2) (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (planeShear i c) (linearShear i (c * Real.cos (2 * Real.pi * x i.rev))) x := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x i.rev)
      (EuclideanSpace.proj i.rev : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i.rev : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h2 := (((h1.const_mul (2 * Real.pi)).sin.mul_const (2 * Real.pi)⁻¹).const_mul c).smul_const
    (EuclideanSpace.single i (1 : ℝ))
  have h3 : c • (2 * Real.pi)⁻¹ • Real.cos (2 * Real.pi * x i.rev) • (2 * Real.pi) •
      (EuclideanSpace.proj i.rev : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =
        (c * Real.cos (2 * Real.pi * x i.rev)) • EuclideanSpace.proj i.rev := by
    simp only [smul_smul]
    congr 1
    field_simp
  rw [h3] at h2
  exact (hasFDerivAt_id x).add h2

/-- The shear of the torus covered by the shear of the plane. -/
def shear (i : Fin 2) (c : ℝ) (q : FlatTorus 2) : FlatTorus 2 :=
  proj (planeShear i c (lift q))

/-- The shear of the plane covers the shear of the torus. -/
theorem shear_proj (i : Fin 2) (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shear i c (proj x) = proj (planeShear i c x) := by
  have h := proj_eq_proj_iff.1 (proj_lift (proj x))
  obtain ⟨k, hk⟩ := h i.rev
  have hs : Real.sin (2 * Real.pi * x i.rev) =
      Real.sin (2 * Real.pi * lift (proj x) i.rev) := by
    rw [← Real.sin_add_int_mul_two_pi (2 * Real.pi * lift (proj x) i.rev) k, ← hk]
    congr 1
    ring
  refine (congrArg proj (?_ : planeShear i c (lift (proj x)) = lift (proj x) +
    (planeShear i c x - x))).trans ?_
  · rw [planeShear, planeShear, hs, add_sub_cancel_left]
  · rw [proj_add, proj_lift, ← proj_add, add_sub_cancel]

/-- The parameters of the shears of one coordinate of the torus add up. -/
theorem shear_shear (i : Fin 2) (c c' : ℝ) (q : FlatTorus 2) :
    shear i c (shear i c' q) = shear i (c + c') q := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [shear_proj, shear_proj, shear_proj, planeShear_planeShear]

/-- The shear of the torus with parameter zero is the identity. -/
theorem shear_zero (i : Fin 2) (q : FlatTorus 2) : shear i 0 q = q := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [shear_proj, planeShear_zero]

/-- The shears of the torus depend smoothly on the parameter and the point. -/
theorem contMDiff_shear (i : Fin 2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × FlatTorus 2 => shear i p.1 p.2) := by
  rintro ⟨t, q⟩
  obtain ⟨x, rfl⟩ := proj_surjective q
  have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (Prod.map (id : ℝ → ℝ) (proj : EuclideanSpace ℝ (Fin 2) → FlatTorus 2)) (t, x) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
      (isLocalDiffeomorph_proj ∞ x)
  refine contMDiffAt_of_comp_isLocalDiffeomorphAt
    (j := Prod.map (id : ℝ → ℝ) (proj : EuclideanSpace ℝ (Fin 2) → FlatTorus 2)) (w := (t, x))
    hj ?_
  have h : (fun p : ℝ × FlatTorus 2 => shear i p.1 p.2) ∘
      Prod.map (id : ℝ → ℝ) (proj : EuclideanSpace ℝ (Fin 2) → FlatTorus 2) =
        proj ∘ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeShear i p.1 p.2 :=
    funext fun p => shear_proj i p.1 p.2
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeShear i p.1 p.2) :=
    (contDiff_planeShear i).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  rw [h]
  exact (contMDiff_proj ∞).contMDiffAt.comp _ h2.contMDiffAt

/-- The shear of the torus, as a diffeomorphism. -/
def shearDiffeo (i : Fin 2) (c : ℝ) : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2 where
  toFun := shear i c
  invFun := shear i (-c)
  left_inv q := by rw [shear_shear, neg_add_cancel, shear_zero]
  right_inv q := by rw [shear_shear, add_neg_cancel, shear_zero]
  contMDiff_toFun := (contMDiff_shear i).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_shear i).comp (contMDiff_const.prodMk contMDiff_id)

/-- The shears of the torus preserve the orientation. -/
theorem preserves_shearDiffeo (i : Fin 2) (c : ℝ) :
    (orientation 2).Preserves (orientation 2) (shearDiffeo i c) := fun q => by
  obtain ⟨x, rfl⟩ := proj_surjective q
  exact Orientation.preservesAt_of_det_mfderiv_pos (orientation_toFun (proj x) 0)
    (orientation_toFun (shearDiffeo i c (proj x)) 0)
    (mfderiv_eq_of_forall_proj (shear_proj i c) (hasFDerivAt_planeShear i c x)
      ((shearDiffeo i c).mdifferentiable (by simp) _)) (by
        rw [det_linearShear]
        exact one_pos)

/-- The number `x + i y` of the point `(x, y)` of the plane. -/
abbrev toNumber : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The number of the first coordinate vector is one. -/
theorem toNumber_axis : toNumber (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

/-- The sine `2 a / (1 + a²)` of the angle whose half has the tangent `a`. -/
def sinOfHalf (a : ℝ) : ℝ := 2 * a / (1 + a ^ 2)

/-- The denominator `1 + a²` is not zero. -/
theorem one_add_sq_ne_zero (a : ℝ) : 1 + a ^ 2 ≠ 0 := by positivity

/-- The composite of three shears of the torus, which turns the tangent plane at the class of the
origin by the angle whose half has the tangent `a`. -/
def turn (a : ℝ) : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2 :=
  ((shearDiffeo 0 (-a)).trans (shearDiffeo 1 (sinOfHalf a))).trans (shearDiffeo 0 (-a))

/-- The map of the plane that covers the turn of the torus. -/
def planeTurn (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeShear 0 (-a) (planeShear 1 (sinOfHalf a) (planeShear 0 (-a) x))

/-- The composite of three shears of the plane covers the turn of the torus. -/
theorem turn_proj (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    turn a (proj x) = proj (planeTurn a x) := by
  change shear 0 (-a) (shear 1 (sinOfHalf a) (shear 0 (-a) (proj x))) = _
  rw [shear_proj, shear_proj, shear_proj, planeTurn]

/-- The turn of the plane fixes the origin. -/
theorem planeTurn_zero (a : ℝ) : planeTurn a 0 = 0 := by
  rw [planeTurn, planeShear_apply_zero, planeShear_apply_zero, planeShear_apply_zero]

/-- The multiplier `(1 + a i) / (1 - a i)`, a number of absolute value one. -/
def turnNumber (a : ℝ) : ℂ := (1 + a * Complex.I) / (1 - a * Complex.I)

/-- The denominator `1 - a i` is not zero. -/
theorem one_sub_mul_I_ne_zero (a : ℝ) : (1 - a * Complex.I : ℂ) ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

/-- The derivative at the origin of the turn of the plane. -/
def linearTurn (a : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (linearShear 0 (-a)).comp ((linearShear 1 (sinOfHalf a)).comp (linearShear 0 (-a)))

/-- The derivative at the origin of the turn is the multiplication by `(1 + a i) / (1 - a i)`. -/
theorem toNumber_linearTurn (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    toNumber (linearTurn a v) = turnNumber a * toNumber v := by
  rw [turnNumber, div_mul_eq_mul_div, eq_div_iff (one_sub_mul_I_ne_zero a)]
  have hb : sinOfHalf a * (1 + a ^ 2) = 2 * a := div_mul_cancel₀ _ (one_add_sq_ne_zero a)
  simp only [linearTurn, ContinuousLinearMap.comp_apply, linearShear_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply]
  refine Complex.ext ?_ ?_
  · simp
    ring
  · simp
    linear_combination (v 0 - a * v 1) * hb

/-- The derivative of the turn of the plane at the origin. -/
theorem hasFDerivAt_planeTurn (a : ℝ) : HasFDerivAt (planeTurn a) (linearTurn a) 0 := by
  have h : ∀ (i : Fin 2) (c : ℝ), HasFDerivAt (planeShear i c) (linearShear i c) 0 := fun i c => by
    simpa using hasFDerivAt_planeShear i c 0
  have h1 : HasFDerivAt (fun x => planeShear 1 (sinOfHalf a) (planeShear 0 (-a) x))
      ((linearShear 1 (sinOfHalf a)).comp (linearShear 0 (-a))) 0 :=
    HasFDerivAt.comp (g := planeShear 1 (sinOfHalf a)) 0
      (by rw [planeShear_apply_zero]; exact h 1 _) (h 0 (-a))
  exact HasFDerivAt.comp (g := planeShear 0 (-a)) 0
    (by rw [planeShear_apply_zero, planeShear_apply_zero]; exact h 0 _) h1

/-- The fourth power of the turn of the torus. -/
def fullTurn (a : ℝ) : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2 :=
  ((turn a).trans (turn a)).trans ((turn a).trans (turn a))

/-- The fourth iterate of the turn of the plane covers `fullTurn`. -/
theorem fullTurn_proj (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fullTurn a (proj x) = proj ((planeTurn a)^[4] x) := by
  change turn a (turn a (turn a (turn a (proj x)))) = _
  rw [turn_proj, turn_proj, turn_proj, turn_proj]
  rfl

/-- The diffeomorphisms `fullTurn a` fix the class of the origin. -/
theorem fullTurn_proj_zero (a : ℝ) : fullTurn a (proj 0) = proj 0 := by
  rw [fullTurn_proj, Function.iterate_fixed (planeTurn_zero a)]

/-- The diffeomorphism `fullTurn 0` is the identity. -/
theorem fullTurn_zero : fullTurn 0 = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞ := by
  refine Diffeomorph.ext fun q => ?_
  obtain ⟨x, rfl⟩ := proj_surjective q
  have h : planeTurn 0 = id := funext fun x => by
    simp [planeTurn, sinOfHalf, planeShear_zero]
  rw [fullTurn_proj, h, Function.iterate_id]
  rfl

/-- The differential at the class of the origin of the fourth power of the turn. -/
theorem toNumber_mfderiv_fullTurn (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    toNumber (mfderiv (𝓡 2) (𝓡 2) (fullTurn a) (proj 0) v) = turnNumber a ^ 4 * toNumber v := by
  have h : ∀ n : ℕ, toNumber ((linearTurn a ^ n) v) = turnNumber a ^ n * toNumber v := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_assoc, ← ih]
      exact toNumber_linearTurn a _
  rw [← h, ← mfderiv_eq_of_forall_proj (fullTurn_proj a)
    ((hasFDerivAt_planeTurn a).iterate (planeTurn_zero a) 4)
    ((fullTurn a).mdifferentiable (by simp) _)]
  rfl

/-- The differential of `fullTurn 1` at the class of the origin is the identity: the tangent plane
turns once around while `a` grows from `0` to `1`. -/
theorem mfderiv_fullTurn_one (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡 2) (fullTurn 1) (proj 0) v = v := by
  have h : turnNumber 1 = Complex.I := by
    rw [turnNumber, div_eq_iff (one_sub_mul_I_ne_zero 1)]
    refine Complex.ext ?_ ?_ <;> simp
  refine toNumber.injective ((toNumber_mfderiv_fullTurn 1 v).trans ?_)
  rw [h, Complex.I_pow_four, one_mul]

/-- The diffeomorphisms `fullTurn a` preserve the orientation. -/
theorem preserves_fullTurn (a : ℝ) :
    (orientation 2).Preserves (orientation 2) (fullTurn a) := by
  have h : (orientation 2).Preserves (orientation 2) (turn a) :=
    ((preserves_shearDiffeo 0 _).diffeomorph_trans (preserves_shearDiffeo 1 _)).diffeomorph_trans
      (preserves_shearDiffeo 0 _)
  exact (h.diffeomorph_trans h).diffeomorph_trans (h.diffeomorph_trans h)

/-- The full turns whose parameters depend smoothly on the time form a smooth family. -/
theorem contMDiff_fullTurn {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × FlatTorus 2 => fullTurn (φ p.1) p.2) := by
  have hs : ∀ (i : Fin 2) {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun p : ℝ × FlatTorus 2 => shearDiffeo i (ψ p.1) p.2) := fun i ψ hψ =>
    (contMDiff_shear i).comp ((hψ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hc : ∀ F G : ℝ → FlatTorus 2 → FlatTorus 2,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × FlatTorus 2 => F p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × FlatTorus 2 => G p.1 p.2) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun p : ℝ × FlatTorus 2 => F p.1 (G p.1 p.2)) := fun F G hF hG =>
    hF.comp (contMDiff_fst.prodMk hG)
  have h0 := hs 0 hφ.neg
  have h1 := hs 1 (ψ := fun t => sinOfHalf (φ t)) ((contDiff_const.mul hφ).div
    (contDiff_const.add (hφ.pow 2)) fun t => one_add_sq_ne_zero (φ t))
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × FlatTorus 2 => turn (φ p.1) p.2) := by
    have h := hc (fun t => shearDiffeo 0 (-φ t))
      (fun t q => shearDiffeo 1 (sinOfHalf (φ t)) (shearDiffeo 0 (-φ t) q)) h0
      (hc (fun t => shearDiffeo 1 (sinOfHalf (φ t))) (fun t => shearDiffeo 0 (-φ t)) h1 h0)
    exact h
  have h3 := hc (fun t => turn (φ t)) (fun t => turn (φ t)) h2 h2
  exact hc (fun t q => turn (φ t) (turn (φ t) q)) (fun t q => turn (φ t) (turn (φ t) q)) h3 h3

/-- The diffeomorphisms `fullTurn (1 - t)` form a smooth family of orientation-preserving
diffeomorphisms that fix the class of the origin, from `fullTurn 1`, at time `0`, to the identity,
at time `1`. -/
theorem exists_family_fullTurn :
    ∃ F : ℝ → (FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2),
      (∀ t, (orientation 2).Preserves (orientation 2) (F t) ∧ F t (proj 0) = proj 0) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × FlatTorus 2 => F p.1 p.2) ∧
          F 0 = fullTurn 1 ∧ F 1 = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞ :=
  ⟨fun t => fullTurn (1 - t), fun _ => ⟨preserves_fullTurn _, fullTurn_proj_zero _⟩,
    contMDiff_fullTurn (φ := fun t => 1 - t) (contDiff_const.sub contDiff_id),
    congrArg fullTurn (sub_zero 1), (congrArg fullTurn (sub_self 1)).trans fullTurn_zero⟩

end Manifold.FlatTorus
