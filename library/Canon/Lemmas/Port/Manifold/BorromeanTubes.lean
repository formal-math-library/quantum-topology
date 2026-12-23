import Canon.Lemmas.Port.Manifold.Curve.Class
import Canon.Lemmas.Port.Manifold.Tube.Reparametrisation
import Canon.Lemmas.Port.Manifold.Unknot.SeifertTube
import Canon.Lemmas.Port.Manifold.Unknot.Tube
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Tubes about affine images of the unit circle

Squeezed affine images of the tube about the unit circle are Seifert-framed tubes. Six of them,
about the Borromean ellipses and the circles linking these, are disjoint. With one turn more of
the framing such a tube is no longer Seifert framed.
-/

noncomputable section

namespace Port.BorromeanTubes

open Port Topology Module Set Function
open Port.UnknotTube (V knot tube lift coord den den_pos)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

/-! ### Tubes about affine images of the unit circle -/

/-- The plane squeezed into the open disc of radius `δ`. -/
def squeeze (δ : ℝ) (w : ℂ) : ℂ := δ • OpenPartialHomeomorph.univUnitBall w

theorem norm_squeeze_lt {δ : ℝ} (hδ : 0 < δ) (w : ℂ) : ‖squeeze δ w‖ < δ := by
  have h : ‖OpenPartialHomeomorph.univUnitBall w‖ < 1 :=
    mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w))
  rw [squeeze, norm_smul, Real.norm_of_nonneg hδ.le]
  exact (mul_lt_mul_of_pos_left h hδ).trans_eq (mul_one δ)

theorem isLocalDiffeomorph_squeeze {δ : ℝ} (hδ : δ ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (squeeze δ) := fun w => by
  have hball : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) w :=
    ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
       open_source := isOpen_univ
       open_target := Metric.isOpen_ball
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn },
      mem_univ _, fun _ _ ↦ rfl⟩
  exact hball.comp _ _
    ((LinearEquiv.smulOfUnit (Units.mk0 δ hδ) : ℂ ≃ₗ[ℝ] ℂ).toContinuousLinearEquiv
      |>.toDiffeomorph.isLocalDiffeomorph _)

theorem injective_squeeze {δ : ℝ} (hδ : δ ≠ 0) : Injective (squeeze δ) := fun _ _ h =>
  OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
    (smul_right_injective ℂ hδ h)

theorem squeeze_zero (δ : ℝ) : squeeze δ 0 = 0 := by
  simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply_zero]

/-- The tube about the image of the unit circle under an affine map, with disc factor squeezed. -/
def affineTube (δ : ℝ) (b : V) (A : V ≃L[ℝ] V) (p : Circle × ℂ) : V :=
  b + A (tube (p.1, squeeze δ p.2))

section AffineTube

variable {δ : ℝ} (hδ : 0 < δ) (b : V) (A : V ≃L[ℝ] V)

/-- The squeezing of the disc factor in coordinates. -/
def squeezeCoord (δ : ℝ) (v : V) : V :=
  !₂[v 0, δ * ((√(1 + (v 1 ^ 2 + v 2 ^ 2)))⁻¹ * v 1),
    δ * ((√(1 + (v 1 ^ 2 + v 2 ^ 2)))⁻¹ * v 2)]

/-- The derivative of the squeezing at the origin. -/
def diagonal (δ : ℝ) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, δ * v 1, δ * v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

theorem det_diagonal (δ : ℝ) : LinearMap.det (diagonal δ).toLinearMap = δ ^ 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [diagonal, LinearMap.toMatrix_apply, sq]

theorem hasFDerivAt_squeezeCoord (δ : ℝ) : HasFDerivAt (squeezeCoord δ) (diagonal δ) 0 := by
  have hc : ∀ i : Fin 3, HasFDerivAt (fun v : V => v i) (coord i) 0 := fun i =>
    (coord i).hasFDerivAt
  have hsq := ((((hc 1).pow 2).add ((hc 2).pow 2)).const_add 1).sqrt (by simp)
  have hs := (hasDerivAt_inv (𝕜 := ℝ) (x := √(1 + ((0 : V) 1 ^ 2 + (0 : V) 2 ^ 2)))
    (by simp)).comp_hasFDerivAt (0 : V) hsq
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · simp [squeezeCoord]
    exact (hc 0).congr_fderiv (by ext v; simp [diagonal])
  · simp [squeezeCoord]
    exact ((hs.mul (hc 1)).const_mul δ).congr_fderiv (by ext v; simp [diagonal])
  · simp [squeezeCoord]
    exact ((hs.mul (hc 2)).const_mul δ).congr_fderiv (by ext v; simp [diagonal])

end AffineTube

/-- Points near the unit circle of the horizontal plane. -/
def nearCircle : Set V :=
  {q | 9 / 10 < q 0 ^ 2 + q 1 ^ 2 ∧ q 0 ^ 2 + q 1 ^ 2 < 11 / 10 ∧ -1 / 20 < q 2 ∧ q 2 < 1 / 20}

/-! ### The standard tubes -/

/-- The linear map carrying the unit circle to the ellipse of a cyclic shift. -/
def ellipseMap (j : Fin 3) : V ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 fun i => if i = j then 2 * v 0 else if i = j + 1 then v 1
        else v 2
      invFun := fun p => !₂[p j / 2, p (j + 1), p (j + 2)]
      map_add' := fun v w => by ext i; simp; split_ifs <;> ring
      map_smul' := fun c v => by ext i; simp; split_ifs <;> ring
      left_inv := fun v => by ext i; fin_cases i <;> fin_cases j <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> fin_cases j <;> simp <;> ring }

/-- The linear map carrying the unit circle to a leaf about the origin. -/
def leafMap (j : Fin 3) : V ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 fun i => if i = j then v 1 / 2 else if i = j + 1 then v 2 / 2
        else v 0 / 2
      invFun := fun p => !₂[2 * p (j + 2), 2 * p j, 2 * p (j + 1)]
      map_add' := fun v w => by ext i; simp; split_ifs <;> ring
      map_smul' := fun c v => by ext i; simp; split_ifs <;> ring
      left_inv := fun v => by ext i; fin_cases i <;> fin_cases j <;> simp <;> ring
      right_inv := fun p => by ext i; fin_cases i <;> fin_cases j <;> simp }

/-- The linear part of the map to a component. -/
def componentMap : Bool × Fin 3 → (V ≃L[ℝ] V)
  | (false, j) => ellipseMap j
  | (true, j) => leafMap j

/-- The centre of a component. -/
def componentCentre : Bool × Fin 3 → V
  | (false, _) => 0
  | (true, j) => EuclideanSpace.single j 2

set_option maxHeartbeats 1600000 in
-- thirty pairs of curves, each separated by its own polynomial inequality

/-! ### A wrong framing -/

/-- One turn of the disc factor for each turn of the circle. -/
def shear : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1, p.2 * (p.1 : ℂ))
  invFun p := (p.1, p.2 * ((p.1⁻¹ : Circle) : ℂ))
  left_inv p := Prod.ext rfl (by dsimp only; rw [mul_assoc, ← Circle.coe_mul]; simp)
  right_inv p := Prod.ext rfl (by dsimp only; rw [mul_assoc, ← Circle.coe_mul]; simp)
  contMDiff_toFun := contMDiff_fst.prodMk <|
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      (contMDiff_snd.prodMk_space ((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst))
  contMDiff_invFun := contMDiff_fst.prodMk <|
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      (contMDiff_snd.prodMk_space ((contMDiff_coe_sphere (n := 1)).comp
        ((contMDiff_id (I := 𝓡 1) (M := Circle)).inv.comp contMDiff_fst)))

theorem shear_apply (p : Circle × ℂ) : shear p = (p.1, p.2 * (p.1 : ℂ)) := rfl

/-- The turn in coordinates. -/
def shearCoord (v : V) : V :=
  !₂[v 0, v 1 * Real.cos (v 0) - v 2 * Real.sin (v 0),
    v 1 * Real.sin (v 0) + v 2 * Real.cos (v 0)]

/-- The derivative of the turn. -/
def shearDeriv (v : V) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[w 0,
        w 1 * Real.cos (v 0) - w 2 * Real.sin (v 0) -
          w 0 * (v 1 * Real.sin (v 0) + v 2 * Real.cos (v 0)),
        w 1 * Real.sin (v 0) + w 2 * Real.cos (v 0) +
          w 0 * (v 1 * Real.cos (v 0) - v 2 * Real.sin (v 0))]
      map_add' := fun w u => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r w => by ext i; fin_cases i <;> simp <;> ring }

end Port.BorromeanTubes

end
