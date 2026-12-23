/-
Rotations of the unit sphere, the standard surface of genus zero, about its first axis.
-/
import Canon.Lemmas.Surface.StandardSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotations of the standard sphere

The standard surface of genus zero is the unit sphere of `ℝ³`.  Every rotation about the first
coordinate axis maps it to itself, preserving its orientation, and the rotations by the angles
`π (1 - t)` join the half turn `(x, y, z) ↦ (x, -y, -z)` to the identity through a family that
is smooth in the time `t` and the point together.  So on the sphere, unlike on the standard
surfaces of positive genus, the half turn is isotopic to the identity.

## Main definitions and statements

* `Surface.rotAxis θ`: the rotation of `ℝ³` by the angle `θ` about the first axis.
* `Surface.sphereRot θ`: its restriction to the sphere `Surface.standard 0`.
* `Surface.preserves_sphereRot`: the restriction preserves the orientation.
* `Surface.contMDiff_sphereRot_prod`: smoothness in time and point together.
* `Surface.exists_smooth_isotopy_standardHalfTurn_zero`: the isotopy from the half turn to the
  identity.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The rotation of `ℝ³` by the angle `θ` about the first coordinate axis, as a linear map. -/
def rotAxisLinear (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[q 0, Real.cos θ * q 1 - Real.sin θ * q 2, Real.sin θ * q 1 + Real.cos θ * q 2]
  map_add' p q := by
    ext i
    fin_cases i
    · simp
    · simp
      ring
    · simp
      ring
  map_smul' c q := by
    ext i
    fin_cases i
    · simp
    · simp
      ring
    · simp
      ring

theorem rotAxisLinear_apply (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    rotAxisLinear θ q =
      !₂[q 0, Real.cos θ * q 1 - Real.sin θ * q 2, Real.sin θ * q 1 + Real.cos θ * q 2] :=
  rfl

/-- Rotations about the same axis compose by adding the angles. -/
theorem rotAxisLinear_comp (a b : ℝ) :
    rotAxisLinear a ∘ₗ rotAxisLinear b = rotAxisLinear (a + b) := by
  ext q i
  fin_cases i
  · simp [rotAxisLinear_apply]
  · simp [rotAxisLinear_apply, Real.cos_add, Real.sin_add]
    ring
  · simp [rotAxisLinear_apply, Real.cos_add, Real.sin_add]
    ring

/-- The rotation by the angle zero is the identity. -/
theorem rotAxisLinear_zero : rotAxisLinear 0 = LinearMap.id := by
  ext q i
  fin_cases i <;> simp [rotAxisLinear_apply]

/-- Rotations preserve the norm. -/
theorem norm_rotAxisLinear (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    ‖rotAxisLinear θ q‖ = ‖q‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, rotAxisLinear_apply]
  simp
  linear_combination (q 1 ^ 2 + q 2 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The rotation of `ℝ³` by the angle `θ` about the first coordinate axis, as a linear
isometry. -/
def rotAxis (θ : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv := LinearEquiv.ofLinearMap (rotAxisLinear θ) (rotAxisLinear (-θ))
    (by rw [rotAxisLinear_comp, add_neg_cancel, rotAxisLinear_zero])
    (by rw [rotAxisLinear_comp, neg_add_cancel, rotAxisLinear_zero])
  norm_map' := norm_rotAxisLinear θ

theorem rotAxis_apply (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    rotAxis θ q =
      !₂[q 0, Real.cos θ * q 1 - Real.sin θ * q 2, Real.sin θ * q 1 + Real.cos θ * q 2] :=
  rfl

/-- A rotation about an axis is the square of the rotation by half the angle, so its determinant
is positive. -/
theorem det_rotAxis_pos (θ : ℝ) :
    0 < LinearMap.det ((rotAxis θ).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) := by
  have h1 : ((rotAxis θ).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) = ((rotAxis (θ / 2)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
        ((rotAxis (θ / 2)).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 3)) := by
    show rotAxisLinear θ = rotAxisLinear (θ / 2) ∘ₗ rotAxisLinear (θ / 2)
    rw [rotAxisLinear_comp, add_halves]
  rw [h1, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' (rotAxis (θ / 2)).toLinearEquiv).ne_zero

/-- The equation of the unit sphere, the standard surface of genus zero, is invariant under the
rotations about the first axis. -/
theorem defect_zero_rotAxis (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    StandardModel.defect 0 (rotAxis θ q) = StandardModel.defect 0 q := by
  simp only [StandardModel.defect, StandardModel.profile, rotAxis_apply, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one]
  simp
  linear_combination (q 1 ^ 2 + q 2 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The rotations about the first axis by the angles `π (1 - t)` depend smoothly on the time `t`
and the point together. -/
theorem contDiff_rotAxis :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => rotAxis (Real.pi * (1 - p.1)) p.2 := by
  rw [contDiff_euclidean]
  have h0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      Real.cos (Real.pi * (1 - p.1)) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.sub contDiff_fst))
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      Real.sin (Real.pi * (1 - p.1)) :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.sub contDiff_fst))
  intro i
  fin_cases i
  · simpa [rotAxis_apply] using h0
  · simpa [rotAxis_apply] using (hc.mul h1).sub (hs.mul h2)
  · simpa [rotAxis_apply] using (hs.mul h1).add (hc.mul h2)

/-- The rotation of the unit sphere `standard 0` by the angle `θ` about the first axis. -/
def sphereRot (θ : ℝ) : standard 0 ≃ₜ standard 0 :=
  standardSymm 0 (rotAxis θ) (defect_zero_rotAxis θ)

/-- The rotation of the sphere by the angle `θ` is
`(x, y, z) ↦ (x, cos θ · y - sin θ · z, sin θ · y + cos θ · z)`. -/
theorem sphereRot_val (θ : ℝ) (x : standard 0) :
    (sphereRot θ x : EuclideanSpace ℝ (Fin 3)) = !₂[(x : EuclideanSpace ℝ (Fin 3)) 0,
      Real.cos θ * (x : EuclideanSpace ℝ (Fin 3)) 1 -
        Real.sin θ * (x : EuclideanSpace ℝ (Fin 3)) 2,
      Real.sin θ * (x : EuclideanSpace ℝ (Fin 3)) 1 +
        Real.cos θ * (x : EuclideanSpace ℝ (Fin 3)) 2] := rfl

/-- The rotations of the sphere are smooth. -/
theorem contMDiff_sphereRot (θ : ℝ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (sphereRot θ) :=
  contMDiff_standardSymm 0 _ _

/-- The inverses of the rotations of the sphere are smooth. -/
theorem contMDiff_sphereRot_symm (θ : ℝ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (sphereRot θ).symm :=
  contMDiff_standardSymm_symm 0 _ _

/-- The rotations of the sphere preserve its orientation by the outward normal. -/
theorem preserves_sphereRot (θ : ℝ) :
    (standardOrientation 0).Preserves (standardOrientation 0) (sphereRot θ) :=
  preserves_standardSymm_of_det_pos 0 _ _ (det_rotAxis_pos θ)

/-- The rotation of the sphere by the angle `π` is the half turn. -/
theorem sphereRot_pi : sphereRot Real.pi = standardHalfTurn 0 := by
  ext z : 1
  apply Subtype.ext
  rw [sphereRot_val, standardHalfTurn_val]
  simp

/-- The rotation of the sphere by the angle zero is the identity. -/
theorem sphereRot_zero : sphereRot 0 = Homeomorph.refl (standard 0) := by
  ext z : 1
  apply Subtype.ext
  rw [sphereRot_val]
  ext i
  fin_cases i <;> simp

/-- The rotations of the sphere by the angles `π (1 - t)` depend smoothly on the time `t` and
the point together. -/
theorem contMDiff_sphereRot_prod :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × standard 0 => sphereRot (Real.pi * (1 - p.1)) p.2 := by
  refine contMDiff_standard_of_comp_val 0 ?_
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × standard 0 => (p.1, (p.2 : EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_fst.prodMk_space ((contMDiff_standard_val 0).comp contMDiff_snd)
  have h3 := contDiff_rotAxis.comp_contMDiff h2
  exact h3

/-- **On the sphere the half turn is isotopic to the identity.**  There is a family `F t` of
orientation-preserving diffeomorphisms of the sphere `standard 0`, smooth in the time `t` and
the point together, with `F 0` the half turn and `F 1` the identity: the rotations by the angles
`π (1 - t)` about the axis of the half turn. -/
theorem exists_smooth_isotopy_standardHalfTurn_zero :
    ∃ F : ℝ → standard 0 ≃ₜ standard 0,
      (∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (F t) ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ (F t).symm ∧
        (standardOrientation 0).Preserves (standardOrientation 0) (F t)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × standard 0 => F p.1 p.2) ∧
      F 0 = standardHalfTurn 0 ∧ F 1 = Homeomorph.refl (standard 0) := by
  refine ⟨fun t => sphereRot (Real.pi * (1 - t)), fun t => ⟨contMDiff_sphereRot _,
    contMDiff_sphereRot_symm _, preserves_sphereRot _⟩, contMDiff_sphereRot_prod, ?_, ?_⟩
  · show sphereRot (Real.pi * (1 - 0)) = standardHalfTurn 0
    rw [sub_zero, mul_one, sphereRot_pi]
  · show sphereRot (Real.pi * (1 - 1)) = Homeomorph.refl (standard 0)
    rw [sub_self, mul_zero, sphereRot_zero]

end Surface
