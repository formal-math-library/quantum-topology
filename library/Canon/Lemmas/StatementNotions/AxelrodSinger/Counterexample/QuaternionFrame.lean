/-
The right-invariant frame of the unit quaternions.
-/
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionWessZumino
import Canon.Lemmas.Manifold.SphereTangent
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The right-invariant frame of the unit quaternions

The vector at `x` with coordinates `a` is `a x`, for `a` read as an imaginary quaternion.  Right
translations keep the coordinates, left translation by `g` turns them by the rotation
`a ↦ g a g⁻¹`, and at `1` the adjoint action is this rotation and the bracket is twice the cross
product.

## Main definitions

* `StatementNotions.Berger.rightFrame`: the frame.
* `StatementNotions.Berger.turn`: the rotation `a ↦ g a g⁻¹`.

## Main result

* `StatementNotions.Berger.mlieBracket_rightFrame`: the brackets of right-invariant fields.

This file contains lemmas and auxiliary definitions only.
-/

open Bundle Metric Module Set
open scoped Quaternion Manifold ContDiff RealInnerProductSpace Matrix

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- The unit quaternions. -/
abbrev S3 : Type := sphere (0 : ℍ[ℝ]) 1

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private theorem mk_add (a b : E₃) : (⟨0, (a + b) 0, (a + b) 1, (a + b) 2⟩ : ℍ[ℝ]) =
    ⟨0, a 0, a 1, a 2⟩ + ⟨0, b 0, b 1, b 2⟩ := by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp

private theorem mk_smul (c : ℝ) (a : E₃) : (⟨0, (c • a) 0, (c • a) 1, (c • a) 2⟩ : ℍ[ℝ]) =
    c • (⟨0, a 0, a 1, a 2⟩ : ℍ[ℝ]) := by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp

/-- The imaginary quaternion with given coordinates. -/
def imag : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => ⟨0, a 0, a 1, a 2⟩
      map_add' := mk_add
      map_smul' := mk_smul }

@[simp] theorem re_imag (a : EuclideanSpace ℝ (Fin 3)) : (imag a).re = 0 := rfl

@[simp] theorem imI_imag (a : EuclideanSpace ℝ (Fin 3)) : (imag a).imI = a 0 := rfl

@[simp] theorem imJ_imag (a : EuclideanSpace ℝ (Fin 3)) : (imag a).imJ = a 1 := rfl

@[simp] theorem imK_imag (a : EuclideanSpace ℝ (Fin 3)) : (imag a).imK = a 2 := rfl

/-- The coordinates of the imaginary part of a quaternion. -/
def imagCoord : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q.imI, q.imJ, q.imK]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }

theorem imagCoord_imag (a : EuclideanSpace ℝ (Fin 3)) : imagCoord (imag a) = a := by
  ext i
  fin_cases i <;> rfl

theorem imag_imagCoord {q : ℍ[ℝ]} (hq : q.re = 0) : imag (imagCoord q) = q :=
  Quaternion.ext _ _ hq.symm rfl rfl rfl

/-- A unit quaternion times its conjugate. -/
theorem mul_star_coe (x : S3) : (x : ℍ[ℝ]) * star (x : ℍ[ℝ]) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
    mem_sphere_zero_iff_norm.1 x.2, mul_one, Quaternion.coe_one]

theorem star_mul_coe (x : S3) : star (x : ℍ[ℝ]) * (x : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
    mem_sphere_zero_iff_norm.1 x.2, mul_one, Quaternion.coe_one]

/-- A tangent vector of the sphere as a quaternion. -/
abbrev deriv (x : S3) : TangentSpace (𝓡 3) x →L[ℝ] ℍ[ℝ] :=
  mvfderiv (𝓡 3) (Subtype.val : S3 → ℍ[ℝ]) x

theorem re_deriv_mul_star (x : S3) (v : TangentSpace (𝓡 3) x) :
    (deriv x v * star (x : ℍ[ℝ])).re = 0 := by
  have h : deriv x v ∈ (mvfderiv (𝓡 3) (Subtype.val : S3 → ℍ[ℝ]) x).range :=
    LinearMap.mem_range_self _ v
  rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right,
    Quaternion.inner_def] at h
  have e : ∀ a b : ℍ[ℝ], (a * star b).re = (b * star a).re := fun a b => by
    simp [Quaternion.re_mul]
    ring
  rw [e]
  exact h

/-- The coordinates of a vector at `x` in the right-invariant frame. -/
def rightCoord (x : S3) : TangentSpace (𝓡 3) x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofInjectiveOfFinrankEq
    { toFun := fun v => imagCoord (deriv x v * star (x : ℍ[ℝ]))
      map_add' := fun v w => by simp [add_mul]
      map_smul' := fun c v => by simp }
    (fun v w h => injective_mvfderiv_subtypeVal_sphere x (by
      have h1 : deriv x v * star (x : ℍ[ℝ]) = deriv x w * star (x : ℍ[ℝ]) := by
        rw [← imag_imagCoord (re_deriv_mul_star x v), ← imag_imagCoord (re_deriv_mul_star x w)]
        exact congrArg imag h
      have h2 := congrArg (· * (x : ℍ[ℝ])) h1
      simpa [mul_assoc, star_mul_coe] using h2)) rfl

/-- **The right-invariant frame**: the vector with coordinates `a` at `x` is `a x`. -/
def rightFrame (x : S3) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x :=
  (rightCoord x).symm

theorem deriv_rightFrame (x : S3) (a : EuclideanSpace ℝ (Fin 3)) :
    deriv x (rightFrame x a) = imag a * x := by
  have h : imagCoord (deriv x (rightFrame x a) * star (x : ℍ[ℝ])) = a :=
    (rightCoord x).apply_symm_apply a
  have h1 := congrArg imag h
  rw [imag_imagCoord (re_deriv_mul_star x _)] at h1
  rw [← h1, mul_assoc, star_mul_coe, mul_one]

/-- A vector is determined by its quaternion. -/
theorem ext_deriv {x : S3} {v w : TangentSpace (𝓡 3) x} (h : deriv x v = deriv x w) : v = w :=
  injective_mvfderiv_subtypeVal_sphere x h

theorem mdifferentiableAt_coe (x : S3) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Subtype.val : S3 → ℍ[ℝ]) x :=
  (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero

/-- The derivative of a self-map of the sphere that is linear in the quaternions. -/
theorem deriv_mfderiv {f : S3 → S3} {x : S3} (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f x)
    (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (hL : ∀ y, (f y : ℍ[ℝ]) = L y) (v : TangentSpace (𝓡 3) x) :
    deriv (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) = L (deriv x v) := by
  have h1 := Manifold.mvfderiv_comp_mfderiv (mdifferentiableAt_coe (f x)) hf
  rw [show (Subtype.val : S3 → ℍ[ℝ]) ∘ f = fun y : S3 => L (y : ℍ[ℝ]) from funext hL,
    Manifold.mvfderiv_clm_comp L (mdifferentiableAt_coe x)] at h1
  exact (congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] ℍ[ℝ] => T v) h1).symm

/-- **Right translations keep the coordinates in the right-invariant frame.** -/
theorem mfderiv_mul_right_rightFrame (h x : S3) (a : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (fun y => y * h) x (rightFrame x a) = rightFrame (x * h) a :=
  ext_deriv <| (deriv_mfderiv ((contMDiff_mul_right (I := 𝓡 3) (n := ∞) (a := h)
    x).mdifferentiableAt (by simp)) ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (h : ℍ[ℝ]))
    (fun y => rfl) _).trans <| by
      rw [deriv_rightFrame, deriv_rightFrame]
      exact mul_assoc _ _ _

/-- **The rotation** `a ↦ g a g⁻¹` of three-space. -/
def turn (g : S3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  imagCoord.comp (((ContinuousLinearMap.mul ℝ ℍ[ℝ] (g : ℍ[ℝ])).comp
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (star (g : ℍ[ℝ])))).comp imag)

theorem imag_turn (g : S3) (a : EuclideanSpace ℝ (Fin 3)) :
    imag (turn g a) = g * imag a * star (g : ℍ[ℝ]) := by
  refine (imag_imagCoord ?_).trans (mul_assoc _ _ _).symm
  show ((g : ℍ[ℝ]) * (imag a * star (g : ℍ[ℝ]))).re = 0
  simp
  ring

/-- **Left translations turn the coordinates in the right-invariant frame.** -/
theorem mfderiv_mul_left_rightFrame (g x : S3) (a : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (fun y => g * y) x (rightFrame x a) = rightFrame (g * x) (turn g a) :=
  ext_deriv <| (deriv_mfderiv ((contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := g)
    x).mdifferentiableAt (by simp)) (ContinuousLinearMap.mul ℝ ℍ[ℝ] (g : ℍ[ℝ]))
    (fun y => rfl) _).trans <| by
      rw [deriv_rightFrame, deriv_rightFrame, imag_turn]
      show (g : ℍ[ℝ]) * (imag a * x) = g * imag a * star (g : ℍ[ℝ]) * (g * x)
      rw [mul_assoc _ (star (g : ℍ[ℝ])), ← mul_assoc (star (g : ℍ[ℝ])), star_mul_coe, one_mul,
        mul_assoc]

/-- The derivative at the identity in the right-invariant frame. -/
theorem algebraDeriv_rightFrame (a : EuclideanSpace ℝ (Fin 3)) :
    LieGroup.algebraDeriv (𝓡 3) (Quaternion.unitSphereHom : S3 → ℍ[ℝ])
      (rightFrame (1 : S3) a) = imag a :=
  (deriv_rightFrame 1 a).trans (mul_one _)

/-- The adjoint action in the right-invariant frame at the identity. -/
theorem adjoint_rightFrame (g : S3) (a : EuclideanSpace ℝ (Fin 3)) :
    LieGroup.adjoint (𝓡 3) S3 g (rightFrame (1 : S3) a) = rightFrame (1 : S3) (turn g a) :=
  ext_deriv (x := 1) <| (LieGroup.algebraDeriv_adjoint (𝓡 3) Quaternion.unitSphereHom
    Quaternion.contMDiff_unitSphereHom g _).trans <| by
      rw [algebraDeriv_rightFrame, deriv_rightFrame, imag_turn]
      refine Eq.trans ?_ (mul_one _).symm
      exact congrArg ((g : ℍ[ℝ]) * imag a * ·) (Manifold.coe_inv_unitSphere_quaternion g)

/-- The bracket in the right-invariant frame at the identity is twice the cross product. -/
theorem lie_rightFrame (a b : EuclideanSpace ℝ (Fin 3)) :
    ⁅(rightFrame (1 : S3) a : GroupLieAlgebra (𝓡 3) S3),
        (rightFrame (1 : S3) b : GroupLieAlgebra (𝓡 3) S3)⁆ =
      rightFrame (1 : S3) ((2 : ℝ) • WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)) :=
  ext_deriv (x := 1) <| (LieGroup.algebraDeriv_lie Quaternion.unitSphereHom
    Quaternion.contMDiff_unitSphereHom _ _).trans <| by
      rw [algebraDeriv_rightFrame, algebraDeriv_rightFrame, deriv_rightFrame]
      refine Eq.trans ?_ (mul_one _).symm
      refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [cross_apply] <;> ring

/-- The fields of the right-invariant frame are smooth. -/
theorem contMDiff_rightFrame (a : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x : S3 => (⟨x, rightFrame x a⟩ : TangentBundle (𝓡 3) S3) := by
  have h1 : ContMDiff (𝓡 3) ((𝓡 3).tangent.prod (𝓡 3).tangent) ∞
      fun x : S3 => ((⟨1, rightFrame 1 a⟩ : TangentBundle (𝓡 3) S3),
        (⟨x, 0⟩ : TangentBundle (𝓡 3) S3)) :=
    contMDiff_const.prodMk (contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : S3 → Type))
  have h2 : ContMDiff ((𝓡 3).prod (𝓡 3)).tangent (𝓡 3).tangent ∞
      (tangentMap ((𝓡 3).prod (𝓡 3)) (𝓡 3) fun p : S3 × S3 => p.1 * p.2) :=
    (contMDiff_mul (𝓡 3) ∞).contMDiff_tangentMap (by simp)
  refine ((h2.comp contMDiff_equivTangentBundleProd_symm).comp h1).congr fun x => ?_
  have hd : MDifferentiableAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) (fun p : S3 × S3 => p.1 * p.2) (1, x) :=
    (contMDiff_mul (𝓡 3) ∞ (1, x)).mdifferentiableAt (by simp)
  have h3 : mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) (fun p : S3 × S3 => p.1 * p.2) (1, x)
      (rightFrame 1 a, 0) = rightFrame (1 * x) a := by
    refine (mfderiv_prod_eq_add_apply (p := ((1 : S3), x))
      (v := ((rightFrame 1 a, 0) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
      hd).trans ?_
    refine (congrArg₂ (· + ·) (mfderiv_mul_right_rightFrame x 1 a) (map_zero _)).trans ?_
    exact add_zero _
  show _ = (⟨1 * x, mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) (fun p : S3 × S3 => p.1 * p.2) (1, x)
      (rightFrame 1 a, 0)⟩ : TangentBundle (𝓡 3) S3)
  rw [h3, one_mul]

/-- **The brackets of the right-invariant fields.** -/
theorem mlieBracket_rightFrame (a b : EuclideanSpace ℝ (Fin 3)) (x : S3) :
    VectorField.mlieBracket (𝓡 3) (fun x : S3 => rightFrame x a) (fun x : S3 => rightFrame x b) x =
      rightFrame x ((-2 : ℝ) • WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)) := by
  refine ext_deriv ((Manifold.mfderiv_mlieBracket_apply
    (X := fun (a : EuclideanSpace ℝ (Fin 3)) (x : S3) => rightFrame x a) contMDiff_rightFrame a b
    (contMDiff_coe_sphere (m := ∞)) x).trans ?_)
  have hd : ∀ a : EuclideanSpace ℝ (Fin 3), Manifold.frameDeriv
      (fun (a : EuclideanSpace ℝ (Fin 3)) (x : S3) => rightFrame x a) a (Subtype.val : S3 → ℍ[ℝ]) =
        fun x : S3 => ContinuousLinearMap.mul ℝ ℍ[ℝ] (imag a) (x : ℍ[ℝ]) := fun a =>
    funext fun x => deriv_rightFrame x a
  have hs : ∀ a b : EuclideanSpace ℝ (Fin 3), Manifold.frameDeriv
      (fun (a : EuclideanSpace ℝ (Fin 3)) (x : S3) => rightFrame x a) a
        (fun x : S3 => ContinuousLinearMap.mul ℝ ℍ[ℝ] (imag b) (x : ℍ[ℝ])) x =
          imag b * (imag a * x) := fun a b => by
    have h := congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] ℍ[ℝ] => T (rightFrame x a))
      (Manifold.mvfderiv_clm_comp (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imag b))
        (mdifferentiableAt_coe x))
    exact h.trans (congrArg (imag b * ·) (deriv_rightFrame x a))
  rw [hd, hd, hs, hs, deriv_rightFrame, ← mul_assoc, ← mul_assoc, ← sub_mul]
  refine congrArg (· * (x : ℍ[ℝ])) ?_
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [cross_apply] <;> ring

/-- The inner product of the Lie algebra for which the right-invariant frame is orthonormal. -/
def bilin : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (innerₗ (EuclideanSpace ℝ (Fin 3))).compl₁₂ (rightCoord (1 : S3)).toLinearMap
    (rightCoord (1 : S3)).toLinearMap

theorem bilin_rightFrame (a b : EuclideanSpace ℝ (Fin 3)) :
    bilin (rightFrame (1 : S3) a) (rightFrame (1 : S3) b) = ⟪a, b⟫ :=
  congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => ⟪a, b⟫)
    ((rightCoord (1 : S3)).apply_symm_apply a) ((rightCoord (1 : S3)).apply_symm_apply b)

/-- The circle `e^{iθ}` of unit quaternions. -/
def circle (θ : ℝ) : S3 :=
  ⟨(Real.cos θ : ℍ[ℝ]) + Real.sin θ • imag (EuclideanSpace.single 0 1), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp⟩

theorem coe_circle (θ : ℝ) : (circle θ : ℍ[ℝ]) =
    (Real.cos θ : ℍ[ℝ]) + Real.sin θ • imag (EuclideanSpace.single 0 1) := rfl

theorem circle_zero : circle 0 = 1 := Subtype.ext (by simp [coe_circle])

theorem circle_add (θ η : ℝ) : circle (θ + η) = circle θ * circle η := Subtype.ext <| by
  rw [Metric.unitSphere.coe_mul]
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
    (simp [coe_circle, Real.cos_add, Real.sin_add]; try ring)

end StatementNotions.Berger

end
