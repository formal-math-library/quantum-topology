/-
The orienting number of a clean point read in a family of charts.
-/
import Canon.TopologicalTheories.SkeinFloer.LagrangianPair
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Kappa.Determinant
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The orienting number in a chart

Let `v` be a frame of the intersection at a critical point of a chart, completed by `u` to one of
the first Lagrangian and by `w` to one of the second.  The number
`ν² = fstVolume (v, u) * sndVolume (v, w) / det (form (uᵢ, wⱼ))` is expressed by the square roots
`Y` of the Hessian, the volume `J₁` of the coordinate vectors on the graph and the projection
ratio, so that `ε = cᵐ ν det [Y; W] / (r J₁)`, `c² = -2`, `r² = θ`, is a sign.

## Main results

* `FarTopology.SkeinFloer.ChartFamily.volume_mul_volume_mul_det_sq`: the identity.
* `FarTopology.SkeinFloer.ChartFamily.orientation_sq_eq_one`: the square of the sign.
-/

open Matrix

noncomputable section

namespace FarTopology.SkeinFloer

/-- An alternating form on vectors given by a matrix of coefficients. -/
theorem alternatingMap_apply_matrix {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] R) (a : (Fin n → R) →ₗ[R] M) (C : Matrix (Fin n) (Fin n) R) :
    f (fun j => a (C.col j)) = C.det * f (fun j => a (Pi.single j 1)) := by
  have h := congrArg (fun F : (Fin n → R) [⋀^Fin n]→ₗ[R] R => F C.col)
    ((f.compLinearMap a).eq_smul_basis_det (Pi.basisFun R (Fin n)))
  simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply, smul_eq_mul,
    Pi.basisFun_apply] at h
  rw [h, mul_comm, Pi.basisFun_det]
  congr 1
  exact det_transpose C

namespace ChartFamily

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}
  (c : ChartFamily L)

/-- The derivative of a chart along the zero section. -/
def fstTangent (z : c.crit) : Coord L.halfDim →ₗ[ℂ] V :=
  (fderiv ℂ c.map (z.1.1.1, z.1.1.2, 0)).toLinearMap ∘ₗ
    LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _

/-- The second derivative of the generating function in the coordinates. -/
def hessian (z : c.crit) : Matrix (Fin L.halfDim) (Fin L.halfDim) ℂ :=
  LinearMap.toMatrix' ((fderiv ℂ (coordGradient c.gen) z.1.1).toLinearMap ∘ₗ LinearMap.inr ℂ _ _)

/-- The derivative of a chart along the graph. -/
def sndTangent (z : c.crit) : Coord L.halfDim →ₗ[ℂ] V :=
  (fderiv ℂ c.map (z.1.1.1, z.1.1.2, 0)).toLinearMap ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ
    LinearMap.prod LinearMap.id (Matrix.toLin' (c.hessian z))

/-- The derivative along the zero section, evaluated. -/
theorem fstTangent_apply (z : c.crit) (a : Coord L.halfDim) :
    c.fstTangent z a = fderiv ℂ c.map (z.1.1.1, z.1.1.2, 0) (0, a, 0) := rfl

/-- The derivative along the graph, evaluated. -/
theorem sndTangent_apply (z : c.crit) (a : Coord L.halfDim) :
    c.sndTangent z a = fderiv ℂ c.map (z.1.1.1, z.1.1.2, 0) (0, a, c.hessian z *ᵥ a) := rfl

/-- The second derivative, evaluated. -/
theorem hessian_mulVec (z : c.crit) (a : Coord L.halfDim) :
    c.hessian z *ᵥ a = fderiv ℂ (coordGradient c.gen) z.1.1 (0, a) := by
  rw [hessian, LinearMap.toMatrix'_mulVec]
  rfl

/-- The two derivatives agree on the kernel of the second derivative. -/
theorem sndTangent_eq_fstTangent {z : c.crit} {a : Coord L.halfDim}
    (ha : c.hessian z *ᵥ a = 0) : c.sndTangent z a = c.fstTangent z a := by
  rw [sndTangent_apply, fstTangent_apply, ha]

/-- The volume of the coordinate vectors of the zero section. -/
def fstJacobian (z : c.crit) : ℂ :=
  L.fstVolume (c.map (z.1.1.1, z.1.1.2, 0)) fun j => c.fstTangent z (Pi.single j 1)

/-- The volume of the coordinate vectors of the graph. -/
def sndJacobian (z : c.crit) : ℂ :=
  L.sndVolume (c.map (z.1.1.1, z.1.1.2, 0)) fun j => c.sndTangent z (Pi.single j 1)

/-- The projection ratio at a critical point is the quotient of the two volumes. -/
theorem projectionRatio_crit (z : c.crit) :
    projectionRatio L c.map c.gen z.1.1 = c.fstJacobian z / c.sndJacobian z := by
  simp only [projectionRatio, fstJacobian, sndJacobian, fstTangent_apply, sndTangent_apply,
    hessian_mulVec, z.2]

/-- The form between the tangent vectors of the two Lagrangians. -/
theorem form_fstTangent_sndTangent (z : c.crit) (a b : Coord L.halfDim) :
    L.form (c.map (z.1.1.1, z.1.1.2, 0)) (c.fstTangent z a) (c.sndTangent z b) =
      -(a ⬝ᵥ c.hessian z *ᵥ b) := by
  rw [fstTangent_apply, sndTangent_apply]
  rw [c.form_eq _ z.1.2 (a, 0) (b, c.hessian z *ᵥ b)]
  simp [dotProduct, mul_comm]

variable {k m : ℕ} (e : Fin L.halfDim ≃ Fin m ⊕ Fin k) (z : c.crit)
  {Y : Matrix (Fin m) (Fin L.halfDim) ℂ} {W : Matrix (Fin k) (Fin L.halfDim) ℂ}
  {Vm : Matrix (Fin L.halfDim) (Fin k) ℂ} {U U' : Matrix (Fin L.halfDim) (Fin m) ℂ}

/-- **The orienting number in a chart.** -/
theorem volume_mul_volume_mul_det_sq (hH : c.hessian z = (2 : ℂ) • (Yᵀ * Y))
    (hYV : Y * Vm = 0) (hW : W * Vm = 1) :
    L.fstVolume (c.map (z.1.1.1, z.1.1.2, 0))
          (fun i => Sum.elim (fun j => c.fstTangent z (U.col j))
            (fun j => c.fstTangent z (Vm.col j)) (e i)) *
        L.sndVolume (c.map (z.1.1.1, z.1.1.2, 0))
          (fun i => Sum.elim (fun j => c.sndTangent z (U'.col j))
            (fun j => c.fstTangent z (Vm.col j)) (e i)) *
        ((-2) ^ m * ((fromRows Y W).submatrix e id).det ^ 2) =
      c.fstJacobian z * c.sndJacobian z *
        (Matrix.of fun i j => L.form (c.map (z.1.1.1, z.1.1.2, 0))
          (c.fstTangent z (U.col i)) (c.sndTangent z (U'.col j))).det := by
  have hk : ∀ j, c.hessian z *ᵥ Vm.col j = 0 := fun j => by
    have h : c.hessian z * Vm = 0 := by
      rw [hH, Matrix.smul_mul, Matrix.mul_assoc, hYV, Matrix.mul_zero, smul_zero]
    exact funext fun i => congrFun (congrFun h i) j
  have hv0 : (fun i => Sum.elim (fun j => c.fstTangent z (U.col j))
      (fun j => c.fstTangent z (Vm.col j)) (e i)) =
      fun i => c.fstTangent z (((fromCols U Vm).submatrix id e).col i) := by
    funext i
    change _ = c.fstTangent z fun l => fromCols U Vm l (e i)
    rcases e i with j | j <;> rfl
  have hv1 : (fun i => Sum.elim (fun j => c.sndTangent z (U'.col j))
      (fun j => c.fstTangent z (Vm.col j)) (e i)) =
      fun i => c.sndTangent z (((fromCols U' Vm).submatrix id e).col i) := by
    funext i
    change _ = c.sndTangent z fun l => fromCols U' Vm l (e i)
    rcases e i with j | j
    · rfl
    · exact (c.sndTangent_eq_fstTangent (hk j)).symm
  have hform : (Matrix.of fun i j => L.form (c.map (z.1.1.1, z.1.1.2, 0))
      (c.fstTangent z (U.col i)) (c.sndTangent z (U'.col j))) =
      (-2 : ℂ) • ((Y * U)ᵀ * (Y * U')) := by
    have h : (Matrix.of fun i j => L.form (c.map (z.1.1.1, z.1.1.2, 0))
        (c.fstTangent z (U.col i)) (c.sndTangent z (U'.col j))) =
        -(Uᵀ * (c.hessian z * U')) := by
      ext i j
      rw [of_apply, form_fstTangent_sndTangent]
      rfl
    rw [h, hH, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, neg_smul]
    simp only [Matrix.mul_assoc]
  have h0 := det_rows_mul_det_cols e (W := W) (U := U) hYV
  have h1 := det_rows_mul_det_cols e (W := W) (U := U') hYV
  rw [hW, det_one, mul_one] at h0 h1
  rw [hv0, hv1, alternatingMap_apply_matrix, alternatingMap_apply_matrix, hform, det_smul,
    det_mul, det_transpose, Fintype.card_fin, ← h0, ← h1]
  simp only [fstJacobian, sndJacobian]
  ring

/-- **The orientation is a sign.** With `ν² = fstVolume * sndVolume / det form`, `r² = θ` and
`a² = -2` the number `aᵐ ν det [Y; W] / (r J₁)` squares to one. -/
theorem orientation_sq_eq_one (hH : c.hessian z = (2 : ℂ) • (Yᵀ * Y))
    (hYV : Y * Vm = 0) (hW : W * Vm = 1)
    (hdet : (Matrix.of fun i j => L.form (c.map (z.1.1.1, z.1.1.2, 0))
      (c.fstTangent z (U.col i)) (c.sndTangent z (U'.col j))).det ≠ 0)
    {ν r a : ℂ}
    (hν : ν ^ 2 = L.fstVolume (c.map (z.1.1.1, z.1.1.2, 0))
          (fun i => Sum.elim (fun j => c.fstTangent z (U.col j))
            (fun j => c.fstTangent z (Vm.col j)) (e i)) *
        L.sndVolume (c.map (z.1.1.1, z.1.1.2, 0))
          (fun i => Sum.elim (fun j => c.sndTangent z (U'.col j))
            (fun j => c.fstTangent z (Vm.col j)) (e i)) /
        (Matrix.of fun i j => L.form (c.map (z.1.1.1, z.1.1.2, 0))
          (c.fstTangent z (U.col i)) (c.sndTangent z (U'.col j))).det)
    (hr : r ^ 2 = projectionRatio L c.map c.gen z.1.1) (ha : a ^ 2 = -2) :
    (a ^ m * ν * ((fromRows Y W).submatrix e id).det / (r * c.sndJacobian z)) ^ 2 = 1 := by
  have hθ := c.ratio_ne_zero z.1.1 z.1.2
  have hθ' := projectionRatio_crit c z
  rw [hθ'] at hr hθ
  have hJ0 : c.fstJacobian z ≠ 0 := fun h => hθ (by rw [h, zero_div])
  have hJ1 : c.sndJacobian z ≠ 0 := fun h => hθ (by rw [h, div_zero])
  have key := c.volume_mul_volume_mul_det_sq e z (U := U) (U' := U') hH hYV hW
  rw [div_pow, mul_pow, mul_pow, mul_pow, hν, hr, ← pow_mul, mul_comm m 2, pow_mul, ha]
  field_simp
  linear_combination key

end ChartFamily

end FarTopology.SkeinFloer

end
