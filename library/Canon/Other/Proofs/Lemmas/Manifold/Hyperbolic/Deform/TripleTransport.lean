import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FluxInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameAction

/-!
# Transport of one- and two-forms in the frame

An isometry moves a one-form in the frame by its transport of the fibre and the rotation of the
frame, and a two-form, indexed by the missing direction, by the same map times the determinant of
the rotation.

## Main results

* `Canon.EquivariantForm.isTransport_oneTransport`
* `Canon.EquivariantForm.isTransport_twoTransport`
-/

noncomputable section

open InnerProductSpace Topology
open scoped RealInnerProductSpace ContDiff

namespace Canon.EquivariantForm

open UpperHalfSpace3

/-- The matrix of the rotation of the frame. -/
def rotationMatrix (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (v : Space) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun b c => frameRotation γ v (EuclideanSpace.single c 1) b

/-- The transport of a one-form in the frame. -/
def oneTransport (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (v : Space) : Triple →L[ℝ] Triple :=
  tripleOf fun b => ∑ c, rotationMatrix γ v b c • (fibreTransport γ v).comp (component c)

/-- The transport of a two-form in the frame. -/
def twoTransport (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (v : Space) : Triple →L[ℝ] Triple :=
  (rotationMatrix γ v).det • oneTransport γ v

/-- The components of a transported one-form. -/
theorem oneTransport_apply (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (v : Space) (V : Triple)
    (b : Fin 3) :
    oneTransport γ v V b = ∑ c, rotationMatrix γ v b c • fibreTransport γ v (V c) := by
  simp [oneTransport]

/-- The columns of the rotation are orthonormal. -/
theorem transpose_mul_rotationMatrix (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}
    (hv : v ∈ upperHalf) : (rotationMatrix γ v).transpose * rotationMatrix γ v = 1 := by
  ext c d
  simpa [Matrix.mul_apply, Matrix.one_apply, rotationMatrix] using sum_frameRotation_mul γ hv c d

/-- The determinant of the rotation is a sign. -/
theorem det_rotationMatrix_mul_self (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}
    (hv : v ∈ upperHalf) : (rotationMatrix γ v).det * (rotationMatrix γ v).det = 1 := by
  have h := congrArg Matrix.det (transpose_mul_rotationMatrix γ hv)
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h

/-- Rotations compose as matrices. -/
theorem rotationMatrix_mul (γ δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}
    (hv : v ∈ upperHalf) :
    rotationMatrix (γ * δ) v = rotationMatrix γ (chartMap δ v) * rotationMatrix δ v := by
  ext b c
  simp only [rotationMatrix, Matrix.of_apply, Matrix.mul_apply, frameRotation_mul γ δ hv,
    ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr
    (frameRotation δ v (EuclideanSpace.single c 1))]
  simp [Finset.sum_apply, mul_comm]

/-- The rotation of the identity as a matrix. -/
theorem rotationMatrix_one {v : Space} (hv : v ∈ upperHalf) : rotationMatrix 1 v = 1 := by
  ext b c
  simp [rotationMatrix, frameRotation_one hv, Matrix.one_apply, PiLp.single_apply]

/-- The entries of the rotation are smooth. -/
theorem contDiffOn_rotationMatrix (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (b c : Fin 3) :
    ContDiffOn ℝ ∞ (fun v => rotationMatrix γ v b c) upperHalf :=
  (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp_contDiffOn
    ((contDiffOn_frameRotation γ).clm_apply contDiffOn_const)

/-- The flux of a transported triple, up to sign, is the rotated flux. -/
theorem flux_smul_oneTransport (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}
    (hv : v ∈ upperHalf) {s : ℝ} (hs : s * s = 1) (V : Triple) (a : Fin 3) :
    flux (s • oneTransport γ v V) a = ∑ c, rotationMatrix γ v a c * flux V c :=
  flux_transport γ hv hs (fun b => by simp [oneTransport_apply, rotationMatrix]) a

/-- The norm of a transported triple. -/
theorem norm_oneTransport (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}
    (hv : v ∈ upperHalf) (V : Triple) : ‖oneTransport γ v V‖ = ‖V‖ := by
  let U : Fibre →ₗᵢ[ℝ] Fibre :=
    ⟨(fibreTransport γ v).toLinearMap, fun Y => norm_fibreTransport γ hv Y⟩
  have hcol : ∀ c d, ∑ b, rotationMatrix γ v b c * rotationMatrix γ v b d =
      if c = d then (1 : ℝ) else 0 := sum_frameRotation_mul γ hv
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    PiLp.inner_apply]
  simp only [oneTransport_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    conj_trivial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, ← mul_assoc, hcol,
    show ∀ Y Z, ⟪fibreTransport γ v Y, fibreTransport γ v Z⟫ = ⟪Y, Z⟫ from U.inner_map_map]

/-- Transports of one-forms compose. -/
theorem oneTransport_mul (γ δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}
    (hv : v ∈ upperHalf) (V : Triple) :
    oneTransport (γ * δ) v V = oneTransport γ (chartMap δ v) (oneTransport δ v V) := by
  refine PiLp.ext fun b => ?_
  simp only [oneTransport_apply, rotationMatrix_mul γ δ hv, Matrix.mul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, Finset.sum_smul, fibreTransport_mul,
    ContinuousLinearMap.comp_apply]
  exact Finset.sum_comm

/-- The transport of one-forms of the identity. -/
theorem oneTransport_one {v : Space} (hv : v ∈ upperHalf) (V : Triple) :
    oneTransport 1 v V = V := by
  refine PiLp.ext fun b => ?_
  simp [oneTransport_apply, rotationMatrix_one hv, fibreTransport_one hv, Matrix.one_apply]

/-- The transport of one-forms is smooth. -/
theorem contDiffOn_oneTransport (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    ContDiffOn ℝ ∞ (oneTransport γ) upperHalf := by
  refine contDiffOn_clm_apply.2 fun V => (contDiffOn_piLp 2).2 fun b => ?_
  simp only [oneTransport_apply]
  exact ContDiffOn.sum fun c _ => (contDiffOn_rotationMatrix γ b c).smul
    ((contDiffOn_fibreTransport γ).clm_apply contDiffOn_const)

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- One-forms in the frame have a transport. -/
theorem isTransport_oneTransport : IsTransport (fun γ : Γ => oneTransport γ.1) where
  norm_map γ _ hv := norm_oneTransport γ.1 hv
  map_mul γ δ _ hv := oneTransport_mul γ.1 δ.1 hv
  map_one _ hv := oneTransport_one hv
  contDiffOn γ := contDiffOn_oneTransport γ.1

/-- Two-forms in the frame have a transport. -/
theorem isTransport_twoTransport : IsTransport (fun γ : Γ => twoTransport γ.1) where
  norm_map γ v hv V := by
    have h : |(rotationMatrix γ.1 v).det| = 1 := by
      rcases mul_self_eq_one_iff.1 (det_rotationMatrix_mul_self γ.1 hv) with h | h <;> simp [h]
    simp [twoTransport, norm_smul, h, norm_oneTransport γ.1 hv]
  map_mul γ δ v hv V := by
    simp [twoTransport, rotationMatrix_mul γ.1 δ.1 hv, oneTransport_mul γ.1 δ.1 hv, smul_smul,
      mul_comm]
  map_one v hv V := by simp [twoTransport, rotationMatrix_one hv, oneTransport_one hv]
  contDiffOn γ := by
    show ContDiffOn ℝ ∞ (fun v => (rotationMatrix γ.1 v).det • oneTransport γ.1 v) upperHalf
    refine ContDiffOn.smul (f := fun v => (rotationMatrix γ.1 v).det) ?_
      (contDiffOn_oneTransport γ.1)
    simp only [Matrix.det_fin_three]
    have h := contDiffOn_rotationMatrix γ.1
    have h00 := h 0 0; have h01 := h 0 1; have h02 := h 0 2
    have h10 := h 1 0; have h11 := h 1 1; have h12 := h 1 2
    have h20 := h 2 0; have h21 := h 2 1; have h22 := h 2 2
    fun_prop

end Canon.EquivariantForm

end
