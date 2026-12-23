import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameTransport
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.MatsushimaMurakami

/-!
# Invariance of the flux

The inner product of the fibre is invariant under isometries, and its frame derivative is given
by the symmetric parts of the brackets. Hence isometries intertwine these symmetric parts through
the rotation of the frame, and the flux of the transported triple is the rotated flux.

## Main results

* `Canon.EquivariantForm.inner_symShift_eq_sum`
* `Canon.EquivariantForm.flux_transport`
-/

noncomputable section

open InnerProductSpace Topology Filter
open scoped RealInnerProductSpace ContDiff

namespace Canon.EquivariantForm

open UpperHalfSpace3

/-- The frame derivative of the square of the norm of an element of the Lie algebra, read at the
base point. -/
theorem frameDeriv_norm_sq_toFibre {v : Space} (hv : v ∈ upperHalf) (X : Sl2) (a : Fin 3) :
    frameDeriv a (fun w => ‖toFibre w X‖ ^ 2) v =
      -2 * ⟪symShift a (toFibre v X), toFibre v X⟫ := by
  have hd := differentiableAt_toFibre hv (Y := fun _ => X) (differentiableAt_const X)
  have key := frameDeriv_toFibre hv (Y := fun _ => X) (differentiableAt_const X) a
  simp only [frameDeriv, hd.hasFDerivAt.norm_sq.fderiv] at key ⊢
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul]
  rw [mul_left_comm, ← inner_smul_right, key]
  simp [symShift, inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm (frameShift a (toFibre v X))]
  ring

/-- An isometry intertwines the symmetric parts of the brackets through the rotation of the
frame. -/
theorem inner_symShift_eq_sum (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}
    (hv : v ∈ upperHalf) (Y : Fibre) (a : Fin 3) :
    ⟪symShift a Y, Y⟫ = ∑ b, frameRotation γ v (EuclideanSpace.single a 1) b *
      ⟪symShift b (fibreTransport γ v Y), fibreTransport γ v Y⟫ := by
  set f := chartMap γ
  set Z := Sl2.adjoint γ (fromFibre v Y) with hZ
  have hfv : f v ∈ upperHalf := mapsTo_chartMap γ hv
  have hd : DifferentiableAt ℝ f v :=
    ((contDiffOn_chartMap γ).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hv)
  have hh : DifferentiableAt ℝ (fun w => ‖toFibre w Z‖ ^ 2) (f v) :=
    (differentiableAt_toFibre hfv (differentiableAt_const Z)).norm_sq ℝ
  have hev : (fun w => ‖toFibre (f w) Z‖ ^ 2) =ᶠ[𝓝 v] fun w => ‖toFibre w (fromFibre v Y)‖ ^ 2 :=
    eventually_of_mem (isOpen_upperHalf.mem_nhds hv) fun w hw => by
      simp only [f, hZ]
      rw [← fibreTransport_toFibre, norm_fibreTransport γ hw]
  have h1 : frameDeriv a (fun w => ‖toFibre w (fromFibre v Y)‖ ^ 2) v =
      ∑ b, frameRotation γ v (EuclideanSpace.single a 1) b *
        frameDeriv b (fun w => ‖toFibre w Z‖ ^ 2) (f v) := by
    simp only [frameDeriv, ← hev.fderiv_eq]
    rw [show (fun w => ‖toFibre (f w) Z‖ ^ 2) = (fun w => ‖toFibre w Z‖ ^ 2) ∘ f from rfl,
      fderiv_comp v hh hd, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr
      (fderiv ℝ f v (EuclideanSpace.single a 1))]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, frameRotation, smul_apply, PiLp.smul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : f v 2 ≠ 0 := ne_of_gt hfv
    change _ = v 2 / f v 2 * fderiv ℝ f v _ b * (f v 2 * _)
    field_simp
  have hU : toFibre (f v) Z = fibreTransport γ v Y := rfl
  simp only [frameDeriv_norm_sq_toFibre hv, frameDeriv_norm_sq_toFibre hfv, hU, toFibre_fromFibre,
    ← mul_assoc, mul_comm _ (-2 : ℝ)] at h1
  simp only [mul_assoc] at h1
  rw [← Finset.mul_sum] at h1
  linarith

/-- The matrix of the rotation of the frame is orthogonal. -/
theorem sum_frameRotation_mul (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}
    (hv : v ∈ upperHalf) (c d : Fin 3) :
    ∑ a, frameRotation γ v (EuclideanSpace.single c 1) a *
        frameRotation γ v (EuclideanSpace.single d 1) a = if c = d then 1 else 0 := by
  set L : Space →ₗᵢ[ℝ] Space :=
    ⟨(frameRotation γ v).toLinearMap, fun u => norm_frameRotation γ hv u⟩
  have h := L.inner_map_map (EuclideanSpace.single c 1) (EuclideanSpace.single d (1 : ℝ))
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left, PiLp.single_apply] at h
  simpa [L, mul_comm] using h

/-- The rotated flux is the flux of the transported triple; a sign does not matter. -/
theorem flux_transport (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space} (hv : v ∈ upperHalf)
    {s : ℝ} (hs : s * s = 1) {V W : Triple}
    (hW : ∀ b, W b = s • ∑ c, frameRotation γ v (EuclideanSpace.single c 1) b •
      fibreTransport γ v (V c)) (a : Fin 3) :
    flux W a = ∑ c, frameRotation γ v (EuclideanSpace.single c 1) a * flux V c := by
  set R : Fin 3 → Fin 3 → ℝ := fun b c => frameRotation γ v (EuclideanSpace.single c 1) b
  set U := fibreTransport γ v
  have hcol : ∀ c d, ∑ k, R k c * R k d = if c = d then (1 : ℝ) else 0 :=
    sum_frameRotation_mul γ hv
  have hrow : ∀ b d, ∑ c, R b c * R d c = if b = d then (1 : ℝ) else 0 := fun b d => by
    have h : (Matrix.of R).transpose * Matrix.of R = 1 := by
      ext c d
      simpa [Matrix.mul_apply, Matrix.one_apply] using hcol c d
    have h' : Matrix.of R * (Matrix.of R).transpose = 1 := mul_eq_one_comm.1 h
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h' b) d
  have e : ∀ (b : Fin 3) (y z : Fibre), ⟪symShift b z, y⟫ = ⟪symShift b y, z⟫ := fun b y z => by
    rw [inner_symShift_left, real_inner_comm]
  have hpol : ∀ Y Z c, ⟪symShift c Y, Z⟫ = ∑ b, R b c * ⟪symShift b (U Y), U Z⟫ := fun Y Z c => by
    have h := inner_symShift_eq_sum γ hv (Y + Z) c
    have h1 := inner_symShift_eq_sum γ hv Y c
    have h2 := inner_symShift_eq_sum γ hv Z c
    simp only [map_add, inner_add_left, inner_add_right, e c Y Z,
      e _ (fibreTransport γ v Y) (fibreTransport γ v Z), mul_add,
      Finset.sum_add_distrib] at h h1 h2
    simp only [R, U]
    linarith
  have hinv : ∀ Y Z b, ⟪symShift b (U Y), U Z⟫ = ∑ c, R b c * ⟪symShift c Y, Z⟫ := fun Y Z b => by
    simp only [hpol Y Z, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hrow]
  have hij : ∀ i k l, ⟪W k, symShift i (W l)⟫ =
      ∑ c, ∑ d, R k c * R l d * ∑ e, R i e * ⟪symShift e (V d), V c⟫ := fun i k l => by
    rw [hW, hW, real_inner_comm, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
      ← mul_assoc, hs, one_mul, map_sum, sum_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, ← hinv]
    ring
  have contr : ∀ g : Fin 3 → Fin 3 → ℝ, ∑ k, ∑ c, ∑ d, R k c * R k d * g c d = ∑ c, g c c :=
    fun g => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, hcol]
  have h1 : ∑ k, ⟪W k, symShift a (W k)⟫ = ∑ c, R a c * ∑ b, ⟪V b, symShift c (V b)⟫ := by
    simp only [hij]
    rw [contr fun c d => ∑ e, R a e * ⟪symShift e (V d), V c⟫]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [inner_symShift_left]
  have h2 : ∑ k, ⟪W k, symShift k (W a)⟫ = ∑ c, R a c * ∑ b, ⟪V b, symShift b (V c)⟫ := by
    have h : ∀ k, ⟪W k, symShift k (W a)⟫ =
        ∑ c, ∑ e, R k c * R k e * ∑ d, R a d * ⟪symShift e (V d), V c⟫ := fun k => by
      rw [hij]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [h]
    rw [contr fun c e => ∑ d, R a d * ⟪symShift e (V d), V c⟫]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [real_inner_comm]
  simp only [flux, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, mul_sub]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by simp only [R]; ring

end Canon.EquivariantForm

end
