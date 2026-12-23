import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Chart
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# First-order expansions of special linear matrices

A family of matrices in `SL(2, ℂ)` is `1 + X` to first order in a small quantity `N` when it
differs from it by `o(N)` with `X = O(N)`. Products add the first-order terms, inverses negate
them and conjugations act on them by the adjoint action. With `N` the parameter this computes
derivatives at the identity; with `N` the defects of a cochain it linearises their identities.

## Main results

* `Canon.Sl2.IsFirstOrder.mul`
* `Canon.Sl2.IsFirstOrder.conj`
* `Canon.Sl2.IsFirstOrder.hasFDerivAt`
-/

noncomputable section

open Filter Asymptotics
open scoped MatrixGroups Matrix.Norms.Operator Topology

namespace Canon.Sl2

open UpperHalfSpace3

/-- A trace-free matrix is the matrix of its coordinates. -/
theorem toMatrix_ofMatrix {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.trace = 0) :
    toMatrix (ofMatrix M) = M := by
  rw [Matrix.trace_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, ofMatrix] <;> linear_combination (-1 / 2 : ℂ) * h

/-- The matrix of given coordinates is trace-free. -/
theorem trace_toMatrix (X : Sl2) : (toMatrix X).trace = 0 := by
  simp [toMatrix, Matrix.trace_fin_two]

/-- The inverse of a special linear matrix is its trace times the identity, minus the matrix. -/
theorem coe_inv_eq_trace_smul_sub (C : SL(2, ℂ)) :
    (C⁻¹).1 = C.1.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - C.1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two]

/-- The matrix of the adjoint action of a Poincaré extension is the conjugate matrix. -/
theorem toMatrix_adjoint_toIsometryEquiv (A : SL(2, ℂ)) (X : Sl2) :
    toMatrix (adjoint (toIsometryEquiv A) X) = A.1 * toMatrix X * (A⁻¹).1 := by
  rw [adjoint_toIsometryEquiv, toMatrix_ofMatrix]
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mul, trace_toMatrix]

variable {α W : Type*} [NormedAddCommGroup W] {l : Filter α} {N : α → W} {f g U : α → SL(2, ℂ)}
  {X Y : α → Sl2}

/-- The family `f` is `1 + X` to first order in `N` along `l`. -/
structure IsFirstOrder (l : Filter α) (N : α → W) (f : α → SL(2, ℂ)) (X : α → Sl2) : Prop where
  isBigO : X =O[l] N
  isLittleO : (fun u => (f u).1 - 1 - toMatrix (X u)) =o[l] N

namespace IsFirstOrder

/-- The difference from the identity is of the order of `N`. -/
theorem sub_one_isBigO (hf : IsFirstOrder l N f X) : (fun u => (f u).1 - 1) =O[l] N := by
  have h : (fun u => toMatrix (X u)) =O[l] N := (toMatrixL.isBigO_comp X l).trans hf.isBigO
  exact (hf.isLittleO.isBigO.add h).congr_left fun u => by simp

/-- The family tends to the identity. -/
theorem tendsto (hf : IsFirstOrder l N f X) (hN : Tendsto N l (𝓝 0)) :
    Tendsto (fun u => (f u).1) l (𝓝 1) :=
  tendsto_sub_nhds_zero_iff.1 (hf.sub_one_isBigO.trans_tendsto hN)

/-- The constant family at the identity. -/
theorem one (l : Filter α) (N : α → W) : IsFirstOrder l N (fun _ => 1) (fun _ => 0) where
  isBigO := isBigO_zero _ _
  isLittleO := (isLittleO_zero N l).congr_left fun u => by simp [← toMatrixL_apply]

/-- Products add the first-order terms. -/
theorem mul (hf : IsFirstOrder l N f X) (hg : IsFirstOrder l N g Y) (hN : Tendsto N l (𝓝 0)) :
    IsFirstOrder l N (fun u => f u * g u) (fun u => X u + Y u) where
  isBigO := hf.isBigO.add hg.isBigO
  isLittleO := by
    have h1 : (fun u => (f u).1 - 1) =o[l] fun _ : α => (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 (hf.sub_one_isBigO.trans_tendsto hN)
    have h2 : (fun u => ((f u).1 - 1) * ((g u).1 - 1)) =o[l] fun u => (1 : ℝ) * ‖N u‖ :=
      h1.mul_isBigO hg.sub_one_isBigO.norm_right
    simp only [one_mul, isLittleO_norm_right] at h2
    exact ((h2.add hf.isLittleO).add hg.isLittleO).congr_left fun u => by
      rw [Matrix.SpecialLinearGroup.coe_mul, toMatrix_add]
      noncomm_ring

/-- Inverses negate the first-order term. -/
theorem inv (hf : IsFirstOrder l N f X) :
    IsFirstOrder l N (fun u => (f u)⁻¹) (fun u => -X u) where
  isBigO := hf.isBigO.neg_left
  isLittleO := by
    have h : (fun u => ((f u).1 - 1 - toMatrix (X u)).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =o[l]
        N :=
      ((LinearMap.toContinuousLinearMap ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).smulRight
        (1 : Matrix (Fin 2) (Fin 2) ℂ))).isBigO_comp _ l).trans_isLittleO hf.isLittleO
    refine (h.sub hf.isLittleO).congr_left fun u => ?_
    rw [coe_inv_eq_trace_smul_sub, ← toMatrixL_apply (-X u), map_neg, toMatrixL_apply,
      Matrix.trace_sub, Matrix.trace_sub, trace_toMatrix, Matrix.trace_one, Fintype.card_fin,
      sub_zero, sub_smul]
    rw [Nat.cast_ofNat, two_smul]
    abel

/-- Conjugation by a convergent family acts on the first-order term by the adjoint action of the
limit. -/
theorem conj {U₀ : SL(2, ℂ)} (hf : IsFirstOrder l N f X)
    (hU : Tendsto (fun u => (U u).1) l (𝓝 U₀.1)) :
    IsFirstOrder l N (fun u => U u * f u * (U u)⁻¹)
      (fun u => adjoint (toIsometryEquiv U₀) (X u)) where
  isBigO := ((adjoint (toIsometryEquiv U₀)).isBigO_comp X l).trans hf.isBigO
  isLittleO := by
    have hV : Tendsto (fun u => ((U u)⁻¹).1) l (𝓝 (U₀⁻¹).1) := by
      simp only [coe_inv_eq_trace_smul_sub]
      exact (((continuous_id.matrix_trace.smul continuous_const).sub continuous_id).tendsto
        U₀.1).comp hU
    have hU1 := hU.isBigO_one ℝ
    have hV1 := hV.isBigO_one ℝ
    have hX : (fun u => toMatrix (X u)) =O[l] fun u => ‖N u‖ :=
      ((toMatrixL.isBigO_comp X l).trans hf.isBigO).norm_right
    have hR : (fun u => (U u).1 * ((f u).1 - 1 - toMatrix (X u)) * ((U u)⁻¹).1) =o[l]
        fun u => ‖N u‖ := by
      simpa using (hU1.mul_isLittleO hf.isLittleO.norm_right).mul_isBigO hV1
    have hA : (fun u => ((U u).1 - U₀.1) * toMatrix (X u) * ((U u)⁻¹).1) =o[l]
        fun u => ‖N u‖ := by
      simpa using (((isLittleO_one_iff ℝ).2
        (tendsto_sub_nhds_zero_iff.2 hU)).mul_isBigO hX).mul_isBigO hV1
    have hB : (fun u => U₀.1 * toMatrix (X u) * (((U u)⁻¹).1 - (U₀⁻¹).1)) =o[l]
        fun u => ‖N u‖ := by
      simpa using ((isBigO_const_one ℝ U₀.1 l).mul hX).mul_isLittleO
        ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hV))
    refine (isLittleO_norm_right.1 ((hR.add hA).add hB)).congr_left fun u => ?_
    have h1 : (U u).1 * ((U u)⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [toMatrix_adjoint_toIsometryEquiv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul]
    conv_rhs => rw [← h1]
    noncomm_ring

/-- Changing the family away from the filter. -/
theorem congr_family (hf : IsFirstOrder l N f X) (h : f =ᶠ[l] g) : IsFirstOrder l N g X where
  isBigO := hf.isBigO
  isLittleO := hf.isLittleO.congr' (h.mono fun u hu => by simp only [hu]) .rfl

/-- Rewriting the first-order term. -/
theorem congr_term (hf : IsFirstOrder l N f X) (h : ∀ u, X u = Y u) : IsFirstOrder l N f Y := by
  rwa [← funext h]

/-- Changing the first-order term by a negligible amount. -/
theorem congr (hf : IsFirstOrder l N f X) (h : (fun u => Y u - X u) =o[l] N) :
    IsFirstOrder l N f Y where
  isBigO := (h.isBigO.add hf.isBigO).congr_left fun u => by simp
  isLittleO := (hf.isLittleO.sub ((toMatrixL.isBigO_comp _ l).trans_isLittleO h)).congr_left
    fun u => by
      show (f u).1 - 1 - toMatrix (X u) - toMatrix (Y u - X u) = _
      rw [toMatrix_sub]
      abel

/-- The trace-free part is the first-order term up to `o(N)`. -/
theorem ofMatrix_sub (hf : IsFirstOrder l N f X) :
    (fun u => Sl2.ofMatrix (f u).1 - X u) =o[l] N :=
  ((ofMatrixL.isBigO_comp _ l).trans_isLittleO hf.isLittleO).congr_left fun u => by
    show Sl2.ofMatrix ((f u).1 - 1 - toMatrix (X u)) = _
    rw [Sl2.ofMatrix_sub, Sl2.ofMatrix_sub, ofMatrix_one, ofMatrix_toMatrix,
      sub_zero]

/-- The trace of a product with a convergent family. -/
theorem trace_mul {U₀ : SL(2, ℂ)} (hf : IsFirstOrder l N f X)
    (hU : Tendsto (fun u => (U u).1) l (𝓝 U₀.1)) :
    (fun u => ((f u).1 * (U u).1).trace - (U u).1.trace - (toMatrix (X u) * U₀.1).trace)
      =o[l] N := by
  have hX : (fun u => toMatrix (X u)) =O[l] fun u => ‖N u‖ :=
    ((toMatrixL.isBigO_comp X l).trans hf.isBigO).norm_right
  have hR : (fun u => ((f u).1 - 1 - toMatrix (X u)) * (U u).1) =o[l] fun u => ‖N u‖ := by
    simpa using hf.isLittleO.norm_right.mul_isBigO (hU.isBigO_one ℝ)
  have hA : (fun u => toMatrix (X u) * ((U u).1 - U₀.1)) =o[l] fun u => ‖N u‖ := by
    simpa using hX.mul_isLittleO ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hU))
  refine (((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ)).isBigO_comp _
    l).trans_isLittleO (isLittleO_norm_right.1 (hR.add hA))).congr_left fun u => ?_
  show Matrix.trace (((f u).1 - 1 - toMatrix (X u)) * (U u).1 +
    toMatrix (X u) * ((U u).1 - U₀.1)) = _
  rw [← Matrix.trace_sub, ← Matrix.trace_sub]
  congr 1
  noncomm_ring

/-- The inverse chart of a family of the order of `N`. -/
theorem toSL (hX : X =O[l] N) (hN : Tendsto N l (𝓝 0)) :
    IsFirstOrder l N (fun u => Sl2.toSL (X u)) X where
  isBigO := hX
  isLittleO := by
    have hX0 : Tendsto X l (𝓝 0) := hX.trans_tendsto hN
    have hi : ∀ i, (fun u => X u i) =O[l] fun u => ‖N u‖ := fun i =>
      (((EuclideanSpace.proj (𝕜 := ℂ) i).isBigO_comp X l).trans hX).norm_right
    have hs : ∀ i, (fun u => X u i) =o[l] fun _ : α => (1 : ℝ) := fun i =>
      (isLittleO_one_iff ℝ).2
        ((((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.tendsto' 0 0 (map_zero _))).comp hX0)
    have hw : (fun u => disc (X u) - 1) =o[l] fun u => ‖N u‖ := by
      refine ((((hs 0).mul_isBigO (hi 0)).add ((hs 1).mul_isBigO (hi 2))).congr_left
        fun u => ?_).congr_right fun u => one_mul _
      simp only [disc]
      ring
    have hs1 : (fun u => (disc (X u)).sqrt - 1) =O[l] fun u => disc (X u) - 1 := by
      refine isBigO_of_le _ fun u => ?_
      have hsq : (disc (X u)).sqrt ^ 2 = disc (X u) := Complex.cpow_nat_inv_pow _ two_ne_zero
      have hre : 1 ≤ ‖(disc (X u)).sqrt + 1‖ := by
        refine le_trans ?_ (Complex.re_le_norm _)
        rw [Complex.add_re, Complex.one_re, Complex.sqrt, Complex.cpow_inv_two_re]
        exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
      rw [show disc (X u) - 1 = ((disc (X u)).sqrt - 1) * ((disc (X u)).sqrt + 1) by
        linear_combination -hsq, norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) hre
    have h0 : (fun u => ((disc (X u)).sqrt - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =O[l]
        fun u => (disc (X u)).sqrt - 1 :=
      IsBigO.of_bound ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖
        (.of_forall fun u => (norm_smul_le _ _).trans_eq (mul_comm _ _))
    have h1 : (fun u => ((disc (X u)).sqrt - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =O[l]
        fun u => disc (X u) - 1 := h0.trans hs1
    refine isLittleO_norm_right.1 ((h1.trans_isLittleO hw).congr_left fun u => ?_)
    simp [Sl2.toSL, sub_smul]
    abel

/-- A family with a linear first-order term in the parameter is differentiable in the chart. -/
theorem hasFDerivAt {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 Sl2] {f : E → SL(2, ℂ)} {L : E →L[𝕜] Sl2}
    (hf : IsFirstOrder (𝓝 0) id f L) (h0 : f 0 = 1) :
    HasFDerivAt (fun u => Sl2.ofMatrix (f u).1) L 0 := by
  refine HasFDerivAt.of_isLittleO (hf.ofMatrix_sub.congr (fun u => ?_) fun u => (sub_zero u).symm)
  simp [h0, ofMatrix_one]

end IsFirstOrder

end Canon.Sl2

end
