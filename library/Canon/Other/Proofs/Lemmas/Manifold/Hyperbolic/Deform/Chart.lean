import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Sl2
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Matrix.Normed

/-!
# The chart of `SL(2, ℂ)` at the identity

Near the identity a special linear matrix is determined by its trace-free part: half of its trace
is the square root of `1 + a² + b c` with non-negative real part. The inverse chart is defined
everywhere, is analytic off the branch cut and commutes with every twist there.

## Main results

* `Canon.Sl2.toSL`
* `Canon.Sl2.toSL_ofMatrix`
* `Canon.Sl2.adjoint_mul`
-/

noncomputable section

open scoped MatrixGroups ComplexConjugate Matrix.Norms.Operator Topology

namespace Canon.Sl2

open UpperHalfSpace3

/-- The square of half the trace of a special linear matrix with trace-free part `X`. -/
def disc (X : Sl2) : ℂ := 1 + X 0 * X 0 + X 1 * X 2

/-- The special linear matrix with trace-free part `X` whose trace has non-negative real part. -/
def toSL (X : Sl2) : SL(2, ℂ) :=
  ⟨(disc X).sqrt • (1 : Matrix (Fin 2) (Fin 2) ℂ) + toMatrix X, by
    have h : (disc X).sqrt ^ 2 = disc X := Complex.cpow_nat_inv_pow _ two_ne_zero
    rw [Matrix.det_fin_two]
    simp [toMatrix]
    simp only [disc] at h ⊢
    linear_combination h⟩

/-- The trace-free part as a linear map. -/
def ofMatrixL : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Sl2 :=
  LinearMap.toContinuousLinearMap ⟨⟨ofMatrix, ofMatrix_add⟩, ofMatrix_smul⟩

/-- The matrix with given coordinates as a linear map. -/
def toMatrixL : Sl2 →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := toMatrix
      map_add' := fun X Y => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [toMatrix]
        ring
      map_smul' := fun z X => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [toMatrix] }

/-- The linear map of trace-free parts takes the trace-free part. -/
theorem ofMatrixL_apply (M : Matrix (Fin 2) (Fin 2) ℂ) : ofMatrixL M = ofMatrix M := rfl

/-- The linear map of matrices gives the matrix with given coordinates. -/
theorem toMatrixL_apply (X : Sl2) : toMatrixL X = toMatrix X := rfl

/-- The matrix of a sum. -/
theorem toMatrix_add (X Y : Sl2) : toMatrix (X + Y) = toMatrix X + toMatrix Y :=
  map_add toMatrixL X Y

/-- The matrix of a difference. -/
theorem toMatrix_sub (X Y : Sl2) : toMatrix (X - Y) = toMatrix X - toMatrix Y :=
  map_sub toMatrixL X Y

/-- The trace-free part of a difference. -/
theorem ofMatrix_sub (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    ofMatrix (M - N) = ofMatrix M - ofMatrix N :=
  map_sub ofMatrixL M N

/-- The trace-free part of a scalar matrix vanishes. -/
theorem ofMatrix_smul_one (z : ℂ) : ofMatrix (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [ofMatrix]

/-- The trace-free part of the identity vanishes. -/
theorem ofMatrix_one : ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  simpa using ofMatrix_smul_one 1

/-- The inverse chart is a right inverse of the chart. -/
theorem ofMatrix_toSL (X : Sl2) : ofMatrix (toSL X).1 = X := by
  rw [toSL, ofMatrix_add, ofMatrix_smul_one, ofMatrix_toMatrix, zero_add]

/-- The trace of the inverse chart. -/
theorem trace_toSL (X : Sl2) : (toSL X).1.trace = 2 * (disc X).sqrt := by
  simp [toSL, toMatrix, Matrix.trace_fin_two]
  ring

/-- The square of half the trace of a special linear matrix is the discriminant of its trace-free
part. -/
theorem disc_ofMatrix (C : SL(2, ℂ)) : disc (ofMatrix C.1) = (C.1.trace / 2) ^ 2 := by
  have h : C.1 0 0 * C.1 1 1 - C.1 0 1 * C.1 1 0 = 1 := (Matrix.det_fin_two _).symm.trans C.2
  simp [disc, ofMatrix, Matrix.trace_fin_two]
  linear_combination -h

/-- The square root has non-negative real part, positive off the branch cut. -/
theorem re_sqrt_pos {w : ℂ} (h : w ∈ Complex.slitPlane) : 0 < w.sqrt.re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re, Real.sqrt_pos]
  rcases Complex.mem_slitPlane_iff.1 h with h | h
  · have := norm_nonneg w
    linarith
  · have := (Complex.abs_re_lt_norm.2 h)
    rw [abs_lt] at this
    linarith

/-- A special linear matrix whose trace has positive real part is the inverse chart of its
trace-free part. -/
theorem toSL_ofMatrix {C : SL(2, ℂ)} (h : 0 < C.1.trace.re) : toSL (ofMatrix C.1) = C := by
  have hs : (disc (ofMatrix C.1)).sqrt = C.1.trace / 2 := by
    have h2 : (disc (ofMatrix C.1)).sqrt ^ 2 = (C.1.trace / 2) ^ 2 := by
      rw [← disc_ofMatrix C]
      exact Complex.cpow_nat_inv_pow _ two_ne_zero
    refine (eq_or_eq_neg_of_sq_eq_sq _ _ h2).resolve_right fun hneg => ?_
    have h0 : 0 ≤ (disc (ofMatrix C.1)).sqrt.re := by
      rw [Complex.sqrt, Complex.cpow_inv_two_re]
      exact Real.sqrt_nonneg _
    rw [hneg, Complex.neg_re, Complex.div_ofNat_re] at h0
    linarith
  refine Subtype.ext ?_
  show (disc (ofMatrix C.1)).sqrt • (1 : Matrix (Fin 2) (Fin 2) ℂ) + _ = C.1
  rw [hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, ofMatrix, Matrix.trace_fin_two] <;> ring

/-- The inverse chart at zero is the identity. -/
theorem toSL_zero : toSL 0 = 1 := by
  simpa [ofMatrix_one] using toSL_ofMatrix (C := 1) (by simp)

/-- The trace of a twist is the trace or its conjugate. -/
theorem trace_twist (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (C : SL(2, ℂ)) :
    (twist γ C).1.trace = C.1.trace ∨ (twist γ C).1.trace = conj C.1.trace := by
  have hc : ∀ A D : SL(2, ℂ), (A * D * A⁻¹).1.trace = D.1.trace := fun A D => by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [twist]
  cases (exists_matrix_smul γ).choose_spec.choose
  · exact .inl (hc _ C)
  · refine .inr ((hc _ (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) C)).trans ?_)
    simp [Matrix.trace_fin_two]

/-- The real part of the trace is invariant under twists. -/
theorem re_trace_twist (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (C : SL(2, ℂ)) :
    (twist γ C).1.trace.re = C.1.trace.re := by
  rcases trace_twist γ C with h | h <;> simp [h]

/-- The action on the Lie algebra, read through the inverse chart. -/
theorem adjoint_apply (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (X : Sl2) :
    adjoint γ X = ofMatrix (twist γ (toSL X)).1 := by
  rw [ofMatrix_twist, ofMatrix_toSL]

/-- The inverse chart intertwines the action on the Lie algebra with the twist, off the branch
cut. -/
theorem toSL_adjoint (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {X : Sl2}
    (hX : disc X ∈ Complex.slitPlane) : toSL (adjoint γ X) = twist γ (toSL X) := by
  rw [adjoint_apply]
  refine toSL_ofMatrix ?_
  rw [re_trace_twist, trace_toSL]
  simpa using re_sqrt_pos hX

/-- The actions on the Lie algebra compose. -/
theorem adjoint_mul (γ δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (X : Sl2) :
    adjoint (γ * δ) X = adjoint γ (adjoint δ X) := by
  rw [adjoint_apply, twist_mul, MonoidHom.comp_apply, ofMatrix_twist, ← adjoint_apply]

/-- The identity acts trivially on the Lie algebra. -/
theorem adjoint_one (X : Sl2) : adjoint 1 X = X := by
  rw [adjoint_apply, twist_one, MonoidHom.id_apply, ofMatrix_toSL]

/-- A Poincaré extension acts on the Lie algebra by conjugation. -/
theorem adjoint_toIsometryEquiv (A : SL(2, ℂ)) (X : Sl2) :
    adjoint (toIsometryEquiv A) X = ofMatrix (A.1 * toMatrix X * (A⁻¹).1) := by
  rw [adjoint_apply, twist_toIsometryEquiv]
  show ofMatrix ((A * toSL X * A⁻¹ : SL(2, ℂ))).1 = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ofMatrix_conj,
    ofMatrix_toSL]

/-- A Poincaré extension acts complex-linearly on the Lie algebra. -/
theorem adjoint_toIsometryEquiv_smul (A : SL(2, ℂ)) (z : ℂ) (X : Sl2) :
    adjoint (toIsometryEquiv A) (z • X) = z • adjoint (toIsometryEquiv A) X := by
  rw [adjoint_toIsometryEquiv, adjoint_toIsometryEquiv, ← toMatrixL_apply, map_smul,
    toMatrixL_apply, Matrix.mul_smul, Matrix.smul_mul, ofMatrix_smul]

/-- The action of an isometry on the Lie algebra keeps off the branch cut of the inverse chart. -/
theorem disc_adjoint_mem_slitPlane (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {X : Sl2}
    (hX : disc X ∈ Complex.slitPlane) : disc (adjoint γ X) ∈ Complex.slitPlane := by
  rw [adjoint_apply, disc_ofMatrix]
  rw [← ofMatrix_toSL X, disc_ofMatrix] at hX
  rcases trace_twist γ (toSL X) with e | e
  · rwa [e]
  · rw [e, show (starRingEnd ℂ (toSL X).1.trace / 2) ^ 2 =
        starRingEnd ℂ (((toSL X).1.trace / 2) ^ 2) by simp [map_div₀, Complex.conj_ofNat],
      Complex.mem_slitPlane_iff, Complex.conj_re, Complex.conj_im, neg_ne_zero]
    exact Complex.mem_slitPlane_iff.1 hX

/-- The discriminant is continuous. -/
theorem continuous_disc : Continuous disc := by
  unfold disc
  fun_prop

/-- The inverse chart is analytic off the branch cut. -/
theorem analyticAt_toSL {X : Sl2} (hX : disc X ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun Y => (toSL Y).1) X := by
  have hc : ∀ i : Fin 3, AnalyticAt ℂ (fun Y : Sl2 => Y i) X := fun i =>
    (EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt X
  have hd : AnalyticAt ℂ disc X :=
    (analyticAt_const.add ((hc 0).mul (hc 0))).add ((hc 1).mul (hc 2))
  exact ((hd.cpow analyticAt_const hX).smul analyticAt_const).add (toMatrixL.analyticAt X)

end Canon.Sl2

end
