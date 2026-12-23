/-
The inverse of the action of self-dual two-forms on positive spinors.
-/
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.TwoForm
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The inverse of the action of self-dual two-forms

At a point of a spin-c four-manifold the action `ρ` identifies the self-dual two-forms with the
trace-free skew-Hermitian matrices.  The inverse sends a matrix `T` to the two-form
`(u, v) ↦ (Re tr (T γ(u)ᴴ γ(v)) - Re tr (T γ(v)ᴴ γ(u))) / 8`, which needs no basis and is adjoint
to `ρ`.

## Main definitions

* `Manifold.SpincStructureFour.twoFormOfMatrix S i x`: the inverse.

## Main results

* `cliffordTwoForm_twoFormOfMatrix`, `twoFormOfMatrix_cliffordTwoForm`: the two are inverse.
* `hodgeStar_twoFormOfMatrix`: its values are self-dual.
* `re_trace_cliffordTwoForm_mul`: it is adjoint to `ρ`.
* `re_trace_conjTranspose_mul_cliffordTwoForm`: the norm of `ρ(β)`.
* `twoFormOfMatrix_coord`: the change of frame.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M}

/-- The bilinear map `(u, v) ↦ Re tr (T γ(u)ᴴ γ(v)) / 8`. -/
def tracePairing (γ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ where
  toFun u := LinearMap.toContinuousLinearMap
    { toFun := fun v => ((T * ((γ u)ᴴ * γ v)).trace).re / 8
      map_add' := fun v w => by simp [Matrix.mul_add, add_div]
      map_smul' := fun c v => by simp [Matrix.trace_smul, mul_div_assoc] }
  map_add' u w := ContinuousLinearMap.ext fun v => by
    simp [Matrix.add_mul, Matrix.mul_add, add_div]
  map_smul' c u := ContinuousLinearMap.ext fun v => by
    simp [Matrix.conjTranspose_smul, Matrix.trace_smul, mul_div_assoc]

/-- The two-form alternating the trace pairing, on the model space. -/
def modelTwoForm (γ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 4))
        (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (tracePairing γ T).toContinuousLinearMap)

/-- The values of `modelTwoForm`. -/
theorem modelTwoForm_apply (γ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → EuclideanSpace ℝ (Fin 4)) :
    modelTwoForm γ T v = (((T * ((γ (v 0))ᴴ * γ (v 1))).trace).re -
      ((T * ((γ (v 1))ᴴ * γ (v 0))).trace).re) / 8 := by
  simp [modelTwoForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    tracePairing, Fin.removeNth]
  ring

/-- `modelTwoForm` is additive in the matrix. -/
theorem modelTwoForm_add (γ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (T T' : Matrix (Fin 2) (Fin 2) ℂ) :
    modelTwoForm γ (T + T') = modelTwoForm γ T + modelTwoForm γ T' := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [modelTwoForm_apply, Matrix.add_mul]
  ring

/-- `modelTwoForm` is homogeneous in the matrix. -/
theorem modelTwoForm_smul (γ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (c : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) : modelTwoForm γ (c • T) = c • modelTwoForm γ T := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [modelTwoForm_apply, Matrix.trace_smul]
  ring

/-- The inverse of the action of two-forms on positive spinors: the two-form
`(u, v) ↦ (Re tr (T γ(u)ᴴ γ(v)) - Re tr (T γ(v)ᴴ γ(u))) / 8` of a matrix `T`. -/
def twoFormOfMatrix (S : SpincStructureFour g o) (i : S.Index) (x : M) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ where
  toFun T := modelTwoForm (S.clifford i x) T
  map_add' T T' := modelTwoForm_add _ T T'
  map_smul' c T := modelTwoForm_smul _ c T

variable {S : SpincStructureFour g o} {i j : S.Index} {x : M}
  {b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}

/-- The values of the inverse. -/
theorem twoFormOfMatrix_apply (T : Matrix (Fin 2) (Fin 2) ℂ) (u v : TangentSpace (𝓡 4) x) :
    S.twoFormOfMatrix i x T ![u, v] =
      (((T * ((S.clifford i x u)ᴴ * S.clifford i x v)).trace).re -
        ((T * ((S.clifford i x v)ᴴ * S.clifford i x u)).trace).re) / 8 := by
  exact modelTwoForm_apply _ _ ![u, v]

/-- In an orthonormal basis the two terms agree up to sign. -/
theorem twoFormOfMatrix_apply_basis (hx : x ∈ S.baseSet i)
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0)
    (T : Matrix (Fin 2) (Fin 2) ℂ) {k l : Fin 4} (hkl : k ≠ l) :
    S.twoFormOfMatrix i x T ![b k, b l] =
      ((T * ((S.clifford i x (b k))ᴴ * S.clifford i x (b l))).trace).re / 4 := by
  rw [twoFormOfMatrix_apply, (isUnitaryClifford_clifford hx hb).conjTranspose_mul_swap hkl]
  simp [trace_neg]
  ring

/-- The adjoint matrix gives the opposite form. -/
theorem twoFormOfMatrix_conjTranspose (T : Matrix (Fin 2) (Fin 2) ℂ) :
    S.twoFormOfMatrix i x Tᴴ = -S.twoFormOfMatrix i x T := by
  have h : ∀ u v, ((Tᴴ * ((S.clifford i x u)ᴴ * S.clifford i x v)).trace).re =
      ((T * ((S.clifford i x v)ᴴ * S.clifford i x u)).trace).re := fun u v => by
    rw [show Tᴴ * ((S.clifford i x u)ᴴ * S.clifford i x v) =
      ((S.clifford i x v)ᴴ * S.clifford i x u * T)ᴴ by simp [Matrix.mul_assoc],
      trace_conjTranspose, Complex.star_def, Complex.conj_re, trace_mul_comm]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0, v 1] from funext fun t => by fin_cases t <;> rfl,
    ContinuousAlternatingMap.neg_apply, twoFormOfMatrix_apply, twoFormOfMatrix_apply, h, h]
  ring

/-- The change of frame. -/
theorem twoFormOfMatrix_coord (hi : x ∈ S.baseSet i) (hj : x ∈ S.baseSet j)
    (T : Matrix (Fin 2) (Fin 2) ℂ) :
    S.twoFormOfMatrix i x (S.coordPlus i j x * T * (S.coordPlus i j x)ᴴ) =
      S.twoFormOfMatrix j x T := by
  set P := S.coordPlus i j x
  set Q := S.coordMinus i j x
  have hQ : Qᴴ * Q = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (S.coordMinus_mem_unitaryGroup i j x ⟨hi, hj⟩)
  have h : ∀ u v, P * T * Pᴴ * ((S.clifford i x u)ᴴ * S.clifford i x v) =
      P * (T * (Pᴴ * (S.clifford i x u)ᴴ * S.clifford i x v)) := fun u v => by
    simp only [Matrix.mul_assoc]
  have h' : ∀ u v, ((P * T * Pᴴ * ((S.clifford i x u)ᴴ * S.clifford i x v)).trace) =
      (T * ((S.clifford j x u)ᴴ * S.clifford j x v)).trace := fun u v => by
    rw [h, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      S.clifford_coordChange i j x ⟨hi, hj⟩ v, ← conjTranspose_mul,
      S.clifford_coordChange i j x ⟨hi, hj⟩ u, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0, v 1] from funext fun t => by fin_cases t <;> rfl, twoFormOfMatrix_apply,
    twoFormOfMatrix_apply, h', h']

/-- The values of the inverse are self-dual. -/
theorem hodgeStar_twoFormOfMatrix (hx : x ∈ S.baseSet i)
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hβ : β x = S.twoFormOfMatrix i x T) : hodgeStar g o 2 β x = β x := by
  obtain ⟨B, hB, ho⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  obtain ⟨e1, e2, e3⟩ := clifford_pairs_eq (S := S) hx hB ho
  refine (hodgeStar_two_form_eq_self_iff g o finrank_euclideanSpace_fin B hB ho β).2 ?_
  simp only [hβ, twoFormOfMatrix_apply_basis hx hB T (show (0 : Fin 4) ≠ 1 by decide),
    twoFormOfMatrix_apply_basis hx hB T (show (0 : Fin 4) ≠ 2 by decide),
    twoFormOfMatrix_apply_basis hx hB T (show (0 : Fin 4) ≠ 3 by decide),
    twoFormOfMatrix_apply_basis hx hB T (show (2 : Fin 4) ≠ 3 by decide),
    twoFormOfMatrix_apply_basis hx hB T (show (3 : Fin 4) ≠ 1 by decide),
    twoFormOfMatrix_apply_basis hx hB T (show (1 : Fin 4) ≠ 2 by decide), e1, e2, e3, and_self]

/-- Two-forms act by skew-Hermitian matrices. -/
theorem conjTranspose_cliffordTwoForm
    (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    (S.cliffordTwoForm i x β)ᴴ = -S.cliffordTwoForm i x β := by
  obtain ⟨B, hB, -⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  rw [cliffordTwoForm_eq_sum _ hB]
  simp only [conjTranspose_smul, conjTranspose_sum, conjTranspose_neg, conjTranspose_mul,
    conjTranspose_conjTranspose, star_trivial]
  rw [← smul_neg, ← Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ContinuousAlternatingMap.apply_pair_swap β (B k) (B l), neg_smul]

/-- Two-forms act by trace-free matrices. -/
theorem trace_cliffordTwoForm (hx : x ∈ S.baseSet i)
    (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) : (S.cliffordTwoForm i x β).trace = 0 := by
  obtain ⟨B, hB, -⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  rw [cliffordTwoForm_eq_sum _ hB, trace_smul, trace_sum]
  refine (congrArg ((1 / 2 : ℝ) • ·) (Finset.sum_eq_zero fun k _ => ?_)).trans (smul_zero _)
  rw [trace_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases eq_or_ne k l with rfl | hkl
  · rw [β.map_eq_zero_of_eq ![B k, B k] (i := 0) (j := 1) rfl (by decide), zero_smul, trace_zero]
  · rw [trace_smul, trace_neg, (isUnitaryClifford_clifford hx hB).trace_eq_zero hkl, neg_zero,
      smul_zero]

/-- **The inverse is adjoint to the action.** -/
theorem re_trace_cliffordTwoForm_mul (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0)
    (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    ((S.cliffordTwoForm i x β * T).trace).re =
      -2 * ∑ k, ∑ l, β ![b k, b l] * S.twoFormOfMatrix i x T ![b k, b l] := by
  set a : Fin 4 → Fin 4 → ℝ := fun k l =>
    ((T * ((S.clifford i x (b k))ᴴ * S.clifford i x (b l))).trace).re
  have h : ∑ k, ∑ l, β ![b k, b l] * a l k = -∑ k, ∑ l, β ![b k, b l] * a k l := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousAlternatingMap.apply_pair_swap β (b k) (b l), neg_mul]
  have h2 : ∑ k, ∑ l, β ![b k, b l] * S.twoFormOfMatrix i x T ![b k, b l] =
      (∑ k, ∑ l, β ![b k, b l] * a k l) / 4 := by
    calc ∑ k, ∑ l, β ![b k, b l] * S.twoFormOfMatrix i x T ![b k, b l]
        = ((∑ k, ∑ l, β ![b k, b l] * a k l) - ∑ k, ∑ l, β ![b k, b l] * a l k) / 8 := by
          simp only [← Finset.sum_sub_distrib, Finset.sum_div, twoFormOfMatrix_apply]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by rw [h]; ring
  have h3 : ((S.cliffordTwoForm i x β * T).trace).re =
      -(1 / 2) * ∑ k, ∑ l, β ![b k, b l] * a k l := by
    rw [cliffordTwoForm_eq_sum _ hb, trace_mul_comm]
    simp only [Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum, trace_neg,
      Complex.smul_re, Complex.re_sum, Complex.neg_re, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib, a, neg_mul]
  rw [h3, h2]
  ring

/-- A matrix orthogonal to one and to three products of two of the Clifford matrices vanishes. -/
theorem eq_zero_of_trace_eq_zero (hx : x ∈ S.baseSet i)
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0)
    {D : Matrix (Fin 2) (Fin 2) ℂ} (h0 : D.trace = 0)
    (h : ∀ l : Fin 4, l ≠ 0 → (D * ((S.clifford i x (b 0))ᴴ * S.clifford i x (b l))).trace = 0) :
    D = 0 := by
  have hP := isUnitaryClifford_clifford (S := S) hx hb
  set W : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun l => (S.clifford i x (b 0))ᴴ * S.clifford i x (b l)
  have hW : ∀ k l, (W k)ᴴ * W l = (S.clifford i x (b k))ᴴ * S.clifford i x (b l) := fun k l => by
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S.clifford i x (b 0)), hP.self_mul_conjTranspose, Matrix.one_mul]
  have hli : LinearIndependent ℂ W := by
    refine Fintype.linearIndependent_iff.2 fun c hc k => ?_
    have := congrArg (fun X => ((W k)ᴴ * X).trace) hc
    simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, hW, Matrix.mul_zero,
      trace_zero] at this
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [hP.trace_eq_zero hl.symm, smul_zero])
      (fun hk => absurd (Finset.mem_univ k) hk), hP.conjTranspose_mul_self] at this
    simpa using this
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_matrix])
  have hall : (Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp (LinearMap.mulLeft ℂ D) = 0 := by
    refine LinearMap.ext_on_range hspan fun l => ?_
    rcases eq_or_ne l 0 with rfl | hl
    · simp [W, hP.conjTranspose_mul_self, h0]
    · simpa [W] using h l hl
  have := LinearMap.congr_fun hall Dᴴ
  open scoped ComplexOrder in
    exact trace_mul_conjTranspose_self_eq_zero_iff.1 (by simpa using this)

/-- A sum over pairs of an alternating table is twice that over increasing pairs. -/
theorem sum_sum_smul_eq {A : Type*} [AddCommGroup A] [Module ℝ A] (s : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ k l, s l k = -s k l) (F : Fin 4 → Fin 4 → A)
    (hF : ∀ k l, k ≠ l → F l k = -F k l) :
    ∑ k, ∑ l, s k l • F k l = (2 : ℝ) • (s 0 1 • F 0 1 + s 0 2 • F 0 2 + s 0 3 • F 0 3 +
      s 1 2 • F 1 2 + s 3 1 • F 3 1 + s 2 3 • F 2 3) := by
  have h0 : ∀ k, s k k = 0 := fun k => by linarith [hs k k]
  simp only [Fin.sum_univ_four, h0, zero_smul, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 3 1, hs 2 3,
    hF 0 1 (by decide), hF 0 2 (by decide), hF 0 3 (by decide), hF 1 2 (by decide),
    hF 3 1 (by decide), hF 2 3 (by decide), neg_smul, smul_neg, neg_neg]
  module

/-- The action of a self-dual form by three values in a positive orthonormal basis. -/
theorem cliffordTwoForm_eq_three (hx : x ∈ S.baseSet i)
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0)
    (ho : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : hodgeStar g o 2 β x = β x) :
    S.cliffordTwoForm i x (β x) =
      (-2 : ℝ) • (β x ![b 0, b 1] • ((S.clifford i x (b 0))ᴴ * S.clifford i x (b 1)) +
        β x ![b 0, b 2] • ((S.clifford i x (b 0))ᴴ * S.clifford i x (b 2)) +
        β x ![b 0, b 3] • ((S.clifford i x (b 0))ᴴ * S.clifford i x (b 3))) := by
  obtain ⟨e1, e2, e3⟩ := clifford_pairs_eq (S := S) hx hb ho
  obtain ⟨a1, a2, a3⟩ :=
    (hodgeStar_two_form_eq_self_iff g o finrank_euclideanSpace_fin b hb ho β).1 hβ
  have h := isUnitaryClifford_clifford (S := S) hx hb
  rw [cliffordTwoForm_eq_sum _ hb,
    sum_sum_smul_eq (fun k l => β x ![b k, b l]) (fun k l => (β x).apply_pair_swap _ _) _
      (fun k l hkl => by rw [h.conjTranspose_mul_swap hkl, neg_neg])]
  simp only [← a1, ← a2, ← a3, ← e1, ← e2, ← e3]
  module

/-- Products of three pairs are orthogonal, of square minus one. -/
theorem trace_pair_mul_pair (hx : x ∈ S.baseSet i)
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) {k l : Fin 4} (hk : k ≠ 0)
    (hl : l ≠ 0) :
    (((S.clifford i x (b 0))ᴴ * S.clifford i x (b k)) *
      ((S.clifford i x (b 0))ᴴ * S.clifford i x (b l))).trace = if k = l then -2 else 0 := by
  have h := isUnitaryClifford_clifford (S := S) hx hb
  rw [show ((S.clifford i x (b 0))ᴴ * S.clifford i x (b k)) *
      ((S.clifford i x (b 0))ᴴ * S.clifford i x (b l)) =
        -((S.clifford i x (b k))ᴴ * S.clifford i x (b l)) by
    conv_lhs => arg 1; rw [← neg_neg ((S.clifford i x (b 0))ᴴ * S.clifford i x (b k)),
      ← h.conjTranspose_mul_swap hk.symm]
    rw [Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (S.clifford i x (b 0)),
      h.self_mul_conjTranspose, Matrix.one_mul], trace_neg]
  split_ifs with hkl
  · subst hkl; simp [h.conjTranspose_mul_self]
  · rw [h.trace_eq_zero hkl, neg_zero]

/-- **A self-dual form is recovered from its action.** -/
theorem twoFormOfMatrix_cliffordTwoForm (hx : x ∈ S.baseSet i)
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : hodgeStar g o 2 β x = β x) :
    S.twoFormOfMatrix i x (S.cliffordTwoForm i x (β x)) = β x := by
  classical
  obtain ⟨B, hB, ho⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  set α : (y : M) → TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ :=
    Function.update β x (S.twoFormOfMatrix i x (S.cliffordTwoForm i x (β x)))
  have hα : α x = S.twoFormOfMatrix i x (S.cliffordTwoForm i x (β x)) :=
    Function.update_self ..
  have key : ∀ l : Fin 4, l ≠ 0 → α x ![B 0, B l] = β x ![B 0, B l] := fun l hl => by
    rw [hα, twoFormOfMatrix_apply_basis hx hB _ hl.symm, cliffordTwoForm_eq_three hx hB ho hβ]
    simp only [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add,
      trace_pair_mul_pair hx hB (show (1 : Fin 4) ≠ 0 by decide) hl,
      trace_pair_mul_pair hx hB (show (2 : Fin 4) ≠ 0 by decide) hl,
      trace_pair_mul_pair hx hB (show (3 : Fin 4) ≠ 0 by decide) hl]
    fin_cases l <;> simp at hl ⊢ <;> ring
  obtain ⟨a1, a2, a3⟩ := (hodgeStar_two_form_eq_self_iff g o finrank_euclideanSpace_fin B hB ho
    α).1 (hodgeStar_twoFormOfMatrix hx hα)
  obtain ⟨c1, c2, c3⟩ :=
    (hodgeStar_two_form_eq_self_iff g o finrank_euclideanSpace_fin B hB ho β).1 hβ
  have k1 := key 1 (by decide)
  have k2 := key 2 (by decide)
  have k3 := key 3 (by decide)
  rw [← hα]
  refine ContinuousAlternatingMap.ext_pair_of_basis B fun k l hkl => ?_
  fin_cases k <;> fin_cases l <;> first
    | exact absurd hkl (by decide)
    | exact k1
    | exact k2
    | exact k3
    | exact a3.symm.trans (k3.trans c3)
    | exact a1.symm.trans (k1.trans c1)
    | exact ((α x).apply_pair_swap (B 3) (B 1)).trans
        ((congrArg (-·) (a2.symm.trans (k2.trans c2))).trans
          ((β x).apply_pair_swap (B 3) (B 1)).symm)

/-- **Every trace-free skew-Hermitian matrix is the action of its form.** -/
theorem cliffordTwoForm_twoFormOfMatrix (hx : x ∈ S.baseSet i) {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : Tᴴ = -T) (h0 : T.trace = 0) :
    S.cliffordTwoForm i x (S.twoFormOfMatrix i x T) = T := by
  classical
  obtain ⟨B, hB, ho⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  set α : (y : M) → TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ :=
    Function.update 0 x (S.twoFormOfMatrix i x T)
  have hα : α x = S.twoFormOfMatrix i x T := Function.update_self ..
  have h := isUnitaryClifford_clifford (S := S) hx hB
  have hreal : ∀ l : Fin 4, l ≠ 0 →
      ((T * ((S.clifford i x (B 0))ᴴ * S.clifford i x (B l))).trace).im = 0 := fun l hl => by
    have e : (T * ((S.clifford i x (B 0))ᴴ * S.clifford i x (B l)))ᴴ =
        ((S.clifford i x (B 0))ᴴ * S.clifford i x (B l)) * T := by
      rw [conjTranspose_mul, hT, conjTranspose_mul, conjTranspose_conjTranspose,
        h.conjTranspose_mul_swap hl.symm, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have e' := congrArg (fun X => Complex.im (Matrix.trace X)) e
    simp only [trace_conjTranspose, Complex.star_def, Complex.conj_im,
      trace_mul_comm _ T] at e'
    linarith
  rw [← sub_eq_zero]
  refine eq_zero_of_trace_eq_zero hx hB (by rw [trace_sub, trace_cliffordTwoForm hx, h0, sub_zero])
    fun l hl => ?_
  rw [Matrix.sub_mul, trace_sub, ← hα,
    cliffordTwoForm_eq_three hx hB ho (hodgeStar_twoFormOfMatrix hx hα), hα]
  simp only [twoFormOfMatrix_apply_basis hx hB T (show (0 : Fin 4) ≠ 1 by decide),
    twoFormOfMatrix_apply_basis hx hB T (show (0 : Fin 4) ≠ 2 by decide),
    twoFormOfMatrix_apply_basis hx hB T (show (0 : Fin 4) ≠ 3 by decide), Matrix.smul_mul,
    Matrix.add_mul, trace_smul, trace_add,
    trace_pair_mul_pair hx hB (show (1 : Fin 4) ≠ 0 by decide) hl,
    trace_pair_mul_pair hx hB (show (2 : Fin 4) ≠ 0 by decide) hl,
    trace_pair_mul_pair hx hB (show (3 : Fin 4) ≠ 0 by decide) hl]
  have hl' := hreal l hl
  fin_cases l <;> simp [Complex.ext_iff] at hl hl' ⊢ <;> simp [hl'] <;> ring

/-- **The norm of the action** of a self-dual form. -/
theorem re_trace_conjTranspose_mul_cliffordTwoForm (hx : x ∈ S.baseSet i)
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0)
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : hodgeStar g o 2 β x = β x) :
    (((S.cliffordTwoForm i x (β x))ᴴ * S.cliffordTwoForm i x (β x)).trace).re =
      2 * ∑ k, ∑ l, β x ![b k, b l] ^ 2 := by
  rw [conjTranspose_cliffordTwoForm, Matrix.neg_mul, trace_neg, Complex.neg_re,
    re_trace_cliffordTwoForm_mul hb, twoFormOfMatrix_cliffordTwoForm hx hβ]
  simp [sq]

end Manifold.SpincStructureFour
