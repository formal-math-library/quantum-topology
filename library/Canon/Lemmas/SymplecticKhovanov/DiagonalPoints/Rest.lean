import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularValues

/-!
# Diagonal matrices rest under transport

The tangent vectors of the fibres of the slice at a matrix of diagonal blocks have zero diagonal, so
they are orthogonal to all such matrices.  Hence curves of diagonal matrices are lines of parallel
transport, whatever the rescaling, and diagonal matrices rest under the Liouville flow.

## Main definitions

* `SymplecticKhovanov.IsDiagonal`
* `SymplecticKhovanov.IsRigid`

## Main results

* `SymplecticKhovanov.isTransportLine_of_isRigid`
* `SymplecticKhovanov.IsRigid.isLiouvilleLine`
* `SymplecticKhovanov.tail_eq_zero_of_mem_tangent`
-/

open EmbeddedKahler Polynomial FurtherProofs.SeidelSmith
open scoped InnerProductSpace

namespace SymplecticKhovanov

variable {n : ℕ}

/-- The blocks of the point `y` of the slice are diagonal. -/
def IsDiagonal (y : Slice n) : Prop :=
  ∀ i, y.1 (i, 0, 1) = 0 ∧ y.1 (i, 1, 0) = 0

/-- The subset `Y` of the slice contains the diagonal matrix `y`, and its tangent vectors there have
zero diagonal. -/
structure IsRigid (Y : Set (Slice n)) (y : Slice n) : Prop where
  mem : y ∈ Y
  isDiagonal : IsDiagonal y
  tail_eq_zero : ∀ v ∈ tangent Y y, tail v 0 0 = 0 ∧ tail v 1 1 = 0

/-- Diagonal matrices are orthogonal to those with zero diagonal. -/
theorem IsDiagonal.inner_eq_zero {y v : Slice n} (hy : IsDiagonal y)
    (hv : tail v 0 0 = 0 ∧ tail v 1 1 = 0) : ⟪y, v⟫_ℂ = 0 := by
  have h : ∀ i, v.1 (i, 0, 0) = 0 ∧ v.1 (i, 1, 1) = 0 := fun i => by
    rw [← coeff_tail, ← coeff_tail, hv.1, hv.2, coeff_zero]
    exact ⟨rfl, rfl⟩
  rw [Submodule.coe_inner, PiLp.inner_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  obtain ⟨i, a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp [h i, hy i]

/-- **Diagonal matrices rest under the Liouville flow.** -/
theorem IsRigid.isLiouvilleLine {Y : Set (Slice n)} {y : Slice n} (h : IsRigid Y y) (I : Set ℝ) :
    IsLiouvilleLine Y (fun _ => y) I := fun _ _ =>
  ⟨h.mem, 0, zero_mem _, hasDerivWithinAt_const _ _ _, fun w hw => by
    rw [zero_sub, inner_neg_left, inner_smul_left, h.isDiagonal.inner_eq_zero (h.tail_eq_zero w hw),
      mul_zero, neg_zero]⟩

/-- **Curves of diagonal matrices are lines of parallel transport.** -/
theorem isTransportLine_of_isRigid {F : ℝ → Set (Slice n)} {u : ℝ → Slice n}
    (hu : Differentiable ℝ u) (hd : ∀ s, IsDiagonal (u s)) {I : Set ℝ}
    (hF : ∀ s ∈ I, IsRigid (F s) (u s)) (σ : ℝ) : IsTransportLine F σ u I := fun s hs => by
  have h1 : ∀ p, (∀ r, (u r).1 p = 0) → (deriv u s).1 p = 0 := fun p hp =>
    ((((EuclideanSpace.proj (𝕜 := ℂ) p).comp
      (sliceDirection n).subtypeL).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (hu s).hasDerivAt).unique
          ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq (.of_forall hp))
  have h2 : IsDiagonal (deriv u s + ((σ / 2 : ℝ) : ℂ) • u s) := fun i => by
    simp [hd s i, h1 (i, 0, 1) fun r => (hd r i).1, h1 (i, 1, 0) fun r => (hd r i).2]
  exact ⟨(hF s hs).mem, _, (hu s).hasDerivAt.hasDerivWithinAt, fun w hw =>
    h2.inner_eq_zero ((hF s hs).tail_eq_zero w hw)⟩

/-- The derivative of a function that is constant on a subset vanishes on its tangent spaces. -/
theorem apply_eq_zero_of_mem_tangent {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {Y : Set E} {f : E → W} {f' : E →L[ℂ] W} {y v : E}
    (hf : HasFDerivAt f f' y) (hY : ∀ z ∈ Y, f z = f y) (hv : v ∈ tangent Y y) : f' v = 0 := by
  have h : tangent Y y ≤ LinearMap.ker (f'.restrictScalars ℝ).toLinearMap :=
    Submodule.span_le.2 fun w hw => (hf.restrictScalars ℝ).hasFDerivWithinAt.unique_on
      ((hasFDerivWithinAt_const (f y) y Y).congr hY rfl) hw
  exact h hv

/-- **Tangent vectors at a diagonal matrix have zero diagonal**, for subsets with one characteristic
polynomial, if the polynomials `g P` and `g Q` of the two coordinates have only the factor `g` in
common, which also divides the diagonal of the vector. -/
theorem tail_eq_zero_of_mem_tangent {Y : Set (Slice n)} {y v : Slice n} {g P Q : ℂ[X]}
    (hy : blockPolynomial y = Matrix.diagonal ![g * P, g * Q]) (hPQ : IsCoprime P Q)
    (hY : ∀ z ∈ Y, (blockPolynomial z).det = (blockPolynomial y).det) (hv : v ∈ tangent Y y)
    (hg : ∀ a, g ∣ tail v a a) : tail v 0 0 = 0 ∧ tail v 1 1 = 0 := by
  have h0 : mixedDet (blockPolynomial y) (tail v) = 0 := by
    ext k
    have h := apply_eq_zero_of_mem_tangent ((contDiff_apply_det (lcoeff ℂ k)).differentiable
      (by simp) y).hasFDerivAt (fun z hz => by rw [hY z hz]) hv
    rw [fderiv_apply_det] at h
    simpa using h
  have h1 : ∀ a, (tail v a a).degree < (blockPolynomial y a a).degree := fun a =>
    (degree_tail_lt v a a).trans_le (le_degree_of_ne_zero (by simp [coeff_blockPolynomial]))
  obtain ⟨S, hS⟩ := hg 0
  obtain ⟨T, hT⟩ := hg 1
  have hg0 : g ≠ 0 := fun hg0 => by
    have := h1 0
    simp [hy, hg0] at this
  have h2 : P * T + Q * S = 0 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hg0) ?_
    rw [mixedDet, hS, hT, hy] at h0
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.diagonal_apply_ne _ zero_ne_one, Matrix.diagonal_apply_ne _ one_ne_zero, zero_mul,
      sub_zero] at h0
    linear_combination h0
  refine ⟨eq_zero_of_dvd_of_degree_lt ?_ (h1 0), eq_zero_of_dvd_of_degree_lt ?_ (h1 1)⟩
  · rw [hy, hS]
    exact mul_dvd_mul_left _ (hPQ.dvd_of_dvd_mul_left ⟨-T, by linear_combination h2⟩)
  · rw [hy, hT]
    exact mul_dvd_mul_left _ (hPQ.symm.dvd_of_dvd_mul_left ⟨-S, by linear_combination h2⟩)

end SymplecticKhovanov
