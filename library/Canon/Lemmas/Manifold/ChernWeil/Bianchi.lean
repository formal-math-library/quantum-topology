/-
The Bianchi identity for a polynomial in the curvature of a matrix of one-forms.
-/
import Canon.Lemmas.Manifold.ChernWeil.AevalDerivative
import Canon.Lemmas.Manifold.ChernWeil.FormValue

/-!
# The Bianchi identity for polynomials in the curvature

Let `θ` be a matrix of one-forms and `Ω = dθ - θ ∧ θ` its curvature.  The derivative of `Ω` is a
commutator with `θ`, so that the derivative of `P(Ω)` vanishes for an invariant polynomial `P`.
Here this is an identity between elements of an exterior algebra.
-/

open scoped IsMulCommutative

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

section Bianchi

variable {𝕂 A κ ι : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A] [Fintype κ] [Fintype ι] (x : κ → A)

/-- A double sum of products as a sum of multiples of the first factors. -/
theorem sum_smul_mul_eq (d : κ → κ → 𝕂) :
    ∑ pq : κ × κ, d pq.1 pq.2 • (x pq.1 * x pq.2) = ∑ r, x r * ∑ p, d r p • x p := by
  simp only [Finset.mul_sum, Fintype.sum_prod_type, mul_smul_comm]

/-- A double sum of products with coefficients that are products. -/
theorem sum_mul_smul_mul_eq (f g : κ → 𝕂) :
    ∑ pq : κ × κ, (f pq.1 * g pq.2) • (x pq.1 * x pq.2) = (∑ p, f p • x p) * ∑ q, g q • x q := by
  simp only [Finset.sum_mul_sum, Fintype.sum_prod_type, smul_mul_smul_comm]

/-- Symmetric coefficients give zero for anticommuting elements. -/
theorem sum_smul_mul_eq_zero [CharZero 𝕂] (hx : ∀ p q, x p * x q = -(x q * x p)) {d : κ → κ → 𝕂}
    (hd : ∀ p q, d p q = d q p) : ∑ pq : κ × κ, d pq.1 pq.2 • (x pq.1 * x pq.2) = 0 := by
  have h : ∑ pq : κ × κ, d pq.1 pq.2 • (x pq.1 * x pq.2) =
      -∑ pq : κ × κ, d pq.1 pq.2 • (x pq.1 * x pq.2) := by
    conv_lhs => rw [← (Equiv.prodComm κ κ).sum_comp]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun pq _ => ?_
    rw [← smul_neg, ← hx, hd]
    rfl
  have h2 : (2 : 𝕂) • ∑ pq : κ × κ, d pq.1 pq.2 • (x pq.1 * x pq.2) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero, ← h]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

variable (w : ι → ι → κ → 𝕂) (d : ι → ι → κ → κ → 𝕂)

/-- The two-form `∑ (d_ij - w_i w_j) x_p x_q` of a matrix of one-forms `w` with derivatives `d`. -/
theorem sum_curvature_eq (i j : ι) :
    ∑ pq : κ × κ, (d i j pq.1 pq.2 - ∑ k, w i k pq.1 * w k j pq.2) • (x pq.1 * x pq.2) =
      ∑ pq : κ × κ, d i j pq.1 pq.2 • (x pq.1 * x pq.2) -
        ∑ k, (∑ p, w i k p • x p) * ∑ q, w k j q • x q := by
  simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ← sum_mul_smul_mul_eq]
  rw [Finset.sum_comm]

/-- Associativity of a matrix product between a row and a column. -/
theorem sum_mul_sum_mul {J : Type*} [Fintype J] (y z : J → A) (a : J → J → A) :
    ∑ r, y r * ∑ q, a r q * z q = ∑ q, (∑ r, y r * a r q) * z q := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- **The Bianchi identity**, for anticommuting elements `x`. -/
theorem sum_mul_derivative_eq [CharZero 𝕂] (hx : ∀ p q, x p * x q = -(x q * x p))
    {s : ι → ι → κ → κ → κ → 𝕂} (hs : ∀ i j r p q, s i j r p q = s i j p r q) (i j : ι) :
    ∑ r, x r * ∑ pq : κ × κ, (s i j r pq.1 pq.2 -
        ∑ k, (d i k r pq.1 * w k j pq.2 + w i k pq.1 * d k j r pq.2)) • (x pq.1 * x pq.2) =
      ∑ k, ((∑ p, w i k p • x p) * ∑ pq : κ × κ, (d k j pq.1 pq.2 -
          ∑ l, w k l pq.1 * w l j pq.2) • (x pq.1 * x pq.2) -
        (∑ pq : κ × κ, (d i k pq.1 pq.2 - ∑ l, w i l pq.1 * w l k pq.2) • (x pq.1 * x pq.2)) *
          ∑ q, w k j q • x q) := by
  have h1 : ∑ r, x r * ∑ pq : κ × κ, s i j r pq.1 pq.2 • (x pq.1 * x pq.2) = 0 := by
    have e : ∀ r, ∑ pq : κ × κ, s i j r pq.1 pq.2 • (x pq.1 * x pq.2) =
        ∑ q, (∑ p, s i j r p q • x p) * x q := fun r => by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_mul, smul_mul_assoc]
    simp only [e, sum_mul_sum_mul x x]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [← sum_smul_mul_eq x fun r p => s i j r p q,
      sum_smul_mul_eq_zero x hx fun p r => hs i j p r q, zero_mul]
  have h2 : ∀ k, ∑ r, x r * ∑ pq : κ × κ, (d i k r pq.1 * w k j pq.2) • (x pq.1 * x pq.2) =
      (∑ pq : κ × κ, d i k pq.1 pq.2 • (x pq.1 * x pq.2)) * ∑ q, w k j q • x q := by
    intro k
    simp only [sum_mul_smul_mul_eq, ← mul_assoc, ← Finset.sum_mul, sum_smul_mul_eq]
  have hc : ∀ (f : κ → 𝕂) r, x r * ∑ p, f p • x p = -((∑ p, f p • x p) * x r) := fun f r => by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_smul_comm,
      smul_mul_assoc, hx r, smul_neg]
  have h3 : ∀ k, ∑ r, x r * ∑ pq : κ × κ, (w i k pq.1 * d k j r pq.2) • (x pq.1 * x pq.2) =
      -((∑ p, w i k p • x p) * ∑ pq : κ × κ, d k j pq.1 pq.2 • (x pq.1 * x pq.2)) := by
    intro k
    simp only [sum_mul_smul_mul_eq, ← mul_assoc, hc, neg_mul, Finset.sum_neg_distrib]
    rw [sum_smul_mul_eq, Finset.mul_sum]
    simp only [mul_assoc]
  have h5 : ∀ r, ∑ pq : κ × κ, (s i j r pq.1 pq.2 -
        ∑ k, (d i k r pq.1 * w k j pq.2 + w i k pq.1 * d k j r pq.2)) • (x pq.1 * x pq.2) =
      ∑ pq : κ × κ, s i j r pq.1 pq.2 • (x pq.1 * x pq.2) -
        ∑ k, (∑ pq : κ × κ, (d i k r pq.1 * w k j pq.2) • (x pq.1 * x pq.2) +
          ∑ pq : κ × κ, (w i k pq.1 * d k j r pq.2) • (x pq.1 * x pq.2)) := by
    intro r
    simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, add_smul, Finset.sum_add_distrib]
    congr 2 <;> exact Finset.sum_comm
  have h6 : ∑ r, x r * ∑ k, (∑ pq : κ × κ, (d i k r pq.1 * w k j pq.2) • (x pq.1 * x pq.2) +
        ∑ pq : κ × κ, (w i k pq.1 * d k j r pq.2) • (x pq.1 * x pq.2)) =
      ∑ k, (∑ r, x r * ∑ pq : κ × κ, (d i k r pq.1 * w k j pq.2) • (x pq.1 * x pq.2) +
        ∑ r, x r * ∑ pq : κ × κ, (w i k pq.1 * d k j r pq.2) • (x pq.1 * x pq.2)) := by
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
  simp only [h5, mul_sub, Finset.sum_sub_distrib, h1, h6, h2, h3, sum_curvature_eq, sub_mul]
  rw [sum_mul_sum_mul (fun k => ∑ p, w i k p • x p) (fun l => ∑ q, w l j q • x q)
    fun k l => ∑ p, w k l p • x p]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

end Bianchi

section Invariance

variable {𝕂 T : Type*} [NormedField 𝕂] [NormedAlgebra ℝ 𝕂] [AddCommGroup T] [Module ℝ T]

/-- The elements of even degree of an exterior algebra are central. -/
theorem commute_coe (x : CliffordAlgebra.even (0 : QuadraticForm 𝕂 (T →ₗ[ℝ] 𝕂)))
    (y : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) :
    Commute (x : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) y :=
  CliffordAlgebra.even_induction (0 : QuadraticForm 𝕂 (T →ₗ[ℝ] 𝕂))
    (motive := fun x _ => ∀ y : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂), Commute x y)
    (fun r y => Algebra.commutes r y) (fun _ _ _ _ ihx ihy z => (ihx z).add_left (ihy z))
    (fun m₁ m₂ _ _ ih z => (ExteriorAlgebra.commute_ι_mul_ι m₁ m₂ z).mul_left (ih z)) x.1 x.2 y

variable {ι : Type*} [Fintype ι] {P : MvPolynomial (ι × ι) 𝕂}

/-- **The derivatives of an invariant polynomial annihilate commutators.** -/
theorem sum_pderiv_mul_commutator (hP : Matrix.IsInvariantPolynomial P)
    (W : ι × ι → CliffordAlgebra.even (0 : QuadraticForm 𝕂 (T →ₗ[ℝ] 𝕂)))
    (a : ι → ι → ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) :
    ∑ ij : ι × ι, ((MvPolynomial.aeval W (MvPolynomial.pderiv ij P) : CliffordAlgebra.even 0) :
        ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) *
      ∑ k, (a ij.1 k * (W (k, ij.2) : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) -
        (W (ij.1, k) : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) * a k ij.2) = 0 := by
  set p : ι → ι → CliffordAlgebra.even (0 : QuadraticForm 𝕂 (T →ₗ[ℝ] 𝕂)) := fun i j =>
    MvPolynomial.aeval W (MvPolynomial.pderiv (i, j) P) with hp
  have h1 : ∀ i j k, (p i j : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) * (a i k * W (k, j)) =
      (p i j * W (k, j) : CliffordAlgebra.even 0) * a i k := fun i j k => by
    rw [Subalgebra.coe_mul, mul_assoc, (commute_coe (W (k, j)) (a i k)).eq]
  have h2 : ∀ i j k, (p i j : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) * (W (i, k) * a k j) =
      (p i j * W (i, k) : CliffordAlgebra.even 0) * a k j := fun i j k => by
    rw [Subalgebra.coe_mul, mul_assoc]
  have h3 : ∑ i, ∑ j, ∑ k, ((p i j * W (k, j) : CliffordAlgebra.even 0) :
        ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) * a i k =
      ∑ i, ∑ k, ((∑ j, p i j * W (k, j) : CliffordAlgebra.even 0) :
        ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) * a i k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
  have h4 : ∑ i, ∑ j, ∑ k, ((p i j * W (i, k) : CliffordAlgebra.even 0) :
        ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) * a k j =
      ∑ k, ∑ j, ((∑ i, p i j * W (i, k) : CliffordAlgebra.even 0) :
        ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) * a k j := by
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => h1 i j k).trans (h3.trans (Eq.trans ?_ (h4.symm.trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => (h2 i j k).symm))))
  simp only [hp, sum_aeval_pderiv_mul_eq hP W]

end Invariance

end ChernWeil
