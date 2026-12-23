import Canon.Lemmas.QuantumTeichmuller.Convergence
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.FlatDirections

/-!
# The integrand of a partition function

In a direction in which the arguments of the dilogarithms vanish, the integrand of a partition
function is multiplied by the exponential of a linear phase.  Its product with a test function of
further variables decreases rapidly in the arguments of the dilogarithms and these variables.

## Main results

* `StatementNotions.integrand_add`
* `StatementNotions.exists_norm_integrand_mul_le`
-/

noncomputable section

open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped Real SchwartzMap

namespace StatementNotions

variable {X : OrderedTriangulation} {b : ℂ} {Q : ℝ}

/-- Values with equal last entries, added to the variables of a tetrahedron, multiply its weight by
a phase. -/
theorem tetrahedralFactor_add (b : ℂ) (ε : ℤˣ) (a₁ a₃ : ℝ) (x y : Fin 4 → ℝ) (h : y 3 = y 2) :
    tetrahedralFactor b ε a₁ a₃ (x + y) = tetrahedralFactor b ε a₁ a₃ x *
      Complex.exp (2 * π * Complex.I * (((ε : ℤ) : ℝ) * (y 0 * (x 3 - x 2)) : ℝ)) := by
  have hd : (((x + y) 3 : ℝ) : ℂ) - ((x + y) 2 : ℝ) = x 3 - x 2 := by
    rw [Pi.add_apply, Pi.add_apply, h]
    push_cast
    ring
  have hw : ∀ β γ : ℂ, Complex.exp (2 * π * Complex.I * (x 3 - x 2) * (((x + y) 0 : ℝ) + β) + γ) =
      Complex.exp (2 * π * Complex.I * (y 0 * (x 3 - x 2) : ℝ)) *
        Complex.exp (2 * π * Complex.I * (x 3 - x 2) * (x 0 + β) + γ) := fun β γ => by
    rw [← Complex.exp_add, Pi.add_apply]
    congr 1
    push_cast
    ring
  rw [mul_comm]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [tetrahedralFactor, hd, hw, if_true, Units.val_one, Int.cast_one, one_mul,
      mul_div_assoc]
  · simp only [tetrahedralFactor, hd, hw, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), mul_div_assoc,
      map_mul, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofNat]

/-- In a direction in which the arguments of the dilogarithms vanish, the integrand is multiplied by
the exponential of a linear phase. -/
theorem integrand_add (α : X.Shape) {k : X.Face → ℝ} (hk : X.shearVar k = 0)
    (x : X.Face → ℝ) : α.integrand b (x + k) =
      α.integrand b x * Complex.exp (2 * π * Complex.I * (phaseForm X k x : ℝ)) := by
  rw [phaseForm_apply, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, Shape.integrand,
    Shape.integrand, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ => tetrahedralFactor_add b (X.sign t) _ _
    (fun i => x (X.face t i)) (fun i => k (X.face t i)) (sub_eq_zero.1 (congrFun hk t))

/-- The integrand times a test function of further variables decreases rapidly in the arguments of
the dilogarithms and these variables. -/
theorem exists_norm_integrand_mul_le (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : 𝓢(E, ℂ)) (n : ℕ) :
    ∃ C, ∀ (x : X.Face → ℝ) (z : E), ‖α.integrand b x * φ z‖ ≤
      C * (1 + ‖X.shearVar x‖ + ‖z‖) ^ (-(n : ℝ)) := by
  obtain ⟨κ, hκ, hdec⟩ := AndersenKashaev.exists_mul_norm_le
    (Φ := fun u : X.Tet → ℝ => -∑ t, weightRate Q (α.angle t 0 / π) (α.angle t 2 / π) (u t))
    (by
      unfold weightRate
      exact (continuous_finsetSum _ fun t _ => by fun_prop).neg)
    (fun r hr u => by
      simp only [Pi.smul_apply, smul_eq_mul, weightRate_mul hr, ← Finset.mul_sum, mul_neg])
    (fun u hu => by
      obtain ⟨t, ht⟩ := Function.ne_iff.1 hu
      exact neg_pos.2 (Finset.sum_neg' (fun t _ => α.weightRate_nonpos hQ t _)
        ⟨t, Finset.mem_univ t, α.weightRate_neg hQ t ht⟩))
  obtain ⟨C, hC⟩ := α.exists_norm_integrand_bounds hQ hb
  set M : ℝ := 2 ^ n * (Finset.Iic (n, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) φ
  have hM : ∀ y, (1 + ‖y‖) ^ n * ‖φ y‖ ≤ M := fun y => by
    simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (n, 0)) le_rfl le_rfl φ y
  set δ : ℝ := min 1 κ
  have hδ : 0 < δ := lt_min one_pos hκ
  refine ⟨Real.exp C * (Real.exp 1 * n.factorial) * M / δ ^ n, fun x z => ?_⟩
  set R : ℝ := -α.totalRate Q x with hR
  set B : ℝ := ‖z‖
  have hR0 : 0 ≤ R := neg_nonneg.2 (Finset.sum_nonpos fun t _ => α.weightRate_nonpos hQ t _)
  have hB0 : 0 ≤ B := norm_nonneg _
  have hp : 0 < 1 + ‖X.shearVar x‖ + B := by positivity
  have h1 : δ * (1 + ‖X.shearVar x‖ + B) ≤ (1 + R) * (1 + B) := by
    have h : κ * ‖X.shearVar x‖ ≤ R := hdec (X.shearVar x)
    have h4 : δ * ‖X.shearVar x‖ ≤ κ * ‖X.shearVar x‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    nlinarith [min_le_left 1 κ, mul_nonneg hR0 hB0]
  have h2 : Real.exp (-R) * (1 + R) ^ n ≤ Real.exp 1 * n.factorial := by
    have h := Real.pow_div_factorial_le_exp (1 + R) (by positivity) n
    rw [div_le_iff₀ (by positivity)] at h
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have h3 : ‖α.integrand b x‖ ≤ Real.exp C * Real.exp (-R) := by
    rw [← Real.exp_add, hR, neg_neg, add_comm]
    exact (hC x).2
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, norm_mul, div_mul_eq_mul_div, ← div_eq_mul_inv,
    div_div, mul_comm (_ ^ n), ← mul_pow, le_div_iff₀ (by positivity)]
  calc ‖α.integrand b x‖ * ‖φ z‖ * (δ * (1 + ‖X.shearVar x‖ + B)) ^ n
      ≤ ‖α.integrand b x‖ * ‖φ z‖ * ((1 + R) * (1 + B)) ^ n := by gcongr
    _ = ‖α.integrand b x‖ * (1 + R) ^ n * ((1 + B) ^ n * ‖φ z‖) := by
        rw [mul_pow]
        ring
    _ ≤ Real.exp C * Real.exp (-R) * (1 + R) ^ n * M := by
        gcongr
        exact hM _
    _ = Real.exp C * (Real.exp (-R) * (1 + R) ^ n) * M := by ring
    _ ≤ _ := by gcongr

end StatementNotions

end
