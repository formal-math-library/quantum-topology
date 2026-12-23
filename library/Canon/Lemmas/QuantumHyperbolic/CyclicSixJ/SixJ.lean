/-
The matrix quantum dilogarithm as the matrix of 6j-symbols of the quantum Borel algebra.
-/
import Canon.Lemmas.QuantumHyperbolic.CyclicSixJ.ClebschGordan

/-!
# The 6j-symbols of the quantum Borel algebra

Three standard cyclic representations `ρ`, `μ`, `ν` of the quantum Borel algebra have a product `σ`,
which embeds into their tensor product in two ways: through a product of `ρ` and `μ`, or through a
product of `μ` and `ν`. The Clebsch–Gordan operators give a basis of embeddings for each way, and
the 6j-symbols are the entries of the matrix between the two bases. This file proves Kashaev's
theorem that this matrix is the matrix quantum dilogarithm.

## Main results

* `QuantumHyperbolic.StandardRep.IsProduct.exists_sixJ`: the 6j-symbols of three standard
  representations are the entries of a matrix quantum dilogarithm, up to one `N`-th root of unity.
* `QuantumHyperbolic.exists_matrixDilog_eq`: every matrix quantum dilogarithm is obtained.
-/

noncomputable section

open scoped TensorProduct
open SpineCalculus.Dilogarithm

namespace QuantumHyperbolic

variable {N : ℕ} [NeZero N]

/-- The coordinates of a Clebsch–Gordan operator are the entries of the matrix dilogarithm. -/
theorem coord_clebschGordan_single (ρ μ σ : StandardRep) (α i j k : ZMod N) :
    coord N (clebschGordan N ρ μ σ α (Pi.single k 1)) (i, j) =
      matrixDilog N (ρ.t * μ.x) (ρ.x / μ.t) σ.x α k i j := by
  rw [coord_clebschGordan]
  obtain rfl | hk := eq_or_ne (i + j) k
  · simp
  · simp [matrixDilog, hk]

variable (N) in
/-- The coordinates of the tensors of three vectors. -/
def coordThree : (ZMod N → ℂ) ⊗[ℂ] ((ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ)) ≃ₗ[ℂ]
    ZMod N × ZMod N × ZMod N → ℂ :=
  ((Pi.basisFun ℂ (ZMod N)).tensorProduct
    ((Pi.basisFun ℂ (ZMod N)).tensorProduct (Pi.basisFun ℂ (ZMod N)))).equivFun

theorem coordThree_tmul (v : ZMod N → ℂ) (T : (ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ))
    (i j k : ZMod N) : coordThree N (v ⊗ₜ T) (i, j, k) = v i * coord N T (j, k) := by
  simp [coordThree, coord, Module.Basis.equivFun_apply, mul_comm]

variable (K : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ))

/-- The coordinates of the image of a vector, from those of the images of the basis vectors. -/
theorem coord_apply_eq_sum (v : ZMod N → ℂ) (i j : ZMod N) :
    coord N (K v) (i, j) = ∑ m, coord N (K (Pi.single m 1)) (i, j) * v m := by
  have h := congrFun (LinearMap.pi_apply_eq_sum_univ ((coord N).toLinearMap ∘ₗ K) v) (i, j)
  have e (m : ZMod N) : (fun j => if m = j then (1 : ℂ) else 0) = Pi.single m 1 :=
    funext fun j => by simp [Pi.single_apply, eq_comm]
  simpa [e, mul_comm] using h

theorem coordThree_assoc_rTensor (T : (ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ)) (i j k : ZMod N) :
    coordThree N (TensorProduct.assoc ℂ _ _ _ (K.rTensor (ZMod N → ℂ) T)) (i, j, k) =
      ∑ m, coord N (K (Pi.single m 1)) (i, j) * coord N T (m, k) := by
  have h (S : (ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ)) (w : ZMod N → ℂ) :
      coordThree N (TensorProduct.assoc ℂ _ _ _ (S ⊗ₜ w)) (i, j, k) = coord N S (i, j) * w k := by
    induction S with
    | zero => simp
    | tmul u v => simp [coordThree_tmul, coord_tmul, mul_assoc]
    | add S S' h h' => simp only [TensorProduct.add_tmul, map_add, Pi.add_apply, h, h', add_mul]
  induction T with
  | zero => simp
  | tmul v w =>
    rw [LinearMap.rTensor_tmul, h, coord_apply_eq_sum, Finset.sum_mul]
    simp only [coord_tmul, mul_assoc]
  | add T T' h h' => simp only [map_add, Pi.add_apply, h, h', mul_add, Finset.sum_add_distrib]

theorem coordThree_lTensor (T : (ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ)) (i j k : ZMod N) :
    coordThree N (K.lTensor (ZMod N → ℂ) T) (i, j, k) =
      ∑ n, coord N (K (Pi.single n 1)) (j, k) * coord N T (i, n) := by
  induction T with
  | zero => simp
  | tmul v w =>
    simp only [LinearMap.lTensor_tmul, coordThree_tmul, coord_apply_eq_sum K w, coord_tmul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  | add T T' h h' => simp only [map_add, Pi.add_apply, h, h', mul_add, Finset.sum_add_distrib]

namespace StandardRep.IsProduct

variable {ρ μ ν ρμ μν σ : StandardRep}

omit [NeZero N] in
/-- Products of standard representations are associative. -/
theorem assoc (h₁ : IsProduct N ρ μ ρμ) (h₂ : IsProduct N μ ν μν) (h₃ : IsProduct N ρμ ν σ) :
    IsProduct N ρ μν σ where
  t_eq := by rw [h₃.t_eq, h₁.t_eq, h₂.t_eq, mul_assoc]
  x_pow := by
    have ht : (ρμ.t : ℂ) = ρ.t * μ.t := congrArg Units.val h₁.t_eq
    have ht' : (μν.t : ℂ) = μ.t * ν.t := congrArg Units.val h₂.t_eq
    rw [h₃.x_pow, h₁.x_pow, h₂.x_pow, ht, ht']
    field_simp
    ring

/-- **The matrix quantum dilogarithm is the matrix of 6j-symbols** of cyclic representations of the
quantum Borel algebra. Let `ρμ`, `μν` and `σ` be products of the standard representations `ρ` and
`μ`, of `μ` and `ν`, and of all three. The embeddings of `σ` into the tensor product of the three
that pass through `ρμ` are combinations of those that pass through `μν`, and the coefficients are
the entries of the matrix quantum dilogarithm at the point `(x_σ x_μ, x_ρ x_ν, x_ρμ x_μν)` of the
curve, up to one `N`-th root of unity, which comes from the branches of the function
`QuantumHyperbolic.dilogH`. -/
theorem exists_sixJ (hN : Odd N) (h₁ : IsProduct N ρ μ ρμ) (h₂ : IsProduct N μ ν μν)
    (h₃ : IsProduct N ρμ ν σ) : ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ α β,
      (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ
          (clebschGordan N ρ μ ρμ α).rTensor (ZMod N → ℂ) ∘ₗ clebschGordan N ρμ ν σ β =
        ξ • ∑ γ, ∑ δ, matrixDilog N (σ.x * μ.x) (ρ.x * ν.x) (ρμ.x * μν.x) α β γ δ •
          ((clebschGordan N μ ν μν δ).lTensor (ZMod N → ℂ) ∘ₗ clebschGordan N ρ μν σ γ) := by
  have h₄ := h₁.assoc h₂ h₃
  let x : Fin 5 → ℂ := ![μ.t * ν.x, ρμ.t * ν.x, ρ.t * μν.x, ρ.t * μ.x, σ.x * μ.x]
  let y : Fin 5 → ℂ := ![μ.x / ν.t, ρμ.x / ν.t, ρ.x / μν.t, ρ.x / μ.t, ρ.x * ν.x]
  let z : Fin 5 → ℂ := ![μν.x, σ.x, σ.x, ρμ.x, ρμ.x * μν.x]
  have hx (t) : x t ≠ 0 := by fin_cases t <;> simp [x]
  have hy (t) : y t ≠ 0 := by fin_cases t <;> simp [y]
  have hz (t) : z t ≠ 0 := by fin_cases t <;> simp [z]
  have hq (t) (α β γ δ : ZMod N) : dilogEntry N True ![y t, x t, -z t] 0 0 α β γ δ =
      matrixDilog N (x t) (y t) (z t) α β γ δ := by
    simp [dilogEntry, chargeScalar, chargeKernel]
  have ht : (ρμ.t : ℂ) = ρ.t * μ.t := congrArg Units.val h₁.t_eq
  have ht' : (μν.t : ℂ) = μ.t * ν.t := congrArg Units.val h₂.t_eq
  have hc (t) : (x t / z t) ^ N + (y t / z t) ^ N = 1 := by
    fin_cases t
    · exact h₂.curve
    · exact h₃.curve
    · exact h₄.curve
    · exact h₁.curve
    · have h : (ρμ.x * μν.x : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by simp)
      change (σ.x * μ.x / (ρμ.x * μν.x) : ℂ) ^ N + (ρ.x * ν.x / (ρμ.x * μν.x)) ^ N = 1
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq h, mul_pow, mul_pow, mul_pow, h₃.x_pow,
        h₁.x_pow, h₂.x_pow, ht, mul_pow]
      field_simp
      ring
  obtain ⟨ξ, hξ, h⟩ := dilogEntry_pentagon (q := fun t => ![y t, x t, -z t])
    (u := fun t => x t / z t) (v := fun t => y t / z t) (a := 0) (b := 0) hN (by simp) (by simp)
    hc (fun t => div_ne_zero (hx t) (hz t)) (fun t => div_ne_zero (hy t) (hz t))
    (by simp [x, z, ht]; field_simp) (by simp [x, z]; field_simp)
    (by simp [x, y, z]; field_simp) (by simp [x, y, z]; field_simp)
    (by simp [y, z, ht']; field_simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hξ0 : ξ ≠ 0 := fun h0 => by simp [h0, NeZero.ne N] at hξ
  refine ⟨ξ⁻¹, by rw [inv_pow, hξ, inv_one], fun α β => ?_⟩
  refine (Pi.basisFun ℂ (ZMod N)).ext fun l => (coordThree N).injective
    (funext fun ⟨i, j, k⟩ => ?_)
  have h' := h α β l i j k
  simp only [Pi.zero_apply, hq] at h'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, coordThree_assoc_rTensor,
    Pi.basisFun_apply]
  simp only [coord_clebschGordan_single, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
    map_sum, Pi.smul_apply, Finset.sum_apply, LinearMap.comp_apply, coordThree_lTensor,
    smul_eq_mul]
  rw [eq_inv_mul_iff_mul_eq₀ hξ0]
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun g _ => mul_comm _ _)) (h'.symm.trans ?_)
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => (mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _))

end StandardRep.IsProduct

/-- The matrix quantum dilogarithm depends on the ratios of its arguments only. -/
theorem matrixDilog_congr {x y z x' y' z' : ℂ} (hx : x / z = x' / z') (hy : y / z = y' / z') :
    matrixDilog N x y z = matrixDilog N x' y' z' := by
  funext α β γ δ
  rw [matrixDilog, matrixDilog, omega_eq_ratio x, omega_eq_ratio x', hx, hy, ← inv_div x, hx,
    inv_div]

/-- Every matrix quantum dilogarithm is a matrix of 6j-symbols: each point of the curve other than
the points with a coordinate zero comes from three standard representations. -/
theorem exists_matrixDilog_eq {x y z : ℂ} (hc : x ^ N + y ^ N = z ^ N) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) : ∃ ρ μ ν ρμ μν σ : StandardRep, ρ.IsProduct N μ ρμ ∧ μ.IsProduct N ν μν ∧
      ρμ.IsProduct N ν σ ∧ matrixDilog N (σ.x * μ.x) (ρ.x * ν.x) (ρμ.x * μν.x) =
        matrixDilog N x y z := by
  have hzN : z ^ N ≠ 0 := pow_ne_zero _ hz
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = y / z := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hw0 : w ≠ 0 := fun h => div_ne_zero hy hz (by rw [← hw, h, zero_pow two_ne_zero])
  have hs : (x / z) ^ N = 1 - (w ^ N) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, hw, div_pow, div_pow]
    field_simp
    linear_combination hc
  have hs1 : 1 - w ^ N ≠ 0 := fun h => pow_ne_zero N (div_ne_zero hx hz) <| by
    rw [hs]; linear_combination (1 + w ^ N) * h
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ N = 1 - w ^ N := ⟨_, Complex.cpow_nat_inv_pow _ (NeZero.ne N)⟩
  have hr0 : r ≠ 0 := fun h => hs1 (by rw [← hr, h, zero_pow (NeZero.ne N)])
  let p : ℂˣ := (Units.mk0 r hr0)⁻¹
  let q : ℂˣ := Units.mk0 w hw0 * p
  refine ⟨⟨1, q⟩, ⟨1, 1⟩, ⟨1, q⟩, ⟨1, p⟩, ⟨1, p⟩,
    ⟨1, Units.mk0 (x / z) (div_ne_zero hx hz) * p ^ 2⟩,
    ⟨by simp, ?_⟩, ⟨by simp, ?_⟩, ⟨by simp, ?_⟩, ?_⟩
  · simp [p, q, mul_pow, inv_pow, hr]
    field_simp
    ring
  · simp [p, q, mul_pow, inv_pow, hr]
    field_simp
    ring
  · simp [p, q, mul_pow, inv_pow, hr, hs]
    field_simp
    rw [pow_right_comm r, hr]
    ring
  · refine matrixDilog_congr ?_ ?_
    · simp [p]
      field_simp
    · simp [p, q, ← hw]
      field_simp

end QuantumHyperbolic
