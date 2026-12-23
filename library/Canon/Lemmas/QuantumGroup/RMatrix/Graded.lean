/-
The second coproduct of a quantum group and the Laurent series that record degrees.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.Series
import Canon.Lemmas.QuantumGroup.PBW.AntiInvolution
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.KBinomial
import Mathlib.LinearAlgebra.TensorProduct.Opposite

/-!
# The coproduct `Δ̄` and the degree map of `U ⊗ U`

For the quantized enveloping algebra `U = U_q(𝔤)` of a root datum:

* `Uq.comulBar`: the coproduct `Δ̄ = (σ ⊗ σ) ∘ Δ ∘ σ`, where `σ` is the anti-automorphism that
  fixes the `E i`, `F i` and inverts the `K μ`.  It is the algebra map with
  `Δ̄ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `Δ̄ F_i = F_i ⊗ 1 + K_i ⊗ F_i`, `Δ̄ K_μ = K_μ ⊗ K_μ`: the
  coproduct `Δ` of `Uq.comul` with `K` replaced by its inverse.
* `Uq.gradedHom ℓ`, for an additive map `ℓ : Λ → ℤ`: the algebra map from `U ⊗ U` to the
  Laurent series over `U ⊗ U` that sends `x ⊗ y` to `(x ⊗ y) z^(ℓ μ)` when `x` is homogeneous
  of degree `μ`.  Infinite sums of elements of `U ⊗ U` whose first factors have degrees going
  to infinity, such as the quasi-R-matrix, live in this ring of Laurent series.
* `Uq.quasiTerm v e f n`, `Uq.quasiFactor d v e f`: the terms
  `(v - v⁻¹)^n / (n)_{v⁻²}! • e^n ⊗ f^n` of the `q`-exponential of `(v - v⁻¹) e ⊗ f` at the base
  `v⁻²`, and the Laurent series `∑_n (term n) z^(d n)`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

open HahnSeries

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The anti-automorphism `σ ⊗ σ` of `U ⊗ U`, as an algebra map to the opposite algebra. -/
noncomputable def sigmaTensor :
    Uq k q R ⊗[k] Uq k q R →ₐ[k] (Uq k q R ⊗[k] Uq k q R)ᵐᵒᵖ :=
  (Algebra.TensorProduct.opAlgEquiv k k (Uq k q R) (Uq k q R)).toAlgHom.comp
    (Algebra.TensorProduct.map (sigmaHom k q R) (sigmaHom k q R))

/-- The coproduct `Δ̄ = (σ ⊗ σ) ∘ Δ ∘ σ` of `U_q(𝔤)`: the algebra map with
`Δ̄ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `Δ̄ F_i = F_i ⊗ 1 + K_i ⊗ F_i` and `Δ̄ K_μ = K_μ ⊗ K_μ`. -/
noncomputable def comulBar : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R :=
  (AlgHom.opComm (sigmaTensor k q R)).comp ((AlgHom.op (comul k q R)).comp (sigmaHom k q R))

variable {k q R}

/-- The anti-automorphism `σ ⊗ σ` on pure tensors. -/
theorem sigmaTensor_tmul (x y : Uq k q R) :
    sigmaTensor k q R (x ⊗ₜ[k] y) = MulOpposite.op (sigma k q R x ⊗ₜ[k] sigma k q R y) := by
  simp [sigmaTensor, sigma_apply]

/-- `Δ̄ = (σ ⊗ σ) ∘ Δ ∘ σ`. -/
theorem comulBar_apply (x : Uq k q R) :
    comulBar k q R x = (sigmaTensor k q R (comul k q R (sigma k q R x))).unop := by
  simp [comulBar, sigma_apply, AlgHom.opComm]

/-- `Δ̄ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
theorem comulBar_E (i : I) :
    comulBar k q R (E k q R i) = E k q R i ⊗ₜ[k] K k q R (-R.root i) + 1 ⊗ₜ[k] E k q R i := by
  rw [comulBar_apply, sigma_E, comul_E, map_add, sigmaTensor_tmul, sigmaTensor_tmul, sigma_E,
    sigma_K, sigma_one]
  rfl

/-- `Δ̄ F_i = F_i ⊗ 1 + K_i ⊗ F_i`. -/
theorem comulBar_F (i : I) :
    comulBar k q R (F k q R i) = F k q R i ⊗ₜ[k] 1 + K k q R (R.root i) ⊗ₜ[k] F k q R i := by
  rw [comulBar_apply, sigma_F, comul_F, map_add, sigmaTensor_tmul, sigmaTensor_tmul, sigma_F,
    sigma_K, sigma_one, neg_neg]
  rfl

/-- `Δ̄ K_μ = K_μ ⊗ K_μ`. -/
theorem comulBar_K (μ : Λ) :
    comulBar k q R (K k q R μ) = K k q R μ ⊗ₜ[k] K k q R μ := by
  rw [comulBar_apply, sigma_K, comul_K, sigmaTensor_tmul, sigma_K, neg_neg]
  rfl

variable (k q R)

/-- The two maps that define the degree map of `U ⊗ U` have commuting images. -/
theorem commute_laurentOfDegree_constCoeff (ℓ : Λ →+ ℤ) (x y : Uq k q R) :
    Commute
      (((laurentOfDegree
        (Algebra.TensorProduct.includeLeft : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R) ℓ).comp
          (degreeHom k q R)) x)
      (((constCoeff k (Uq k q R ⊗[k] Uq k q R)).comp Algebra.TensorProduct.includeRight) y) := by
  have h := single_zero_mul_laurentOfDegree_comm
    (Algebra.TensorProduct.includeLeft : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R) ℓ
    (b := (1 : Uq k q R) ⊗ₜ[k] y)
    (fun a => by
      rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one])
    (degreeHom k q R x)
  exact h.symm

/-- The degree map of `U ⊗ U` along an additive map `ℓ : Λ → ℤ`: the algebra map to the
Laurent series over `U ⊗ U` that sends `x ⊗ y` to `(x ⊗ y) z^(ℓ μ)` when `x` is homogeneous of
degree `μ`. -/
noncomputable def gradedHom (ℓ : Λ →+ ℤ) :
    Uq k q R ⊗[k] Uq k q R →ₐ[k] HahnSeries ℤ (Uq k q R ⊗[k] Uq k q R) :=
  Algebra.TensorProduct.lift
    ((laurentOfDegree
      (Algebra.TensorProduct.includeLeft : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R) ℓ).comp
        (degreeHom k q R))
    ((constCoeff k (Uq k q R ⊗[k] Uq k q R)).comp Algebra.TensorProduct.includeRight)
    (commute_laurentOfDegree_constCoeff k q R ℓ)

variable {k q R}

/-- The degree map on a pure tensor whose first factor is homogeneous. -/
theorem gradedHom_tmul (ℓ : Λ →+ ℤ) {μ : Λ} {x : Uq k q R} (hx : x ∈ gradedPart k q R μ)
    (y : Uq k q R) :
    gradedHom k q R ℓ (x ⊗ₜ[k] y) = single (ℓ μ) (x ⊗ₜ[k] y) := by
  rw [gradedHom, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.comp_apply,
    degreeHom_of_mem k q R hx, laurentOfDegree_single, constCoeff_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply,
    single_mul_single, add_zero, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable (k) in
/-- The coefficient `(v - v⁻¹)^n / (n)_{v⁻²}!` of the `q`-exponential of `(v - v⁻¹) e ⊗ f` at
the base `v⁻²`, where `(n)_p! = ∏_{j < n} (1 + p + ⋯ + p^j)`. -/
noncomputable def quasiCoeff (v : kˣ) (n : ℕ) : k :=
  ((v : k) - ((v⁻¹ : kˣ) : k)) ^ n *
    (∏ j ∈ Finset.range n, ∑ l ∈ Finset.range (j + 1), ((v ^ (-2 : ℤ) : kˣ) : k) ^ l)⁻¹

/-- The `n`-th term `(v - v⁻¹)^n / (n)_{v⁻²}! • e^n ⊗ f^n` of the `q`-exponential of
`(v - v⁻¹) e ⊗ f` at the base `v⁻²`. -/
noncomputable def quasiTerm (v : kˣ) (e f : Uq k q R) (n : ℕ) : Uq k q R ⊗[k] Uq k q R :=
  quasiCoeff k v n • ((e ^ n) ⊗ₜ[k] (f ^ n))

/-- The `q`-exponential of `(v - v⁻¹) e ⊗ f` at the base `v⁻²` as a Laurent series in a variable
`z` that records a degree `d` of `e`: the series `∑_n (quasiTerm v e f n) z^(d n)`. -/
noncomputable def quasiFactor (d : ℤ) (v : kˣ) (e f : Uq k q R) :
    HahnSeries ℤ (Uq k q R ⊗[k] Uq k q R) :=
  scaledSeries d (quasiTerm v e f)

/-- The recursion of the coefficients of the `q`-exponential, for `v` not a root of unity. -/
theorem quasiCoeff_eq_succ_mul {v : kˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) :
    quasiCoeff k v n = quasiCoeff k v (n + 1) *
      (((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ *
        ∑ l ∈ Finset.range (n + 1), ((v ^ (-2 : ℤ) : kˣ) : k) ^ l) := by
  have hc : (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0 := by
    have := KBinomial.sub_inv_ne_zero hv
    rwa [← Units.val_inv_eq_inv_val] at this
  have hS : ∑ l ∈ Finset.range (n + 1), ((v ^ (-2 : ℤ) : kˣ) : k) ^ l ≠ 0 := by
    intro hS
    have h2 := mul_geom_sum ((v ^ (-2 : ℤ) : kˣ) : k) (n + 1)
    rw [hS, mul_zero] at h2
    have h3 : (v ^ (-2 : ℤ)) ^ (n + 1) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact sub_eq_zero.mp h2.symm
    have h4 : v ^ (2 * (n + 1)) = 1 := by
      rw [← zpow_natCast, ← zpow_mul] at h3
      have h5 := congrArg (fun u : kˣ => u⁻¹) h3
      simp only [inv_one, ← zpow_neg] at h5
      rw [← zpow_natCast]
      convert h5 using 2
      push_cast
      ring
    exact hv _ (by omega) h4
  rw [quasiCoeff, quasiCoeff, Finset.prod_range_succ, pow_succ]
  field_simp

end Uq

end QuantumGroup
