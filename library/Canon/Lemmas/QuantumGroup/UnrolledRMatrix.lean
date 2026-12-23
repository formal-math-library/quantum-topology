/-
The R-matrix of the unrolled quantum group of `sl(2)` intertwines the two tensor products.
-/
import Canon.QuantumGroup.UnrolledSimple
import Canon.CGP.Scalars
import Canon.Lemmas.LinearAlgebra.SpectralProjection
import Canon.Lemmas.QuantumGroup.Unrolled
import Canon.Lemmas.QuantumGroup.Sl2Commutation
import Canon.Lemmas.CGP.QPow
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The R-matrix operator on weight modules of `U_q^H sl(2)`

For weight modules `V`, `W` of the unrolled quantum group at `q = exp (π i / r)` the operator
`R = q ^ (H ⊗ H / 2) ∑ ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) E ^ n ⊗ F ^ n` on `V ⊗ W`
satisfies `R Δ(x) = Δᵒᵖ(x) R` for the generators `x`, so that `R` followed by the flip is a
morphism `V ⊗ W → W ⊗ V`; it is natural in `V` and `W` and invertible.

The operator is built here from its two factors, `cartanPart` and `quasiR`, as `rOperator`; this
file does not depend on the definition `QuantumGroup.UnrolledSl2.WeightModuleB.rOperator`, which is
the same operator.

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.rOperator_apply_tmul`: the value on weight vectors.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isRepHom_comm_comp_rOperator`: the flip composed with
  the operator commutes with the action.
* `QuantumGroup.UnrolledSl2.WeightModuleB.map_comp_rOperator`: naturality.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isUnit_rOperator`: invertibility.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

/-- The unit `q = exp (π i / r)` is the power `q ^ 1`. -/
theorem rootQ_eq_qPow (r : ℕ) : ((rootQ r : ℂˣ) : ℂ) = CGP.qPow r 1 :=
  rfl

/-- `q ^ 2` as a power with complex exponent. -/
theorem rootQ_sq_eq_qPow (r : ℕ) : ((rootQ r : ℂˣ) : ℂ) ^ 2 = CGP.qPow r 2 := by
  rw [rootQ_eq_qPow, ← CGP.QPow.natCast_mul]
  norm_num

/-- `q ^ (-2)` as a power with complex exponent. -/
theorem rootQ_inv_sq_eq_qPow (r : ℕ) : ((rootQ r : ℂˣ) : ℂ)⁻¹ ^ 2 = CGP.qPow r (-2) := by
  rw [inv_pow, rootQ_sq_eq_qPow, CGP.QPow.neg]

/-- `q - q⁻¹ = {1}`. -/
theorem rootQ_sub_inv_eq_qBrace (r : ℕ) :
    ((rootQ r : ℂˣ) : ℂ) - ((rootQ r : ℂˣ) : ℂ)⁻¹ = CGP.qBrace r 1 := by
  unfold CGP.qBrace
  rw [rootQ_eq_qPow, CGP.QPow.neg]

/-- The tensor product of linear maps is subtractive in the second map. -/
theorem tmap_sub_right {M N M' N' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [AddCommGroup M'] [Module ℂ M'] [AddCommGroup N'] [Module ℂ N']
    (f : M →ₗ[ℂ] M') (g₁ g₂ : N →ₗ[ℂ] N') :
    TensorProduct.map f (g₁ - g₂) = TensorProduct.map f g₁ - TensorProduct.map f g₂ := by
  apply TensorProduct.ext'
  intro x y
  simp [TensorProduct.tmul_sub]

/-- The tensor product of linear maps is subtractive in the first map. -/
theorem tmap_sub_left {M N M' N' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [AddCommGroup M'] [Module ℂ M'] [AddCommGroup N'] [Module ℂ N']
    (f₁ f₂ : M →ₗ[ℂ] M') (g : N →ₗ[ℂ] N') :
    TensorProduct.map (f₁ - f₂) g = TensorProduct.map f₁ g - TensorProduct.map f₂ g := by
  apply TensorProduct.ext'
  intro x y
  simp [TensorProduct.sub_tmul]

/-- A linear map that intertwines the actions of the five generators of the unrolled quantum
group intertwines the two representations. -/
theorem isRepHom_of_generators {k : Type*} [Field k] {q : kˣ} {M N : Type*} [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] {ρ : UnrolledSl2 k q →ₐ[k] Module.End k M}
    {σ : UnrolledSl2 k q →ₐ[k] Module.End k N} {f : M →ₗ[k] N}
    (hE : f ∘ₗ ρ E = σ E ∘ₗ f) (hF : f ∘ₗ ρ F = σ F ∘ₗ f) (hK : f ∘ₗ ρ K = σ K ∘ₗ f)
    (hKinv : f ∘ₗ ρ Kinv = σ Kinv ∘ₗ f) (hH : f ∘ₗ ρ H = σ H ∘ₗ f) : Hopf.IsRepHom ρ σ f := by
  intro a
  obtain ⟨x, rfl⟩ := mk_surjective a
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    ext v
    simp [Module.algebraMap_end_apply]
  | grade1 i =>
    fin_cases i
    · exact hE
    · exact hF
    · exact hK
    · exact hKinv
    · exact hH
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

namespace WeightModuleB

variable {r : ℕ} (V W : WeightModuleB r)

/-! ### The relations among the operators of the generators -/

/-- `H E = E H + 2 E` for the operators on a weight module. -/
theorem rho_H_mul_E : V.obj.ρ H * V.obj.ρ E = V.obj.ρ E * V.obj.ρ H + (2 : ℂ) • V.obj.ρ E := by
  rw [← map_mul, H_mul_E, map_add, map_mul, map_smul]

/-- `H F = F H - 2 F` for the operators on a weight module. -/
theorem rho_H_mul_F : V.obj.ρ H * V.obj.ρ F = V.obj.ρ F * V.obj.ρ H + (-2 : ℂ) • V.obj.ρ F := by
  rw [← map_mul, H_mul_F, map_add, map_mul, map_smul]

/-- `K K⁻¹ = 1` for the operators on a weight module. -/
theorem rho_K_mul_Kinv : V.obj.ρ K * V.obj.ρ Kinv = 1 := by
  rw [← map_mul, K_mul_Kinv, map_one]

/-- `K⁻¹ K = 1` for the operators on a weight module. -/
theorem rho_Kinv_mul_K : V.obj.ρ Kinv * V.obj.ρ K = 1 := by
  rw [← map_mul, Kinv_mul_K, map_one]

/-- `K E = q² E K` for the operators on a weight module. -/
theorem rho_K_mul_E : V.obj.ρ K * V.obj.ρ E = CGP.qPow r 2 • (V.obj.ρ E * V.obj.ρ K) := by
  rw [← map_mul, K_mul_E, map_smul, map_mul, rootQ_sq_eq_qPow]

/-- `K F = q⁻² F K` for the operators on a weight module. -/
theorem rho_K_mul_F : V.obj.ρ K * V.obj.ρ F = CGP.qPow r (-2) • (V.obj.ρ F * V.obj.ρ K) := by
  rw [← map_mul, K_mul_F, map_smul, map_mul, rootQ_inv_sq_eq_qPow]

/-- `K⁻¹ E = q⁻² E K⁻¹` for the operators on a weight module. -/
theorem rho_Kinv_mul_E : V.obj.ρ Kinv * V.obj.ρ E = CGP.qPow r (-2) • (V.obj.ρ E * V.obj.ρ Kinv) := by
  have h : V.obj.ρ E * V.obj.ρ Kinv = CGP.qPow r 2 • (V.obj.ρ Kinv * V.obj.ρ E) := by
    rw [← map_mul, E_mul_Kinv, map_smul, map_mul, rootQ_sq_eq_qPow]
  rw [h, smul_smul, ← CGP.QPow.add]
  norm_num
  rw [CGP.QPow.zero, one_smul]

/-- `K⁻¹ F = q² F K⁻¹` for the operators on a weight module. -/
theorem rho_Kinv_mul_F : V.obj.ρ Kinv * V.obj.ρ F = CGP.qPow r 2 • (V.obj.ρ F * V.obj.ρ Kinv) := by
  have h : V.obj.ρ F * V.obj.ρ Kinv = CGP.qPow r (-2) • (V.obj.ρ Kinv * V.obj.ρ F) := by
    rw [← map_mul, F_mul_Kinv, map_smul, map_mul, rootQ_inv_sq_eq_qPow]
  rw [h, smul_smul, ← CGP.QPow.add]
  norm_num
  rw [CGP.QPow.zero, one_smul]

/-- `E F = F E + (K - K⁻¹) / {1}` for the operators on a weight module. -/
theorem rho_E_mul_F :
    V.obj.ρ E * V.obj.ρ F = V.obj.ρ F * V.obj.ρ E + (CGP.qBrace r 1)⁻¹ • (V.obj.ρ K - V.obj.ρ Kinv) := by
  rw [← map_mul, E_mul_F, map_add, map_mul, map_smul, map_sub, rootQ_sub_inv_eq_qBrace]

/-! ### Weight vectors -/

variable {V W}

/-- `E` raises the weight by `2`. -/
theorem H_apply_E {μ : ℂ} {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) :
    V.obj.ρ H (V.obj.ρ E v) = (μ + 2) • V.obj.ρ E v := by
  rw [← Module.End.mul_apply, rho_H_mul_E, LinearMap.add_apply, Module.End.mul_apply, hv,
    map_smul, LinearMap.smul_apply, add_smul]

/-- `F` lowers the weight by `2`. -/
theorem H_apply_F {μ : ℂ} {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) :
    V.obj.ρ H (V.obj.ρ F v) = (μ - 2) • V.obj.ρ F v := by
  rw [← Module.End.mul_apply, rho_H_mul_F, LinearMap.add_apply, Module.End.mul_apply, hv,
    map_smul, LinearMap.smul_apply, ← add_smul, sub_eq_add_neg]

/-- `E ^ n` raises the weight by `2 n`. -/
theorem H_apply_E_pow {μ : ℂ} {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) (n : ℕ) :
    V.obj.ρ H ((V.obj.ρ E ^ n) v) = (μ + 2 * n) • (V.obj.ρ E ^ n) v := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, H_apply_E ih]
    congr 1
    push_cast
    ring

/-- `F ^ n` lowers the weight by `2 n`. -/
theorem H_apply_F_pow {μ : ℂ} {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) (n : ℕ) :
    V.obj.ρ H ((V.obj.ρ F ^ n) v) = (μ - 2 * n) • (V.obj.ρ F ^ n) v := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, H_apply_F ih]
    congr 1
    push_cast
    ring

/-! ### The two factors of the R-matrix -/

/-- The coefficient `({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2)` of `E ^ n ⊗ F ^ n` in the
R-matrix. -/
noncomputable def rCoeff (r n : ℕ) : ℂ :=
  CGP.qBrace r 1 ^ (2 * n) / CGP.qBraceFactorial r n * CGP.qPow r (n * (n - 1) / 2)

variable (V W)

/-- The factor `q ^ (H ⊗ H / 2)` of the R-matrix on `V ⊗ W`. -/
noncomputable def cartanPart : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) :=
  Module.End.spectralFun₂ (V.obj.ρ H) (W.obj.ρ H) (fun μ ν => CGP.qPow r (μ * ν / 2))

/-- The factor `∑ ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) E ^ n ⊗ F ^ n` of the R-matrix on
`V ⊗ W`. -/
noncomputable def quasiR : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) :=
  ∑ n ∈ Finset.range r, rCoeff r n • TensorProduct.map (V.obj.ρ E ^ n) (W.obj.ρ F ^ n)

/-- The operator `q ^ (H ⊗ H / 2) ∑ ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) E ^ n ⊗ F ^ n` on
`V ⊗ W`, the product of the two factors `cartanPart` and `quasiR`. -/
noncomputable def rOperator : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) :=
  cartanPart V W * quasiR V W

/-- The operator `rOperator` is the product of its two factors. -/
theorem rOperator_eq : rOperator V W = cartanPart V W * quasiR V W :=
  rfl

variable {V W}

/-- `q ^ (H ⊗ H / 2)` multiplies the tensor product of two weight vectors of weights `μ`, `ν`
by `q ^ (μ ν / 2)`. -/
theorem cartanPart_apply_tmul {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) :
    cartanPart V W (v ⊗ₜ[ℂ] w) = CGP.qPow r (μ * ν / 2) • (v ⊗ₜ[ℂ] w) :=
  Module.End.spectralFun₂_apply_tmul _ _ _ hv hw

/-- Moving a tensor product of two operators that shift the weights by `a` and `b` through
`q ^ (H ⊗ H / 2)`. -/
theorem cartanPart_mul_map {A A' : Module.End ℂ V.obj.V} {B B' : Module.End ℂ W.obj.V}
    {a b : ℂ}
    (hA : ∀ (μ : ℂ) (v : V.obj.V), V.obj.ρ H v = μ • v → V.obj.ρ H (A v) = (μ + a) • A v)
    (hB : ∀ (ν : ℂ) (w : W.obj.V), W.obj.ρ H w = ν • w → W.obj.ρ H (B w) = (ν + b) • B w)
    (hA' : ∀ (μ : ℂ) (v : V.obj.V), V.obj.ρ H v = μ • v → A' v = CGP.qPow r (μ * b / 2) • A v)
    (hB' : ∀ (ν : ℂ) (w : W.obj.V), W.obj.ρ H w = ν • w → B' w = CGP.qPow r (ν * a / 2) • B w) :
    cartanPart V W * TensorProduct.map A B =
      CGP.qPow r (a * b / 2) • (TensorProduct.map A' B' * cartanPart V W) := by
  refine Module.End.ext_tmul_of_iSup_eigenspace V.iSup_eigenspace W.iSup_eigenspace
    fun μ ν v w hv hw => ?_
  rw [Module.End.mul_apply, TensorProduct.map_tmul, cartanPart_apply_tmul (hA μ v hv) (hB ν w hw),
    LinearMap.smul_apply, Module.End.mul_apply, cartanPart_apply_tmul hv hw, map_smul,
    TensorProduct.map_tmul, hA' μ v hv, hB' ν w hw, TensorProduct.smul_tmul_smul, smul_smul,
    smul_smul, ← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add]
  congr 2
  ring

variable (V W)

/-- `q ^ (H ⊗ H / 2) (E ⊗ K⁻¹) = (E ⊗ 1) q ^ (H ⊗ H / 2)`. -/
theorem cartanPart_mul_map_E_Kinv :
    cartanPart V W * TensorProduct.map (V.obj.ρ E) (W.obj.ρ Kinv) =
      TensorProduct.map (V.obj.ρ E) 1 * cartanPart V W := by
  have h := cartanPart_mul_map (V := V) (W := W) (A := V.obj.ρ E) (A' := V.obj.ρ E) (B := W.obj.ρ Kinv)
    (B' := 1) (a := 2) (b := 0) (fun μ v hv => H_apply_E hv)
    (fun ν w hw => by
      rw [W.Kinv_apply hw, map_smul, hw, add_zero, smul_comm])
    (fun μ v hv => by rw [mul_zero, zero_div, CGP.QPow.zero, one_smul])
    (fun ν w hw => by
      rw [W.Kinv_apply hw, smul_smul, ← CGP.QPow.add, Module.End.one_apply,
        CGP.QPow.congr r (show ν * 2 / 2 + -ν = 0 by ring), CGP.QPow.zero, one_smul])
  rw [h, mul_zero, zero_div, CGP.QPow.zero, one_smul]

/-- `q ^ (H ⊗ H / 2) (1 ⊗ E) = (K ⊗ E) q ^ (H ⊗ H / 2)`. -/
theorem cartanPart_mul_map_one_E :
    cartanPart V W * TensorProduct.map 1 (W.obj.ρ E) =
      TensorProduct.map (V.obj.ρ K) (W.obj.ρ E) * cartanPart V W := by
  have h := cartanPart_mul_map (V := V) (W := W) (A := 1) (A' := V.obj.ρ K) (B := W.obj.ρ E)
    (B' := W.obj.ρ E) (a := 0) (b := 2)
    (fun μ v hv => by rw [Module.End.one_apply, add_zero]; exact hv)
    (fun ν w hw => H_apply_E hw)
    (fun μ v hv => by
      rw [V.K_apply hv, Module.End.one_apply, CGP.QPow.congr r (show μ * 2 / 2 = μ by ring)])
    (fun ν w hw => by rw [mul_zero, zero_div, CGP.QPow.zero, one_smul])
  rw [h, zero_mul, zero_div, CGP.QPow.zero, one_smul]

/-- `q ^ (H ⊗ H / 2) (F ⊗ 1) = (F ⊗ K⁻¹) q ^ (H ⊗ H / 2)`. -/
theorem cartanPart_mul_map_F_one :
    cartanPart V W * TensorProduct.map (V.obj.ρ F) 1 =
      TensorProduct.map (V.obj.ρ F) (W.obj.ρ Kinv) * cartanPart V W := by
  have h := cartanPart_mul_map (V := V) (W := W) (A := V.obj.ρ F) (A' := V.obj.ρ F) (B := 1)
    (B' := W.obj.ρ Kinv) (a := -2) (b := 0)
    (fun μ v hv => by rw [H_apply_F hv, sub_eq_add_neg])
    (fun ν w hw => by rw [Module.End.one_apply, add_zero]; exact hw)
    (fun μ v hv => by rw [mul_zero, zero_div, CGP.QPow.zero, one_smul])
    (fun ν w hw => by
      rw [W.Kinv_apply hw, Module.End.one_apply,
        CGP.QPow.congr r (show ν * -2 / 2 = -ν by ring)])
  rw [h, mul_zero, zero_div, CGP.QPow.zero, one_smul]

/-- `q ^ (H ⊗ H / 2) (K ⊗ F) = (1 ⊗ F) q ^ (H ⊗ H / 2)`. -/
theorem cartanPart_mul_map_K_F :
    cartanPart V W * TensorProduct.map (V.obj.ρ K) (W.obj.ρ F) =
      TensorProduct.map 1 (W.obj.ρ F) * cartanPart V W := by
  have h := cartanPart_mul_map (V := V) (W := W) (A := V.obj.ρ K) (A' := 1) (B := W.obj.ρ F)
    (B' := W.obj.ρ F) (a := 0) (b := -2)
    (fun μ v hv => by rw [V.K_apply hv, map_smul, hv, add_zero, smul_comm])
    (fun ν w hw => by rw [H_apply_F hw, sub_eq_add_neg])
    (fun μ v hv => by
      rw [V.K_apply hv, smul_smul, ← CGP.QPow.add, Module.End.one_apply,
        CGP.QPow.congr r (show μ * -2 / 2 + μ = 0 by ring), CGP.QPow.zero, one_smul])
    (fun ν w hw => by rw [mul_zero, zero_div, CGP.QPow.zero, one_smul])
  rw [h, zero_mul, zero_div, CGP.QPow.zero, one_smul]

/-! ### The coefficients -/

/-- The recursion for the coefficients of the R-matrix, with the geometric sum in `q ^ (-2)`. -/
theorem rCoeff_succ_mul_geom_neg {m : ℕ} (hm : m + 1 < r) :
    rCoeff r (m + 1) * (CGP.qBrace r 1)⁻¹ * ∑ i ∈ Finset.range (m + 1), CGP.qPow r (-2) ^ i =
      rCoeff r m := by
  have hb1 : CGP.qBrace r 1 ≠ 0 := CGP.QBrace.one_ne_zero (by omega)
  have hbm : CGP.qBrace r ((m : ℂ) + 1) ≠ 0 := by
    have := CGP.QBrace.natCast_ne_zero (r := r) (j := m + 1) (by omega) hm
    simpa using this
  have hfm : CGP.qBraceFactorial r m ≠ 0 := CGP.QBraceFactorial.ne_zero (by omega)
  have hS := CGP.QPow.geom_sum_neg_two r m
  have hS' : ∑ i ∈ Finset.range (m + 1), CGP.qPow r (-2) ^ i =
      CGP.qPow r (-m) * CGP.qBrace r ((m : ℂ) + 1) / CGP.qBrace r 1 := by
    rw [eq_div_iff hb1]
    exact hS
  have hq : CGP.qPow r (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) - 1) / 2) =
      CGP.qPow r ((m : ℂ) * ((m : ℂ) - 1) / 2) * CGP.qPow r m := by
    rw [← CGP.QPow.add]
    congr 1
    push_cast
    ring
  have hmm : CGP.qPow r m * CGP.qPow r (-m) = 1 := CGP.QPow.mul_neg r m
  unfold rCoeff
  rw [hS', hq, CGP.QBraceFactorial.succ]
  field_simp
  linear_combination (CGP.qBrace r 1 ^ (2 * (m + 1)) *
    CGP.qPow r ((m : ℂ) * ((m : ℂ) - 1) / 2)) * hmm

/-- The recursion for the coefficients of the R-matrix, with the geometric sum in `q ^ 2`. -/
theorem rCoeff_succ_mul_geom {m : ℕ} (hm : m + 1 < r) :
    rCoeff r (m + 1) * (CGP.qBrace r 1)⁻¹ * ∑ i ∈ Finset.range (m + 1), CGP.qPow r 2 ^ i =
      rCoeff r m * CGP.qPow r 2 ^ m := by
  have hb1 : CGP.qBrace r 1 ≠ 0 := CGP.QBrace.one_ne_zero (by omega)
  have hbm : CGP.qBrace r ((m : ℂ) + 1) ≠ 0 := by
    have := CGP.QBrace.natCast_ne_zero (r := r) (j := m + 1) (by omega) hm
    simpa using this
  have hfm : CGP.qBraceFactorial r m ≠ 0 := CGP.QBraceFactorial.ne_zero (by omega)
  have hS := CGP.QPow.geom_sum_two r m
  have hS' : ∑ i ∈ Finset.range (m + 1), CGP.qPow r 2 ^ i =
      CGP.qPow r m * CGP.qBrace r ((m : ℂ) + 1) / CGP.qBrace r 1 := by
    rw [eq_div_iff hb1]
    exact hS
  have hq : CGP.qPow r (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) - 1) / 2) =
      CGP.qPow r ((m : ℂ) * ((m : ℂ) - 1) / 2) * CGP.qPow r m := by
    rw [← CGP.QPow.add]
    congr 1
    push_cast
    ring
  have hmm : CGP.qPow r 2 ^ m = CGP.qPow r m * CGP.qPow r m := by
    rw [← CGP.QPow.natCast_mul, ← CGP.QPow.add]
    congr 1
    exact mul_two _
  unfold rCoeff
  rw [hS', hq, CGP.QBraceFactorial.succ, hmm]
  field_simp
  ring

/-- An identity between linear combinations in a module, used to compare coefficients. -/
theorem smul_smul_sub_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (x y : M)
    {s t u v w p : ℂ} (h1 : s * t * u = w) (h2 : s * t * v = w * p) :
    s • t • (u • x - v • y) = w • (x - p • y) := by
  have h : s • t • (u • x - v • y) = (s * t * u) • x - (s * t * v) • y := by module
  rw [h, h1, h2]
  module

/-! ### The factor `∑ E ^ n ⊗ F ^ n` and the coproduct -/

/-- The commutator of `1 ⊗ E` with the second factor of the R-matrix. -/
theorem quasiR_comm_E_aux :
    ∑ n ∈ Finset.range r, rCoeff r n •
        (TensorProduct.map (V.obj.ρ E ^ n) (W.obj.ρ E * W.obj.ρ F ^ n) -
          TensorProduct.map (V.obj.ρ E ^ n) (W.obj.ρ F ^ n * W.obj.ρ E)) =
      ∑ n ∈ Finset.range r, rCoeff r n •
        (TensorProduct.map (V.obj.ρ E ^ (n + 1)) (W.obj.ρ F ^ n * W.obj.ρ K) -
          TensorProduct.map (V.obj.ρ E ^ (n + 1)) (W.obj.ρ Kinv * W.obj.ρ F ^ n)) := by
  rcases r with _ | r'
  · simp
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have h0 : rCoeff (r' + 1) 0 •
      (TensorProduct.map (V.obj.ρ E ^ 0) (W.obj.ρ E * W.obj.ρ F ^ 0) -
        TensorProduct.map (V.obj.ρ E ^ 0) (W.obj.ρ F ^ 0 * W.obj.ρ E)) = 0 := by
    rw [pow_zero, pow_zero, mul_one, one_mul, sub_self, smul_zero]
  have htop : rCoeff (r' + 1) r' •
      (TensorProduct.map (V.obj.ρ E ^ (r' + 1)) (W.obj.ρ F ^ r' * W.obj.ρ K) -
        TensorProduct.map (V.obj.ρ E ^ (r' + 1)) (W.obj.ρ Kinv * W.obj.ρ F ^ r')) = 0 := by
    rw [V.E_pow, TensorProduct.map_zero_left, TensorProduct.map_zero_left, sub_self, smul_zero]
  rw [h0, htop, add_zero, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  have hc := QuantumGroup.mul_pow_succ_of_commutator (rho_E_mul_F W) (rho_K_mul_F W)
    (rho_Kinv_mul_F W) m
  have hk := QuantumGroup.mul_pow_of_mul_eq_smul (rho_Kinv_mul_F W) m
  rw [← tmap_sub_right, ← tmap_sub_right, hc, add_sub_cancel_left, hk,
    ← TensorProduct.map_smul_right, ← TensorProduct.map_smul_right]
  congr 1
  rw [mul_sub, mul_smul_comm, mul_smul_comm]
  exact smul_smul_sub_eq (W.obj.ρ F ^ m * W.obj.ρ K) (W.obj.ρ F ^ m * W.obj.ρ Kinv)
    (rCoeff_succ_mul_geom_neg (by omega)) (rCoeff_succ_mul_geom (by omega))

/-- The second factor of the R-matrix and the action of `E` on the tensor product:
`Θ (1 ⊗ E + E ⊗ K) = (E ⊗ K⁻¹ + 1 ⊗ E) Θ`. -/
theorem quasiR_mul_comul_E :
    quasiR V W * (TensorProduct.map 1 (W.obj.ρ E) + TensorProduct.map (V.obj.ρ E) (W.obj.ρ K)) =
      (TensorProduct.map (V.obj.ρ E) (W.obj.ρ Kinv) + TensorProduct.map 1 (W.obj.ρ E)) * quasiR V W := by
  have key := quasiR_comm_E_aux V W
  unfold quasiR
  rw [Finset.sum_mul, Finset.mul_sum]
  have hL : ∀ n : ℕ, (rCoeff r n • TensorProduct.map (V.obj.ρ E ^ n) (W.obj.ρ F ^ n)) *
      (TensorProduct.map 1 (W.obj.ρ E) + TensorProduct.map (V.obj.ρ E) (W.obj.ρ K)) =
      rCoeff r n • TensorProduct.map (V.obj.ρ E ^ n) (W.obj.ρ F ^ n * W.obj.ρ E) +
        rCoeff r n • TensorProduct.map (V.obj.ρ E ^ (n + 1)) (W.obj.ρ F ^ n * W.obj.ρ K) := by
    intro n
    rw [smul_mul_assoc, mul_add, ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one,
      ← pow_succ, smul_add]
  have hR : ∀ n : ℕ, (TensorProduct.map (V.obj.ρ E) (W.obj.ρ Kinv) + TensorProduct.map 1 (W.obj.ρ E)) *
      (rCoeff r n • TensorProduct.map (V.obj.ρ E ^ n) (W.obj.ρ F ^ n)) =
      rCoeff r n • TensorProduct.map (V.obj.ρ E ^ (n + 1)) (W.obj.ρ Kinv * W.obj.ρ F ^ n) +
        rCoeff r n • TensorProduct.map (V.obj.ρ E ^ n) (W.obj.ρ E * W.obj.ρ F ^ n) := by
    intro n
    rw [mul_smul_comm, add_mul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul,
      ← pow_succ', smul_add]
  simp only [hL, hR, Finset.sum_add_distrib]
  simp only [smul_sub, Finset.sum_sub_distrib] at key
  rw [sub_eq_sub_iff_add_eq_add] at key
  rw [add_comm, ← key, add_comm]

/-- An identity between linear combinations in a module, used to compare coefficients. -/
theorem smul_neg_smul_sub_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (x y : M)
    {s t u v w p : ℂ} (h1 : s * t * u = w) (h2 : s * t * v = w * p) :
    s • -(t • (u • y - v • x)) = w • (p • x - y) := by
  have h : s • -(t • (u • y - v • x)) = (s * t * v) • x - (s * t * u) • y := by module
  rw [h, h1, h2]
  module

/-- The commutator of `F ⊗ 1` with the second factor of the R-matrix. -/
theorem quasiR_comm_F_aux :
    ∑ n ∈ Finset.range r, rCoeff r n •
        (TensorProduct.map (V.obj.ρ E ^ n * V.obj.ρ F) (W.obj.ρ F ^ n) -
          TensorProduct.map (V.obj.ρ F * V.obj.ρ E ^ n) (W.obj.ρ F ^ n)) =
      ∑ n ∈ Finset.range r, rCoeff r n •
        (TensorProduct.map (V.obj.ρ K * V.obj.ρ E ^ n) (W.obj.ρ F ^ (n + 1)) -
          TensorProduct.map (V.obj.ρ E ^ n * V.obj.ρ Kinv) (W.obj.ρ F ^ (n + 1))) := by
  rcases r with _ | r'
  · simp
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have h0 : rCoeff (r' + 1) 0 •
      (TensorProduct.map (V.obj.ρ E ^ 0 * V.obj.ρ F) (W.obj.ρ F ^ 0) -
        TensorProduct.map (V.obj.ρ F * V.obj.ρ E ^ 0) (W.obj.ρ F ^ 0)) = 0 := by
    rw [pow_zero, mul_one, one_mul, sub_self, smul_zero]
  have htop : rCoeff (r' + 1) r' •
      (TensorProduct.map (V.obj.ρ K * V.obj.ρ E ^ r') (W.obj.ρ F ^ (r' + 1)) -
        TensorProduct.map (V.obj.ρ E ^ r' * V.obj.ρ Kinv) (W.obj.ρ F ^ (r' + 1))) = 0 := by
    rw [W.F_pow, TensorProduct.map_zero_right, TensorProduct.map_zero_right, sub_self, smul_zero]
  rw [h0, htop, add_zero, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  have hFE : V.obj.ρ F * V.obj.ρ E = V.obj.ρ E * V.obj.ρ F + (CGP.qBrace (r' + 1) 1)⁻¹ • (V.obj.ρ Kinv - V.obj.ρ K) := by
    rw [rho_E_mul_F V, ← neg_sub (V.obj.ρ K) (V.obj.ρ Kinv), smul_neg]
    abel
  have hc := QuantumGroup.mul_pow_succ_of_commutator hFE (rho_Kinv_mul_E V) (rho_K_mul_E V) m
  have hk := QuantumGroup.mul_pow_of_mul_eq_smul (rho_K_mul_E V) m
  rw [← tmap_sub_left, ← tmap_sub_left, hc, sub_add_cancel_left, hk,
    ← TensorProduct.map_smul_left, ← TensorProduct.map_smul_left]
  congr 1
  rw [mul_sub, mul_smul_comm, mul_smul_comm]
  exact smul_neg_smul_sub_eq (V.obj.ρ E ^ m * V.obj.ρ K) (V.obj.ρ E ^ m * V.obj.ρ Kinv)
    (rCoeff_succ_mul_geom_neg (by omega)) (rCoeff_succ_mul_geom (by omega))

/-- The second factor of the R-matrix and the action of `F` on the tensor product:
`Θ (K⁻¹ ⊗ F + F ⊗ 1) = (F ⊗ 1 + K ⊗ F) Θ`. -/
theorem quasiR_mul_comul_F :
    quasiR V W * (TensorProduct.map (V.obj.ρ Kinv) (W.obj.ρ F) + TensorProduct.map (V.obj.ρ F) 1) =
      (TensorProduct.map (V.obj.ρ F) 1 + TensorProduct.map (V.obj.ρ K) (W.obj.ρ F)) * quasiR V W := by
  have key := quasiR_comm_F_aux V W
  unfold quasiR
  rw [Finset.sum_mul, Finset.mul_sum]
  have hL : ∀ n : ℕ, (rCoeff r n • TensorProduct.map (V.obj.ρ E ^ n) (W.obj.ρ F ^ n)) *
      (TensorProduct.map (V.obj.ρ Kinv) (W.obj.ρ F) + TensorProduct.map (V.obj.ρ F) 1) =
      rCoeff r n • TensorProduct.map (V.obj.ρ E ^ n * V.obj.ρ Kinv) (W.obj.ρ F ^ (n + 1)) +
        rCoeff r n • TensorProduct.map (V.obj.ρ E ^ n * V.obj.ρ F) (W.obj.ρ F ^ n) := by
    intro n
    rw [smul_mul_assoc, mul_add, ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one,
      ← pow_succ, smul_add]
  have hR : ∀ n : ℕ, (TensorProduct.map (V.obj.ρ F) 1 + TensorProduct.map (V.obj.ρ K) (W.obj.ρ F)) *
      (rCoeff r n • TensorProduct.map (V.obj.ρ E ^ n) (W.obj.ρ F ^ n)) =
      rCoeff r n • TensorProduct.map (V.obj.ρ F * V.obj.ρ E ^ n) (W.obj.ρ F ^ n) +
        rCoeff r n • TensorProduct.map (V.obj.ρ K * V.obj.ρ E ^ n) (W.obj.ρ F ^ (n + 1)) := by
    intro n
    rw [mul_smul_comm, add_mul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul,
      ← pow_succ', smul_add]
  simp only [hL, hR, Finset.sum_add_distrib]
  simp only [smul_sub, Finset.sum_sub_distrib] at key
  rw [sub_eq_sub_iff_add_eq_add] at key
  rw [add_comm, key, add_comm]

/-! ### The R-matrix on weight vectors and the coproduct -/

variable {V W}

/-- The R-matrix on the tensor product of two weight vectors of weights `μ` and `ν`:
`R (v ⊗ w) = ∑ ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) q ^ ((μ + 2 n) (ν - 2 n) / 2)
  E ^ n v ⊗ F ^ n w`. -/
theorem rOperator_apply_tmul {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) :
    rOperator V W (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r,
      (rCoeff r n * CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
        ((V.obj.ρ E ^ n) v ⊗ₜ[ℂ] (W.obj.ρ F ^ n) w) := by
  rw [rOperator_eq, Module.End.mul_apply, quasiR, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [LinearMap.smul_apply, TensorProduct.map_tmul, map_smul,
    cartanPart_apply_tmul (H_apply_E_pow hv n) (H_apply_F_pow hw n), smul_smul]

variable (V W)

/-- `R Δ(E) = Δᵒᵖ(E) R`: `R (1 ⊗ E + E ⊗ K) = (E ⊗ 1 + K ⊗ E) R`. -/
theorem rOperator_mul_comul_E :
    rOperator V W * (TensorProduct.map 1 (W.obj.ρ E) + TensorProduct.map (V.obj.ρ E) (W.obj.ρ K)) =
      (TensorProduct.map (V.obj.ρ E) 1 + TensorProduct.map (V.obj.ρ K) (W.obj.ρ E)) * rOperator V W := by
  rw [rOperator_eq, mul_assoc, quasiR_mul_comul_E, ← mul_assoc, mul_add,
    cartanPart_mul_map_E_Kinv, cartanPart_mul_map_one_E, ← add_mul, mul_assoc]

/-- `R Δ(F) = Δᵒᵖ(F) R`: `R (K⁻¹ ⊗ F + F ⊗ 1) = (F ⊗ K⁻¹ + 1 ⊗ F) R`. -/
theorem rOperator_mul_comul_F :
    rOperator V W * (TensorProduct.map (V.obj.ρ Kinv) (W.obj.ρ F) + TensorProduct.map (V.obj.ρ F) 1) =
      (TensorProduct.map (V.obj.ρ F) (W.obj.ρ Kinv) + TensorProduct.map 1 (W.obj.ρ F)) * rOperator V W := by
  rw [rOperator_eq, mul_assoc, quasiR_mul_comul_F, ← mul_assoc, mul_add,
    cartanPart_mul_map_F_one, cartanPart_mul_map_K_F, ← add_mul, mul_assoc]

/-- `R Δ(K) = Δᵒᵖ(K) R`: the R-matrix commutes with `K ⊗ K`. -/
theorem rOperator_mul_comul_K :
    rOperator V W * TensorProduct.map (V.obj.ρ K) (W.obj.ρ K) =
      TensorProduct.map (V.obj.ρ K) (W.obj.ρ K) * rOperator V W := by
  refine Module.End.ext_tmul_of_iSup_eigenspace V.iSup_eigenspace W.iSup_eigenspace
    fun μ ν v w hv hw => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, TensorProduct.map_tmul, V.K_apply hv,
    W.K_apply hw, TensorProduct.smul_tmul_smul, map_smul, rOperator_apply_tmul hv hw, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, TensorProduct.map_tmul, V.K_apply (H_apply_E_pow hv n),
    W.K_apply (H_apply_F_pow hw n), TensorProduct.smul_tmul_smul, smul_smul, smul_smul,
    ← CGP.QPow.add, ← CGP.QPow.add, mul_comm]
  congr 3
  ring

/-- `R Δ(K⁻¹) = Δᵒᵖ(K⁻¹) R`: the R-matrix commutes with `K⁻¹ ⊗ K⁻¹`. -/
theorem rOperator_mul_comul_Kinv :
    rOperator V W * TensorProduct.map (V.obj.ρ Kinv) (W.obj.ρ Kinv) =
      TensorProduct.map (V.obj.ρ Kinv) (W.obj.ρ Kinv) * rOperator V W := by
  refine Module.End.ext_tmul_of_iSup_eigenspace V.iSup_eigenspace W.iSup_eigenspace
    fun μ ν v w hv hw => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, TensorProduct.map_tmul, V.Kinv_apply hv,
    W.Kinv_apply hw, TensorProduct.smul_tmul_smul, map_smul, rOperator_apply_tmul hv hw, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, TensorProduct.map_tmul, V.Kinv_apply (H_apply_E_pow hv n),
    W.Kinv_apply (H_apply_F_pow hw n), TensorProduct.smul_tmul_smul, smul_smul, smul_smul,
    ← CGP.QPow.add, ← CGP.QPow.add, mul_comm]
  congr 3
  ring

/-- `R Δ(H) = Δᵒᵖ(H) R`: the R-matrix commutes with `H ⊗ 1 + 1 ⊗ H`. -/
theorem rOperator_mul_comul_H :
    rOperator V W * (TensorProduct.map (V.obj.ρ H) 1 + TensorProduct.map 1 (W.obj.ρ H)) =
      (TensorProduct.map (V.obj.ρ H) 1 + TensorProduct.map 1 (W.obj.ρ H)) * rOperator V W := by
  refine Module.End.ext_tmul_of_iSup_eigenspace V.iSup_eigenspace W.iSup_eigenspace
    fun μ ν v w hv hw => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    TensorProduct.map_tmul, Module.End.one_apply, Module.End.one_apply, hv, hw,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, map_smul,
    rOperator_apply_tmul hv hw, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
    Module.End.one_apply, Module.End.one_apply, H_apply_E_pow hv n, H_apply_F_pow hw n,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, smul_smul, smul_smul,
    mul_comm]
  congr 2
  ring

/-! ### The braiding map is a morphism -/

/-- The R-matrix followed by the flip intertwines the actions on `V ⊗ W` and on `W ⊗ V`. -/
theorem isRepHom_comm_comp_rOperator :
    Hopf.IsRepHom (Hopf.tensorRep V.obj.ρ W.obj.ρ) (Hopf.tensorRep W.obj.ρ V.obj.ρ)
      ((TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ rOperator V W) := by
  have aux : ∀ (x : UnrolledSl2 ℂ (rootQ r)) (X X' : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V))
      (Y : Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V)),
      Hopf.tensorRep V.obj.ρ W.obj.ρ x = X → Hopf.tensorRep W.obj.ρ V.obj.ρ x = Y →
      Y ∘ₗ (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap =
        (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ X' →
      rOperator V W * X = X' * rOperator V W →
      ((TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ rOperator V W) ∘ₗ
          Hopf.tensorRep V.obj.ρ W.obj.ρ x =
        Hopf.tensorRep W.obj.ρ V.obj.ρ x ∘ₗ
          ((TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ rOperator V W) := by
    intro x X X' Y hX hY h hR
    rw [hX, hY, LinearMap.comp_assoc, ← Module.End.mul_eq_comp (rOperator V W) X, hR,
      Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ← h, LinearMap.comp_assoc]
  refine isRepHom_of_generators ?_ ?_ ?_ ?_ ?_
  · refine aux E _ _ _ (tensorRep_E V.obj.ρ W.obj.ρ) (tensorRep_E W.obj.ρ V.obj.ρ) ?_ (rOperator_mul_comul_E V W)
    apply TensorProduct.ext'
    intro v w
    simp
  · refine aux F _ _ _ (tensorRep_F V.obj.ρ W.obj.ρ) (tensorRep_F W.obj.ρ V.obj.ρ) ?_ (rOperator_mul_comul_F V W)
    apply TensorProduct.ext'
    intro v w
    simp [add_comm]
  · refine aux K _ _ _ (tensorRep_K V.obj.ρ W.obj.ρ) (tensorRep_K W.obj.ρ V.obj.ρ) ?_ (rOperator_mul_comul_K V W)
    apply TensorProduct.ext'
    intro v w
    simp
  · refine aux Kinv _ _ _ (tensorRep_Kinv V.obj.ρ W.obj.ρ) (tensorRep_Kinv W.obj.ρ V.obj.ρ) ?_
      (rOperator_mul_comul_Kinv V W)
    apply TensorProduct.ext'
    intro v w
    simp
  · refine aux H _ _ _ (tensorRep_H V.obj.ρ W.obj.ρ) (tensorRep_H W.obj.ρ V.obj.ρ) ?_ (rOperator_mul_comul_H V W)
    apply TensorProduct.ext'
    intro v w
    simp [add_comm]

/-! ### Naturality and invertibility of the R-matrix -/

variable {V W}

/-- The R-matrix is natural: it commutes with tensor products of morphisms. -/
theorem map_comp_rOperator {V' W' : WeightModuleB r} {g : V.obj.V →ₗ[ℂ] V'.obj.V}
    {f : W.obj.V →ₗ[ℂ] W'.obj.V} (hg : Hopf.IsRepHom V.obj.ρ V'.obj.ρ g)
    (hf : Hopf.IsRepHom W.obj.ρ W'.obj.ρ f) :
    TensorProduct.map g f ∘ₗ rOperator V W = rOperator V' W' ∘ₗ TensorProduct.map g f := by
  have h1 : TensorProduct.map g f ∘ₗ cartanPart V W = cartanPart V' W' ∘ₗ TensorProduct.map g f :=
    Module.End.map_comp_spectralFun₂_of_comp_eq V.iSup_eigenspace W.iSup_eigenspace (hg H) (hf H) _
  have h2 : TensorProduct.map g f ∘ₗ quasiR V W = quasiR V' W' ∘ₗ TensorProduct.map g f := by
    unfold quasiR
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hgn : g ∘ₗ (V.obj.ρ E ^ n) = (V'.obj.ρ E ^ n) ∘ₗ g := by
      have := hg (E ^ n)
      rwa [map_pow, map_pow] at this
    have hfn : f ∘ₗ (W.obj.ρ F ^ n) = (W'.obj.ρ F ^ n) ∘ₗ f := by
      have := hf (F ^ n)
      rwa [map_pow, map_pow] at this
    have hn : TensorProduct.map g f ∘ₗ TensorProduct.map (V.obj.ρ E ^ n) (W.obj.ρ F ^ n) =
        TensorProduct.map (V'.obj.ρ E ^ n) (W'.obj.ρ F ^ n) ∘ₗ TensorProduct.map g f := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hgn, hfn]
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact congrArg _ (LinearMap.congr_fun hn x)
  rw [rOperator_eq, rOperator_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, h2, LinearMap.comp_assoc]

variable (V W)

/-- The factor `q ^ (H ⊗ H / 2)` of the R-matrix is invertible. -/
theorem isUnit_cartanPart : IsUnit (cartanPart V W) := by
  have h1 : cartanPart V W * Module.End.spectralFun₂ (V.obj.ρ H) (W.obj.ρ H)
      (fun μ ν => CGP.qPow r (-(μ * ν / 2))) = 1 := by
    unfold cartanPart
    rw [Module.End.spectralFun₂_mul V.iSup_eigenspace W.iSup_eigenspace]
    simp only [CGP.QPow.mul_neg]
    exact Module.End.spectralFun₂_one V.iSup_eigenspace W.iSup_eigenspace
  have h2 : Module.End.spectralFun₂ (V.obj.ρ H) (W.obj.ρ H)
      (fun μ ν => CGP.qPow r (-(μ * ν / 2))) * cartanPart V W = 1 := by
    unfold cartanPart
    rw [Module.End.spectralFun₂_mul V.iSup_eigenspace W.iSup_eigenspace]
    simp only [mul_comm (CGP.qPow r (-_)), CGP.QPow.mul_neg]
    exact Module.End.spectralFun₂_one V.iSup_eigenspace W.iSup_eigenspace
  exact ⟨⟨_, _, h1, h2⟩, rfl⟩

/-- The coefficient of `1 ⊗ 1` in the R-matrix is `1`. -/
theorem rCoeff_zero (r : ℕ) : rCoeff r 0 = 1 := by
  simp [rCoeff, CGP.QBraceFactorial.zero, CGP.QPow.zero]

/-- The factor `∑ E ^ n ⊗ F ^ n` of the R-matrix is invertible: it is the identity plus a
nilpotent operator. -/
theorem isUnit_quasiR [NeZero r] : IsUnit (quasiR V W) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  have hsplit : quasiR V W = 1 + TensorProduct.map (V.obj.ρ E) 1 *
      ∑ m ∈ Finset.range r', rCoeff (r' + 1) (m + 1) •
        TensorProduct.map (V.obj.ρ E ^ m) (W.obj.ρ F ^ (m + 1)) := by
    unfold quasiR
    rw [Finset.sum_range_succ', rCoeff_zero, pow_zero, pow_zero, one_smul, add_comm,
      Finset.mul_sum]
    congr 1
    · exact TensorProduct.map_id
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_smul_comm, ← TensorProduct.map_mul, ← pow_succ', one_mul]
  rw [hsplit]
  refine IsNilpotent.isUnit_one_add ⟨r' + 1, ?_⟩
  have hcomm : Commute (TensorProduct.map (V.obj.ρ E) (1 : Module.End ℂ W.obj.V))
      (∑ m ∈ Finset.range r', rCoeff (r' + 1) (m + 1) •
        TensorProduct.map (V.obj.ρ E ^ m) (W.obj.ρ F ^ (m + 1))) := by
    refine Commute.sum_right _ _ _ fun m _ => ?_
    refine Commute.smul_right ?_ _
    change TensorProduct.map (V.obj.ρ E) 1 * TensorProduct.map (V.obj.ρ E ^ m) (W.obj.ρ F ^ (m + 1)) =
      TensorProduct.map (V.obj.ρ E ^ m) (W.obj.ρ F ^ (m + 1)) * TensorProduct.map (V.obj.ρ E) 1
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, pow_mul_comm']
  rw [hcomm.mul_pow, TensorProduct.map_pow, V.E_pow, TensorProduct.map_zero_left, zero_mul]

/-- The R-matrix is invertible. -/
theorem isUnit_rOperator [NeZero r] : IsUnit (rOperator V W) := by
  rw [rOperator_eq]
  exact (isUnit_cartanPart V W).mul (isUnit_quasiR V W)

variable {V W}

/-- On a highest weight vector `v` of weight `μ` and a vector `w` of weight `ν` the operator is
the scalar `q ^ (μ ν / 2)`. -/
theorem rOperator_apply_tmul_of_E_apply_eq_zero [NeZero r] {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) (hE : V.obj.ρ E v = 0) :
    rOperator V W (v ⊗ₜ[ℂ] w) = CGP.qPow r (μ * ν / 2) • (v ⊗ₜ[ℂ] w) := by
  rw [rOperator_apply_tmul hv hw, Finset.sum_eq_single 0]
  · simp [rCoeff_zero]
  · intro n _ hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ, Module.End.mul_apply, hE, map_zero, TensorProduct.zero_tmul, smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne r))) h0

/-- On a vector `v` of weight `μ` and a lowest weight vector `w` of weight `ν` the operator is
the scalar `q ^ (μ ν / 2)`. -/
theorem rOperator_apply_tmul_of_F_apply_eq_zero [NeZero r] {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) (hF : W.obj.ρ F w = 0) :
    rOperator V W (v ⊗ₜ[ℂ] w) = CGP.qPow r (μ * ν / 2) • (v ⊗ₜ[ℂ] w) := by
  rw [rOperator_apply_tmul hv hw, Finset.sum_eq_single 0]
  · simp [rCoeff_zero]
  · intro n _ hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ (W.obj.ρ F), Module.End.mul_apply, hF, map_zero, TensorProduct.tmul_zero,
      smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne r))) h0

end WeightModuleB

/-! ### The small modules in coordinates -/

section Examples

variable {r : ℕ}

/-- On the one-dimensional module `ℂ^H_(k r)` the generator `H` acts by `k r`, and `E` and `F`
act by zero. -/
theorem oneDimModule_actions [NeZero r] (k : ℤ) :
    (oneDimModule r k).obj.ρ H (Pi.single 0 1 : Fin 1 → ℂ) =
        ((k : ℂ) * r) • (Pi.single 0 1 : Fin 1 → ℂ) ∧
      (oneDimModule r k).obj.ρ E (Pi.single 0 1 : Fin 1 → ℂ) = 0 ∧
      (oneDimModule r k).obj.ρ F (Pi.single 0 1 : Fin 1 → ℂ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := highestWeightRep_H_single (hwCoeff_intCast_mul_one (NeZero.ne r) k) (0 : Fin 1)
    have e : (k : ℂ) * r - 2 * (((0 : Fin 1) : ℕ) : ℂ) = (k : ℂ) * r := by
      norm_num
    rw [e] at h
    exact h
  · exact highestWeightRep_E_single_zero (hwCoeff_intCast_mul_one (NeZero.ne r) k) (by norm_num)
  · exact highestWeightRep_F_single_last (hwCoeff_intCast_mul_one (NeZero.ne r) k) (i := 0)
      (by norm_num)

/-- The actions of `H`, `E` and `F` on the basis `v_0`, `v_1` of the two-dimensional module
`S_1`: the weights are `1` and `-1`, `E v_1 = v_0`, `E v_0 = 0` and `F v_0 = v_1`. -/
theorem standardModule_one_actions (hr : 1 < r) :
    (standardModule r ⟨1, hr⟩).obj.ρ H (Pi.single 0 1 : Fin 2 → ℂ) =
        (1 : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ) ∧
      (standardModule r ⟨1, hr⟩).obj.ρ H (Pi.single 1 1 : Fin 2 → ℂ) =
        (-1 : ℂ) • (Pi.single 1 1 : Fin 2 → ℂ) ∧
      (standardModule r ⟨1, hr⟩).obj.ρ E (Pi.single 1 1 : Fin 2 → ℂ) =
        (Pi.single 0 1 : Fin 2 → ℂ) ∧
      (standardModule r ⟨1, hr⟩).obj.ρ E (Pi.single 0 1 : Fin 2 → ℂ) = 0 ∧
      (standardModule r ⟨1, hr⟩).obj.ρ F (Pi.single 0 1 : Fin 2 → ℂ) =
        (Pi.single 1 1 : Fin 2 → ℂ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := highestWeightRep_H_single (hwCoeff_natCast_succ r (⟨1, hr⟩ : Fin r)) (0 : Fin 2)
    have e : (((⟨1, hr⟩ : Fin r) : ℕ) : ℂ) - 2 * (((0 : Fin 2) : ℕ) : ℂ) = 1 := by
      norm_num
    rw [e] at h
    exact h
  · have h := highestWeightRep_H_single (hwCoeff_natCast_succ r (⟨1, hr⟩ : Fin r)) (1 : Fin 2)
    have e : (((⟨1, hr⟩ : Fin r) : ℕ) : ℂ) - 2 * (((1 : Fin 2) : ℕ) : ℂ) = -1 := by
      norm_num
    rw [e] at h
    exact h
  · have h := highestWeightRep_E_single_succ (hwCoeff_natCast_succ r (⟨1, hr⟩ : Fin r)) (i := 0)
      (by norm_num)
    have e : hwCoeff r (((⟨1, hr⟩ : Fin r) : ℕ) : ℂ) (0 + 1) = 1 := by
      have hb := CGP.QBrace.one_ne_zero hr
      unfold hwCoeff
      norm_num
      field_simp
    rw [e, one_smul] at h
    exact h
  · exact highestWeightRep_E_single_zero (hwCoeff_natCast_succ r (⟨1, hr⟩ : Fin r)) (by norm_num)
  · exact highestWeightRep_F_single (hwCoeff_natCast_succ r (⟨1, hr⟩ : Fin r)) (i := 0)
      (by norm_num)

/-- The actions of `H`, `E` and `F` on the basis `v_0`, `v_1`, `v_2` of the three-dimensional
module `S_2`: the weights of `v_0` and `v_2` are `2` and `-2`, `E v_2 = ({2} / {1}) v_1`,
`E v_1 = ({2} / {1}) v_0`, `E v_0 = 0`, `F v_0 = v_1` and `F v_1 = v_2`. -/
theorem standardModule_two_actions (hr : 2 < r) :
    (standardModule r ⟨2, hr⟩).obj.ρ H (Pi.single 0 1 : Fin 3 → ℂ) =
        (2 : ℂ) • (Pi.single 0 1 : Fin 3 → ℂ) ∧
      (standardModule r ⟨2, hr⟩).obj.ρ H (Pi.single 2 1 : Fin 3 → ℂ) =
        (-2 : ℂ) • (Pi.single 2 1 : Fin 3 → ℂ) ∧
      (standardModule r ⟨2, hr⟩).obj.ρ E (Pi.single 2 1 : Fin 3 → ℂ) =
        (CGP.qBrace r 2 / CGP.qBrace r 1) • (Pi.single 1 1 : Fin 3 → ℂ) ∧
      (standardModule r ⟨2, hr⟩).obj.ρ E (Pi.single 1 1 : Fin 3 → ℂ) =
        (CGP.qBrace r 2 / CGP.qBrace r 1) • (Pi.single 0 1 : Fin 3 → ℂ) ∧
      (standardModule r ⟨2, hr⟩).obj.ρ E (Pi.single 0 1 : Fin 3 → ℂ) = 0 ∧
      (standardModule r ⟨2, hr⟩).obj.ρ F (Pi.single 0 1 : Fin 3 → ℂ) =
        (Pi.single 1 1 : Fin 3 → ℂ) ∧
      (standardModule r ⟨2, hr⟩).obj.ρ F (Pi.single 1 1 : Fin 3 → ℂ) =
        (Pi.single 2 1 : Fin 3 → ℂ) := by
  have hb := CGP.QBrace.one_ne_zero (Nat.lt_of_succ_lt hr)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := highestWeightRep_H_single (hwCoeff_natCast_succ r (⟨2, hr⟩ : Fin r)) (0 : Fin 3)
    have e : (((⟨2, hr⟩ : Fin r) : ℕ) : ℂ) - 2 * (((0 : Fin 3) : ℕ) : ℂ) = 2 := by
      norm_num
    rw [e] at h
    exact h
  · have h := highestWeightRep_H_single (hwCoeff_natCast_succ r (⟨2, hr⟩ : Fin r)) (2 : Fin 3)
    have e : (((⟨2, hr⟩ : Fin r) : ℕ) : ℂ) - 2 * (((2 : Fin 3) : ℕ) : ℂ) = -2 := by
      norm_num
    rw [e] at h
    exact h
  · have h := highestWeightRep_E_single_succ (hwCoeff_natCast_succ r (⟨2, hr⟩ : Fin r)) (i := 1)
      (by norm_num)
    have e : hwCoeff r (((⟨2, hr⟩ : Fin r) : ℕ) : ℂ) (1 + 1) = CGP.qBrace r 2 / CGP.qBrace r 1 := by
      unfold hwCoeff
      norm_num
      field_simp
    rw [e] at h
    exact h
  · have h := highestWeightRep_E_single_succ (hwCoeff_natCast_succ r (⟨2, hr⟩ : Fin r)) (i := 0)
      (by norm_num)
    have e : hwCoeff r (((⟨2, hr⟩ : Fin r) : ℕ) : ℂ) (0 + 1) = CGP.qBrace r 2 / CGP.qBrace r 1 := by
      unfold hwCoeff
      norm_num
      field_simp
    rw [e] at h
    exact h
  · exact highestWeightRep_E_single_zero (hwCoeff_natCast_succ r (⟨2, hr⟩ : Fin r)) (by norm_num)
  · exact highestWeightRep_F_single (hwCoeff_natCast_succ r (⟨2, hr⟩ : Fin r)) (i := 0)
      (by norm_num)
  · exact highestWeightRep_F_single (hwCoeff_natCast_succ r (⟨2, hr⟩ : Fin r)) (i := 1)
      (by norm_num)

end Examples

end UnrolledSl2

end QuantumGroup
