/-
Weight vectors of weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`:
operators given weight space by weight space, the first terms of Ohtsuki's sums, and the
two-dimensional module `V_α` at `r = 2` in coordinates.
-/
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Module

/-!
# Weight vectors of weight modules

The lemmas of this file do not mention the braiding or the twist of weight modules. They compute,
on weight vectors, the operators from which these are built, for any choice of the scalar attached
to each weight space and of the coefficients of the sum, so that they apply to the operators of the
definition and to altered ones alike.

* `toModule_directSum_tmul`, `toModule_decomp_apply`: an operator acting on the weight space of
  weights `(a, b)` of a tensor product (of weight `a` of a module) by the scalar `f (a, b)` (by
  `f a`) takes a tensor of weight vectors (a weight vector) to that multiple of itself.
* `sum_map_pow_tmul_of_eq_zero`, `sum_comp_pow_apply_of_eq_zero`: on a vector killed by `A`, a sum
  `∑ c n • Aⁿ ⊗ Bⁿ` (a sum `∑ c n • Sⁿ Q Aⁿ`) keeps its term `n = 0` only.
* `TypicalTwo`: the module `V_α` at `r = 2` with its basis `e₀`, `e₁` of weights `α + 1`, `α − 1`,
  the action of `E`, `F`, `K` on it and the coordinates of `V_α ⊗ V_β`.
-/

universe u

open TensorProduct

namespace QuantumSl2.WeightModule

/-! ### Powers of `q` -/

/-- The power `q^x` is multiplicative in the exponent: `q^{x+y} = q^x q^y`. -/
theorem qPow_add (r : ℕ) (x y : ℂ) : qPow r (x + y) = qPow r x * qPow r y := by
  simp only [qPow]; rw [← Complex.exp_add]; congr 1; ring

/-- The power `q^{-x}` is the inverse of `q^x`. -/
theorem qPow_neg (r : ℕ) (x : ℂ) : qPow r (-x) = (qPow r x)⁻¹ := by
  simp only [qPow]; rw [← Complex.exp_neg]; congr 1; ring

/-- The power `q^{nx}` with `n` a natural number is the `n`-th power of `q^x`. -/
theorem qPow_natCast_mul (r n : ℕ) (x : ℂ) : qPow r (n * x) = qPow r x ^ n := by
  simp only [qPow]; rw [← Complex.exp_nat_mul]; congr 1; ring

/-- The power `q^0` is `1`. -/
theorem qPow_zero (r : ℕ) : qPow r 0 = 1 := by simp [qPow]

/-- The power `q^x` is never zero. -/
theorem qPow_ne_zero (r : ℕ) (x : ℂ) : qPow r x ≠ 0 := Complex.exp_ne_zero _

/-- At `r = 2`, `q = i`. -/
theorem qPow_two_one : qPow 2 1 = Complex.I := by
  rw [qPow]; convert Complex.exp_pi_div_two_mul_I using 2; push_cast; ring

/-- At `r = 2`, `q⁴ = 1`. -/
theorem qPow_two_four : qPow 2 4 = 1 := by
  rw [qPow]; convert Complex.exp_two_pi_mul_I using 2; push_cast; ring

/-- At `r = 2`, `q² = −1`. -/
theorem qPow_two_two : qPow 2 2 = -1 := by
  rw [show (2 : ℂ) = (2 : ℕ) * 1 by norm_num, qPow_natCast_mul, qPow_two_one, Complex.I_sq]

/-- At `r = 2`, `q⁻¹ = −i`. -/
theorem qPow_two_neg_one : qPow 2 (-1) = -Complex.I := by
  rw [qPow_neg, qPow_two_one, Complex.inv_I]

/-- At `r = 2`, `q^x` has period `4` in `x`. -/
theorem qPow_two_add_four (x : ℂ) : qPow 2 (x + 4) = qPow 2 x := by
  rw [qPow_add, qPow_two_four, mul_one]

/-- At `r = 2`, `{1} = 2i`. -/
theorem qBracket_two_one : qBracket 2 1 = 2 * Complex.I := by
  rw [qBracket, qPow_neg, qPow_two_one, Complex.inv_I]; ring

/-- At `r = 2`, `q^{1/2}` is a square root of `i`. -/
theorem qPow_two_half_sq : qPow 2 (1 / 2) ^ 2 = Complex.I := by
  rw [← qPow_natCast_mul, ← qPow_two_one]; congr 1; norm_num

/-- At `r = 2`, `q^x = q^y` forces `q^{x−y} = 1`; used to tell powers of `q` apart. -/
theorem qPow_sub_eq_one {r : ℕ} {x y : ℂ} (h : qPow r x = qPow r y) : qPow r (x - y) = 1 := by
  rw [sub_eq_add_neg, qPow_add, qPow_neg, h, mul_inv_cancel₀ (qPow_ne_zero r y)]

/-! ### Inverses of scalar operators -/

/-- `Ring.inverse` of a nonzero scalar operator is the inverse scalar. -/
theorem inverse_smul_one {V : Type*} [AddCommGroup V] [Module ℂ V] (s : ℂ) (hs : s ≠ 0) :
    Ring.inverse (s • (1 : Module.End ℂ V)) = s⁻¹ • 1 := by
  let U : (Module.End ℂ V)ˣ := ⟨s • 1, s⁻¹ • 1,
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hs, one_mul, one_smul],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hs, one_mul, one_smul]⟩
  exact Ring.inverse_unit U

/-- An operator on a nonzero space whose `Ring.inverse` is the nonzero scalar `s` is the scalar
`s⁻¹`. -/
theorem eq_inv_smul_one_of_inverse_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (T : Module.End ℂ V) (s : ℂ) (hs : s ≠ 0) (h : Ring.inverse T = s • 1) : T = s⁻¹ • 1 := by
  by_cases hT : IsUnit T
  · obtain ⟨U, rfl⟩ := hT
    rw [Ring.inverse_unit] at h
    have h1 : (U : Module.End ℂ V) * (s • 1) = 1 := by rw [← h, Units.mul_inv]
    rw [mul_smul_comm, mul_one] at h1
    rw [← h1, smul_smul, inv_mul_cancel₀ hs, one_smul]
  · rw [Ring.inverse_non_unit _ hT] at h
    exact absurd h.symm (smul_ne_zero hs one_ne_zero)

/-! ### Operators given weight space by weight space -/

variable {r : ℕ}

/-- The decomposition of a weight module into its weight spaces takes a weight vector to itself in
its own summand. -/
theorem decomp_symm_apply (M : WeightModule.{u} r) (a : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) :
    (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun μ : ℂ => (M.ρ (Restricted.gen .H)).eigenspace μ)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (Module.End.eigenspaces_iSupIndep _) M.iSup_eigenspace)).symm v =
      DirectSum.lof ℂ ℂ (fun μ : ℂ => (M.ρ (Restricted.gen .H)).eigenspace μ) a ⟨v, hv⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  exact (DirectSum.coeLinearMap_of
    (A := fun μ : ℂ => (M.ρ (Restricted.gen .H)).eigenspace μ) a ⟨v, hv⟩).symm

/-- The operator on `M ⊗ N` that multiplies the tensor product of the weight spaces of weights
`a` and `b` by `f (a, b)` takes `v ⊗ w`, for weight vectors `v`, `w` of these weights, to
`f (a, b) • v ⊗ w`. -/
theorem toModule_directSum_tmul (M N : WeightModule.{u} r) (f : ℂ × ℂ → ℂ) (a b : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) (w : N)
    (hw : w ∈ (N.ρ (Restricted.gen .H)).eigenspace b) :
    (DirectSum.toModule ℂ (ℂ × ℂ) (M ⊗[ℂ] N) (fun i => f i •
        TensorProduct.map ((M.ρ (Restricted.gen .H)).eigenspace i.1).subtype
          ((N.ρ (Restricted.gen .H)).eigenspace i.2).subtype) ∘ₗ
      (TensorProduct.directSum ℂ ℂ _ _).toLinearMap ∘ₗ
        (TensorProduct.congr
          (LinearEquiv.ofBijective
            (DirectSum.coeLinearMap fun μ : ℂ => (M.ρ (Restricted.gen .H)).eigenspace μ)
            (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
              (Module.End.eigenspaces_iSupIndep _) M.iSup_eigenspace)).symm
          (LinearEquiv.ofBijective
            (DirectSum.coeLinearMap fun μ : ℂ => (N.ρ (Restricted.gen .H)).eigenspace μ)
            (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
              (Module.End.eigenspaces_iSupIndep _) N.iSup_eigenspace)).symm).toLinearMap)
      (v ⊗ₜ w) = f (a, b) • (v ⊗ₜ w) := by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
    decomp_symm_apply M a v hv, decomp_symm_apply N b w hw, TensorProduct.directSum_lof_tmul_lof,
    DirectSum.toModule_lof, LinearMap.smul_apply, TensorProduct.map_tmul, Submodule.subtype_apply]

/-- The operator on `M` that multiplies the weight space of weight `a` by `f a` takes a weight
vector `v` of this weight to `f a • v`. -/
theorem toModule_decomp_apply (M : WeightModule.{u} r) (f : ℂ → ℂ) (a : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) :
    (DirectSum.toModule ℂ ℂ M (fun μ => f μ •
        ((M.ρ (Restricted.gen .H)).eigenspace μ).subtype) ∘ₗ
      (LinearEquiv.ofBijective
        (DirectSum.coeLinearMap fun μ : ℂ => (M.ρ (Restricted.gen .H)).eigenspace μ)
        (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
          (Module.End.eigenspaces_iSupIndep _) M.iSup_eigenspace)).symm.toLinearMap) v =
      f a • v := by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, decomp_symm_apply M a v hv,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply]

/-- `Kⁿ` multiplies a weight vector of weight `a` by `q^{na}`. -/
theorem rhoK_pow_apply (M : WeightModule.{u} r) (n : ℕ) (a : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) :
    (M.ρ (Restricted.gen .K) ^ n) v = qPow r (n * a) • v := by
  induction n with
  | zero => simp [qPow_zero]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, M.k_eq_qPow a v hv, map_smul, ih, smul_smul, ← qPow_add]
    congr 2; push_cast; ring

/-! ### The first terms of the sums -/

section Sums

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- On `v ⊗ w` with `A v = 0`, a sum `∑_{n < r} c n • Aⁿ ⊗ Bⁿ` with `1 ≤ r` keeps the term `n = 0`
only. -/
theorem sum_map_pow_tmul_of_eq_zero (hr : 1 ≤ r) (c : ℕ → ℂ) (A : Module.End ℂ V)
    (B : Module.End ℂ W) (v : V) (w : W) (hv : A v = 0) :
    (∑ n ∈ Finset.range r, c n • TensorProduct.map (A ^ n) (B ^ n)) (v ⊗ₜ[ℂ] w) =
      c 0 • (v ⊗ₜ[ℂ] w) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [LinearMap.sum_apply, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · simp
  · intro i _
    rw [LinearMap.smul_apply, TensorProduct.map_tmul, pow_succ A i, Module.End.mul_apply, hv,
      map_zero, zero_tmul, smul_zero]

/-- On `v ⊗ w` with `B w = 0`, a sum `∑_{n < r} c n • Aⁿ ⊗ Bⁿ` with `1 ≤ r` keeps the term `n = 0`
only. -/
theorem sum_map_pow_tmul_of_eq_zero_right (hr : 1 ≤ r) (c : ℕ → ℂ) (A : Module.End ℂ V)
    (B : Module.End ℂ W) (v : V) (w : W) (hw : B w = 0) :
    (∑ n ∈ Finset.range r, c n • TensorProduct.map (A ^ n) (B ^ n)) (v ⊗ₜ[ℂ] w) =
      c 0 • (v ⊗ₜ[ℂ] w) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [LinearMap.sum_apply, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · simp
  · intro i _
    rw [LinearMap.smul_apply, TensorProduct.map_tmul, pow_succ B i, Module.End.mul_apply, hw,
      map_zero, tmul_zero, smul_zero]

/-- The two terms of a sum `∑_{n < 2} c n • Aⁿ ⊗ Bⁿ` on `v ⊗ w`. -/
theorem sum_range_two_map_pow_tmul (c : ℕ → ℂ) (A : Module.End ℂ V) (B : Module.End ℂ W)
    (v : V) (w : W) :
    (∑ n ∈ Finset.range 2, c n • TensorProduct.map (A ^ n) (B ^ n)) (v ⊗ₜ[ℂ] w) =
      c 0 • (v ⊗ₜ[ℂ] w) + c 1 • (A v ⊗ₜ[ℂ] B w) := by
  simp [Finset.sum_range_succ]

/-- On a vector `v` with `A v = 0`, a sum `∑_{n < r} c n • Sⁿ Q Aⁿ` with `1 ≤ r` keeps the term
`n = 0` only. -/
theorem sum_comp_pow_apply_of_eq_zero (hr : 1 ≤ r) (c : ℕ → ℂ) (S Q A : Module.End ℂ V) (v : V)
    (hv : A v = 0) :
    (∑ n ∈ Finset.range r, c n • ((S ^ n) ∘ₗ Q ∘ₗ (A ^ n))) v = c 0 • Q v := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [LinearMap.sum_apply, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · simp
  · intro i _
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, pow_succ A i,
      Module.End.mul_apply, hv, map_zero, map_zero, map_zero, smul_zero]

/-- The two terms of a sum `∑_{n < 2} c n • Sⁿ Q Aⁿ` on a vector. -/
theorem sum_range_two_comp_pow_apply (c : ℕ → ℂ) (S Q A : Module.End ℂ V) (v : V) :
    (∑ n ∈ Finset.range 2, c n • ((S ^ n) ∘ₗ Q ∘ₗ (A ^ n))) v = c 0 • Q v + c 1 • S (Q (A v)) := by
  simp [Finset.sum_range_succ]

end Sums

/-! ### The highest weight vector of the typical module `V_α` -/

section Highest

variable (r : ℕ) [r.AtLeastTwo] (α : ℂ) (hα : α ∈ typicalColours r)

/-- A generator acts on the typical module `V_α = typical r α hα` by the highest weight action of
highest weight `α + r - 1` on `ℂʳ`. -/
theorem typical_ρ_gen (g : GeneratorH) :
    (typical r α hα).ρ (Restricted.gen g) = highestWeightAction r (α + r - 1) r g := by
  show highestWeightRep r (α + r - 1) r le_rfl ⟨1, Or.inl (by push_cast; ring)⟩
    (Restricted.gen g) = _
  simp only [highestWeightRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- The highest weight vector `Pi.single 0 1` of the typical module `V_α = typical r α hα`, of
weight `α + r − 1`. -/
noncomputable def typicalHighest : typical r α hα := Pi.single (0 : Fin r) (1 : ℂ)

/-- The highest weight vector of the typical module `V_α` is a weight vector of weight `α + r - 1`.
-/
theorem typicalHighest_mem : typicalHighest r α hα ∈
    ((typical r α hα).ρ (Restricted.gen .H)).eigenspace (α + r - 1) := by
  refine Module.End.mem_eigenspace_iff.mpr ?_
  rw [typical_ρ_gen]
  funext i
  show (α + r - 1 - 2 * ((i : ℕ) : ℂ)) * (Pi.single (0 : Fin r) (1 : ℂ) : Fin r → ℂ) i =
    (α + r - 1) * (Pi.single (0 : Fin r) (1 : ℂ) : Fin r → ℂ) i
  by_cases hi : i = 0
  · subst hi; simp
  · rw [Pi.single_apply, if_neg hi, mul_zero, mul_zero]

/-- The generator `E` kills the highest weight vector of the typical module `V_α`. -/
theorem rhoE_typicalHighest :
    (typical r α hα).ρ (Restricted.gen .E) (typicalHighest r α hα) = 0 := by
  rw [typical_ρ_gen]
  funext i
  show (if h : (i : ℕ) + 1 < r then eCoeff r (α + r - 1) (i + 1) *
    (Pi.single (0 : Fin r) (1 : ℂ) : Fin r → ℂ) ⟨i + 1, h⟩ else 0) = 0
  split_ifs with h
  · rw [Pi.single_apply, if_neg (fun h0 => by simpa using congrArg Fin.val h0), mul_zero]
  · rfl

end Highest

/-! ### The module `V_α` at `r = 2` -/

namespace TypicalTwo

/-- In the highest weight action at `r = 2` on `ℂ²`, `E` kills the first basis vector. -/
theorem hwE_e0 (μ : ℂ) : highestWeightAction 2 μ 2 .E (Pi.single 0 1) = 0 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 2` on `ℂ²`, `E` takes the second basis vector to a multiple
of the first, by `eCoeff 2 μ 1`. -/
theorem hwE_e1 (μ : ℂ) :
    highestWeightAction 2 μ 2 .E (Pi.single 1 1) = eCoeff 2 μ 1 • Pi.single 0 1 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 2` on `ℂ²`, `F` takes the first basis vector to the second.
-/
theorem hwF_e0 (μ : ℂ) : highestWeightAction 2 μ 2 .F (Pi.single 0 1) = Pi.single 1 1 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 2` on `ℂ²`, `F` kills the second basis vector. -/
theorem hwF_e1 (μ : ℂ) : highestWeightAction 2 μ 2 .F (Pi.single 1 1) = 0 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 2` of highest weight `μ`, `H` multiplies the first basis
vector by `μ`. -/
theorem hwH_e0 (μ : ℂ) : highestWeightAction 2 μ 2 .H (Pi.single 0 1) = μ • Pi.single 0 1 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 2` of highest weight `μ`, `H` multiplies the second basis
vector by `μ - 2`. -/
theorem hwH_e1 (μ : ℂ) :
    highestWeightAction 2 μ 2 .H (Pi.single 1 1) = (μ - 2) • Pi.single 1 1 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

variable (α : ℂ) (hα : α ∈ typicalColours 2)

/-- The basis vector `e₀ = Pi.single 0 1` of `V_α = typical 2 α hα`, of weight `α + 1`. -/
noncomputable def e0 : typical 2 α hα := Pi.single (0 : Fin 2) (1 : ℂ)

/-- The basis vector `e₁ = Pi.single 1 1` of `V_α = typical 2 α hα`, of weight `α − 1`. -/
noncomputable def e1 : typical 2 α hα := Pi.single (1 : Fin 2) (1 : ℂ)

/-- A generator acts on `V_α = typical 2 α hα` by the highest weight action on `ℂ²` of highest
weight `α + 2 - 1`. -/
theorem typical_ρ_gen (g : GeneratorH) :
    (typical 2 α hα).ρ (Restricted.gen g) = highestWeightAction 2 (α + (2 : ℕ) - 1) 2 g := by
  show highestWeightRep 2 (α + (2 : ℕ) - 1) 2 le_rfl ⟨1, Or.inl (by push_cast; ring)⟩
    (Restricted.gen g) = _
  simp only [highestWeightRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- The highest weight `α + r - 1` of `V_α` at `r = 2` is `α + 1`. -/
theorem mu_eq : α + ((2 : ℕ) : ℂ) - 1 = α + 1 := by push_cast; ring

/-- The vector `e₀` of `V_α` at `r = 2` has weight `α + 1`. -/
theorem e0_mem : e0 α hα ∈ ((typical 2 α hα).ρ (Restricted.gen .H)).eigenspace (α + 1) := by
  refine Module.End.mem_eigenspace_iff.mpr ?_
  rw [typical_ρ_gen, mu_eq]; exact hwH_e0 _

/-- The vector `e₁` of `V_α` at `r = 2` has weight `α - 1`. -/
theorem e1_mem : e1 α hα ∈ ((typical 2 α hα).ρ (Restricted.gen .H)).eigenspace (α - 1) := by
  refine Module.End.mem_eigenspace_iff.mpr ?_
  rw [typical_ρ_gen, mu_eq, show α - 1 = α + 1 - 2 by ring]; exact hwH_e1 _

/-- In `V_α` at `r = 2`, `E e₀ = 0`. -/
theorem E_e0 : (typical 2 α hα).ρ (Restricted.gen .E) (e0 α hα) = 0 := by
  rw [typical_ρ_gen]; exact hwE_e0 _

/-- In `V_α` at `r = 2`, `E e₁ = ({α + 1}/{1}) e₀`. -/
theorem E_e1 : (typical 2 α hα).ρ (Restricted.gen .E) (e1 α hα) =
    (qBracket 2 (α + 1) / qBracket 2 1) • e0 α hα := by
  have hb : qBracket 2 1 ≠ 0 := by
    rw [qBracket_two_one]; exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h : eCoeff 2 (α + 1) 1 = qBracket 2 (α + 1) / qBracket 2 1 := by
    rw [eCoeff, Nat.cast_one, sub_add_cancel]; field_simp
  rw [typical_ρ_gen, mu_eq, ← h]; exact hwE_e1 _

/-- In `V_α` at `r = 2`, `F e₀ = e₁`. -/
theorem F_e0 : (typical 2 α hα).ρ (Restricted.gen .F) (e0 α hα) = e1 α hα := by
  rw [typical_ρ_gen]; exact hwF_e0 _

/-- In `V_α` at `r = 2`, `F e₁ = 0`. -/
theorem F_e1 : (typical 2 α hα).ρ (Restricted.gen .F) (e1 α hα) = 0 := by
  rw [typical_ρ_gen]; exact hwF_e1 _

/-- In `V_α` at `r = 2`, `K e₀ = q^{α+1} e₀`. -/
theorem K_e0 : (typical 2 α hα).ρ (Restricted.gen .K) (e0 α hα) = qPow 2 (α + 1) • e0 α hα :=
  (typical 2 α hα).k_eq_qPow _ _ (e0_mem α hα)

/-- In `V_α` at `r = 2`, `K e₁ = q^{α-1} e₁`. -/
theorem K_e1 : (typical 2 α hα).ρ (Restricted.gen .K) (e1 α hα) = qPow 2 (α - 1) • e1 α hα :=
  (typical 2 α hα).k_eq_qPow _ _ (e1_mem α hα)

/-- `0` is a colour of a typical module at `r = 2`. -/
theorem zero_mem : (0 : ℂ) ∈ typicalColours 2 := Or.inr ⟨0, by simp⟩

/-- `2` is a colour of a typical module at `r = 2`. -/
theorem two_mem : (2 : ℂ) ∈ typicalColours 2 := Or.inr ⟨1, by norm_num⟩

/-- The coordinate `v ↦ v i` of `V_α = typical 2 α hα` on `ℂ²`. -/
noncomputable def coord (i : Fin 2) : typical 2 α hα →ₗ[ℂ] ℂ :=
  LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i

/-- The coordinates of `e₀` in `V_α` at `r = 2` are `(1, 0)`. -/
theorem coord_e0 (i : Fin 2) : coord α hα i (e0 α hα) = if i = 0 then 1 else 0 := by
  show (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) i = _
  rw [Pi.single_apply]

/-- The coordinates of `e₁` in `V_α` at `r = 2` are `(0, 1)`. -/
theorem coord_e1 (i : Fin 2) : coord α hα i (e1 α hα) = if i = 1 then 1 else 0 := by
  show (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) i = _
  rw [Pi.single_apply]

/-- `V_α` is not the zero module. -/
theorem nontrivial : Nontrivial (typical 2 α hα) :=
  ⟨⟨e0 α hα, 0, fun h => by simpa [coord_e0] using congrArg (coord α hα 0) h⟩⟩

variable (β : ℂ) (hβ : β ∈ typicalColours 2)

/-- The coordinate `x ⊗ y ↦ xᵢ yⱼ` of `V_α ⊗ V_β`. -/
noncomputable def tensorCoord (i j : Fin 2) : typical 2 α hα ⊗[ℂ] typical 2 β hβ →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (coord α hα i) (coord β hβ j))

/-- The coordinate `(i, j)` of a pure tensor `x ⊗ y` of `V_α ⊗ V_β` is the product of the coordinate
`i` of `x` and the coordinate `j` of `y`. -/
theorem tensorCoord_tmul (i j : Fin 2) (x : typical 2 α hα) (y : typical 2 β hβ) :
    tensorCoord α hα β hβ i j (x ⊗ₜ y) = coord α hα i x * coord β hβ j y := by
  simp [tensorCoord]

/-- The two terms of a sum `∑_{n < 2} c n • Eⁿ ⊗ Fⁿ` on `e₁ ⊗ e₀` in `V_α ⊗ V_β`:
`E e₁ ⊗ F e₀ = ({α + 1}/{1}) e₀ ⊗ e₁`. -/
theorem sum_map_pow_e1_e0 (c : ℕ → ℂ) :
    (∑ n ∈ Finset.range 2, c n • TensorProduct.map ((typical 2 α hα).ρ (Restricted.gen .E) ^ n)
        ((typical 2 β hβ).ρ (Restricted.gen .F) ^ n)) (e1 α hα ⊗ₜ e0 β hβ) =
      c 0 • (e1 α hα ⊗ₜ[ℂ] e0 β hβ) +
        (c 1 * (qBracket 2 (α + 1) / qBracket 2 1)) • (e0 α hα ⊗ₜ[ℂ] e1 β hβ) := by
  rw [sum_range_two_map_pow_tmul, E_e1, F_e0, ← smul_tmul', smul_smul]

/-- The shape of the braiding on `e₁ ⊗ e₀` in `V_α ⊗ V_β`: a sum `∑_{n < 2} c n • Eⁿ ⊗ Fⁿ`, then the
operator multiplying the weight space of weights `(a, b)` by `f (a, b)`, then the flip. -/
theorem comm_toModule_sum_e1_e0 (f : ℂ × ℂ → ℂ) (c : ℕ → ℂ) :
    (TensorProduct.comm ℂ (typical 2 α hα) (typical 2 β hβ)).toLinearMap
      ((DirectSum.toModule ℂ (ℂ × ℂ) (typical 2 α hα ⊗[ℂ] typical 2 β hβ) (fun i => f i •
          TensorProduct.map (((typical 2 α hα).ρ (Restricted.gen .H)).eigenspace i.1).subtype
            (((typical 2 β hβ).ρ (Restricted.gen .H)).eigenspace i.2).subtype) ∘ₗ
        (TensorProduct.directSum ℂ ℂ _ _).toLinearMap ∘ₗ
          (TensorProduct.congr
            (LinearEquiv.ofBijective
              (DirectSum.coeLinearMap fun μ : ℂ =>
                ((typical 2 α hα).ρ (Restricted.gen .H)).eigenspace μ)
              (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
                (Module.End.eigenspaces_iSupIndep _) (typical 2 α hα).iSup_eigenspace)).symm
            (LinearEquiv.ofBijective
              (DirectSum.coeLinearMap fun μ : ℂ =>
                ((typical 2 β hβ).ρ (Restricted.gen .H)).eigenspace μ)
              (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
                (Module.End.eigenspaces_iSupIndep _)
                (typical 2 β hβ).iSup_eigenspace)).symm).toLinearMap)
        ((∑ n ∈ Finset.range 2, c n •
          TensorProduct.map ((typical 2 α hα).ρ (Restricted.gen .E) ^ n)
            ((typical 2 β hβ).ρ (Restricted.gen .F) ^ n)) (e1 α hα ⊗ₜ e0 β hβ))) =
      (f (α - 1, β + 1) * c 0) • (e0 β hβ ⊗ₜ[ℂ] e1 α hα) +
        (f (α + 1, β - 1) * (c 1 * (qBracket 2 (α + 1) / qBracket 2 1))) •
          (e1 β hβ ⊗ₜ[ℂ] e0 α hα) := by
  rw [sum_map_pow_e1_e0, map_add, map_smul, map_smul,
    toModule_directSum_tmul _ _ f _ _ _ (e1_mem α hα) _ (e0_mem β hβ),
    toModule_directSum_tmul _ _ f _ _ _ (e0_mem α hα) _ (e1_mem β hβ), map_add, map_smul,
    map_smul, map_smul, map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    TensorProduct.comm_tmul, smul_smul, smul_smul, mul_comm (c 0), mul_comm (c 1 * _)]

/-- The shape of `θ` on `e₀` in `V_α`: a sum `∑_{n < 2} c n • Sⁿ Q Eⁿ`, `Q` multiplying the weight
space of weight `a` by `g a`, then `Kᵏ`. Only the term `n = 0` acts. -/
theorem pow_toModule_sum_e0 (k : ℕ) (g : ℂ → ℂ) (c : ℕ → ℂ)
    (S : Module.End ℂ (typical 2 α hα)) :
    ((typical 2 α hα).ρ (Restricted.gen .K) ^ k)
      ((∑ n ∈ Finset.range 2, c n • ((S ^ n) ∘ₗ
        (DirectSum.toModule ℂ ℂ (typical 2 α hα) (fun μ => g μ •
            (((typical 2 α hα).ρ (Restricted.gen .H)).eigenspace μ).subtype) ∘ₗ
          (LinearEquiv.ofBijective
            (DirectSum.coeLinearMap fun μ : ℂ =>
              ((typical 2 α hα).ρ (Restricted.gen .H)).eigenspace μ)
            (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
              (Module.End.eigenspaces_iSupIndep _)
              (typical 2 α hα).iSup_eigenspace)).symm.toLinearMap) ∘ₗ
        ((typical 2 α hα).ρ (Restricted.gen .E) ^ n))) (e0 α hα)) =
      (qPow 2 (k * (α + 1)) * (c 0 * g (α + 1))) • e0 α hα := by
  rw [sum_comp_pow_apply_of_eq_zero (r := 2) (by decide) _ _ _ _ _ (E_e0 α hα),
    toModule_decomp_apply _ g _ _ (e0_mem α hα), map_smul, map_smul,
    rhoK_pow_apply _ k _ _ (e0_mem α hα), smul_smul, smul_smul, mul_comm]

/-- The shape of `θ` on `e₁` in `V_α`: a sum `∑_{n < 2} c n • Sⁿ Q Eⁿ`, `Q` multiplying the weight
space of weight `a` by `g a`, then `Kᵏ`, for an operator `S` with `S e₀ = s • e₁`. Both terms
act. -/
theorem pow_toModule_sum_e1 (k : ℕ) (g : ℂ → ℂ) (c : ℕ → ℂ)
    (S : Module.End ℂ (typical 2 α hα)) (s : ℂ) (hS : S (e0 α hα) = s • e1 α hα) :
    ((typical 2 α hα).ρ (Restricted.gen .K) ^ k)
      ((∑ n ∈ Finset.range 2, c n • ((S ^ n) ∘ₗ
        (DirectSum.toModule ℂ ℂ (typical 2 α hα) (fun μ => g μ •
            (((typical 2 α hα).ρ (Restricted.gen .H)).eigenspace μ).subtype) ∘ₗ
          (LinearEquiv.ofBijective
            (DirectSum.coeLinearMap fun μ : ℂ =>
              ((typical 2 α hα).ρ (Restricted.gen .H)).eigenspace μ)
            (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
              (Module.End.eigenspaces_iSupIndep _)
              (typical 2 α hα).iSup_eigenspace)).symm.toLinearMap) ∘ₗ
        ((typical 2 α hα).ρ (Restricted.gen .E) ^ n))) (e1 α hα)) =
      (qPow 2 (k * (α - 1)) *
        (c 0 * g (α - 1) + c 1 * (qBracket 2 (α + 1) / qBracket 2 1) * g (α + 1) * s)) •
        e1 α hα := by
  rw [sum_range_two_comp_pow_apply, E_e1, map_smul,
    toModule_decomp_apply _ g _ _ (e0_mem α hα), toModule_decomp_apply _ g _ _ (e1_mem α hα),
    map_smul, map_smul, hS, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul, map_smul,
    rhoK_pow_apply _ k _ _ (e1_mem α hα), smul_smul]
  congr 1; ring

/-- `−KF e₀ = −q^{α−1} e₁` and `KF e₀ = q^{α−1} e₁` in `V_α`. -/
theorem neg_K_F_e0 :
    (-((typical 2 α hα).ρ (Restricted.gen .K) ∘ₗ (typical 2 α hα).ρ (Restricted.gen .F)))
      (e0 α hα) = (-qPow 2 (α - 1)) • e1 α hα := by
  rw [LinearMap.neg_apply, LinearMap.comp_apply, F_e0, K_e1, neg_smul]

/-- In `V_α` at `r = 2`, `KF e₀ = q^{α-1} e₁`. -/
theorem K_F_e0 :
    ((typical 2 α hα).ρ (Restricted.gen .K) ∘ₗ (typical 2 α hα).ρ (Restricted.gen .F))
      (e0 α hα) = qPow 2 (α - 1) • e1 α hα := by
  rw [LinearMap.comp_apply, F_e0, K_e1]

end TypicalTwo

end QuantumSl2.WeightModule
