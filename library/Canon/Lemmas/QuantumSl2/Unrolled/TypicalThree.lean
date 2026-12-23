/-
The three-dimensional module `V_α` of the unrolled quantum group of `sl(2)` at `r = 3`,
`q = e^{iπ/3}`, in coordinates, and the three terms of Ohtsuki's sums on it.
-/
import Canon.Lemmas.QuantumSl2.Unrolled.WeightVector

/-!
# The module `V_α` at `r = 3`

As in `Canon.Lemmas.QuantumSl2.Unrolled.WeightVector`, the lemmas of this file do not mention the
braiding or the twist of weight modules: they compute the operators from which these are built,
for any choice of the scalar attached to each weight space and of the coefficients of the sum.

* `sum_range_three_map_pow_tmul`, `sum_range_three_comp_pow_apply`: the three terms of a sum
  `∑_{n < 3} c n • Aⁿ ⊗ Bⁿ` (of a sum `∑_{n < 3} c n • Sⁿ Q Aⁿ`).
* `TypicalThree`: the module `V_α` at `r = 3` with its basis `e₀`, `e₁`, `e₂` of weights `α + 2`,
  `α`, `α − 2`, and the action of `E`, `F`, `K` on it.
-/

universe u

open TensorProduct

namespace QuantumSl2.WeightModule

section Sums

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The three terms of a sum `∑_{n < 3} c n • Aⁿ ⊗ Bⁿ` on `v ⊗ w`. -/
theorem sum_range_three_map_pow_tmul (c : ℕ → ℂ) (A : Module.End ℂ V) (B : Module.End ℂ W)
    (v : V) (w : W) :
    (∑ n ∈ Finset.range 3, c n • TensorProduct.map (A ^ n) (B ^ n)) (v ⊗ₜ[ℂ] w) =
      c 0 • (v ⊗ₜ[ℂ] w) + c 1 • (A v ⊗ₜ[ℂ] B w) + c 2 • (A (A v) ⊗ₜ[ℂ] B (B w)) := by
  simp [Finset.sum_range_succ, pow_two]

/-- The three terms of a sum `∑_{n < 3} c n • Sⁿ Q Aⁿ` on a vector. -/
theorem sum_range_three_comp_pow_apply (c : ℕ → ℂ) (S Q A : Module.End ℂ V) (v : V) :
    (∑ n ∈ Finset.range 3, c n • ((S ^ n) ∘ₗ Q ∘ₗ (A ^ n))) v =
      c 0 • Q v + c 1 • S (Q (A v)) + c 2 • S (S (Q (A (A v)))) := by
  simp [Finset.sum_range_succ, pow_two]

end Sums

/-! ### Powers of `q` at `r = 3` -/

/-- At `r = 3`, `q⁶ = 1`. -/
theorem qPow_three_six : qPow 3 6 = 1 := by
  rw [qPow]; convert Complex.exp_two_pi_mul_I using 2; push_cast; ring

/-- At `r = 3`, `q^x` has period `6` in `x`. -/
theorem qPow_three_add_six (x : ℂ) : qPow 3 (x + 6) = qPow 3 x := by
  rw [qPow_add, qPow_three_six, mul_one]

/-- At `r = 3`, `q³ = −1`. -/
theorem qPow_three_three : qPow 3 3 = -1 := by
  rw [qPow]; convert Complex.exp_pi_mul_I using 2; push_cast; field_simp

/-- At `r = 3`, `{2} = {1}`. -/
theorem qBracket_three_two : qBracket 3 2 = qBracket 3 1 := by
  have h1 : qPow 3 2 = -qPow 3 (-1) := by
    rw [show (2 : ℂ) = -1 + 3 by norm_num, qPow_add, qPow_three_three]; ring
  have h2 : qPow 3 (-2) = -qPow 3 1 := by
    rw [show (-2 : ℂ) = -(3 : ℂ) + 1 by norm_num, qPow_add, qPow_neg, qPow_three_three]; ring
  rw [qBracket, qBracket, h1, h2]; ring

/-- At `r = 3`, `q² − q + 1 = 0`: `q` is a primitive sixth root of unity. -/
theorem qPow_three_one_sq : qPow 3 1 ^ 2 - qPow 3 1 + 1 = 0 := by
  have h3 : qPow 3 1 ^ 3 = -1 := by
    rw [← qPow_natCast_mul, ← qPow_three_three]; congr 1; norm_num
  have h1 : (qPow 3 1 + 1) * (qPow 3 1 ^ 2 - qPow 3 1 + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp h1 with h | h
  · exfalso
    apply qBracket_one_ne_zero 3
    have hq : qPow 3 1 = -1 := by linear_combination h
    rw [qBracket, qPow_neg, hq]
    norm_num
  · exact h

/-! ### The module `V_α` at `r = 3` -/

namespace TypicalThree

/-- In the highest weight action at `r = 3` on `ℂ³`, `E` kills the first basis vector. -/
theorem hwE_e0 (μ : ℂ) : highestWeightAction 3 μ 3 .E (Pi.single 0 1) = 0 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 3` on `ℂ³`, `E` takes the second basis vector to a multiple
of the first, by `eCoeff 3 μ 1`. -/
theorem hwE_e1 (μ : ℂ) :
    highestWeightAction 3 μ 3 .E (Pi.single 1 1) = eCoeff 3 μ 1 • Pi.single 0 1 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 3` on `ℂ³`, `E` takes the third basis vector to a multiple
of the second, by `eCoeff 3 μ 2`. -/
theorem hwE_e2 (μ : ℂ) :
    highestWeightAction 3 μ 3 .E (Pi.single 2 1) = eCoeff 3 μ 2 • Pi.single 1 1 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 3` on `ℂ³`, `F` takes the first basis vector to the second.
-/
theorem hwF_e0 (μ : ℂ) : highestWeightAction 3 μ 3 .F (Pi.single 0 1) = Pi.single 1 1 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 3` on `ℂ³`, `F` takes the second basis vector to the third.
-/
theorem hwF_e1 (μ : ℂ) : highestWeightAction 3 μ 3 .F (Pi.single 1 1) = Pi.single 2 1 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 3` on `ℂ³`, `F` kills the third basis vector. -/
theorem hwF_e2 (μ : ℂ) : highestWeightAction 3 μ 3 .F (Pi.single 2 1) = 0 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 3` of highest weight `μ`, `H` multiplies the first basis
vector by `μ`. -/
theorem hwH_e0 (μ : ℂ) : highestWeightAction 3 μ 3 .H (Pi.single 0 1) = μ • Pi.single 0 1 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 3` of highest weight `μ`, `H` multiplies the second basis
vector by `μ - 2`. -/
theorem hwH_e1 (μ : ℂ) :
    highestWeightAction 3 μ 3 .H (Pi.single 1 1) = (μ - 2) • Pi.single 1 1 := by
  funext i; fin_cases i <;> simp [highestWeightAction]

/-- In the highest weight action at `r = 3` of highest weight `μ`, `H` multiplies the third basis
vector by `μ - 4`. -/
theorem hwH_e2 (μ : ℂ) :
    highestWeightAction 3 μ 3 .H (Pi.single 2 1) = (μ - 4) • Pi.single 2 1 := by
  funext i; fin_cases i <;> simp [highestWeightAction]
  ring

variable (α : ℂ) (hα : α ∈ typicalColours 3)

/-- The basis vector `e₀ = Pi.single 0 1` of `V_α = typical 3 α hα`, of weight `α + 2`. -/
noncomputable def e0 : typical 3 α hα := Pi.single (0 : Fin 3) (1 : ℂ)

/-- The basis vector `e₁ = Pi.single 1 1` of `V_α = typical 3 α hα`, of weight `α`. -/
noncomputable def e1 : typical 3 α hα := Pi.single (1 : Fin 3) (1 : ℂ)

/-- The basis vector `e₂ = Pi.single 2 1` of `V_α = typical 3 α hα`, of weight `α − 2`. -/
noncomputable def e2 : typical 3 α hα := Pi.single (2 : Fin 3) (1 : ℂ)

/-- The highest weight `α + r - 1` of `V_α` at `r = 3` is `α + 2`. -/
theorem mu_eq : α + ((3 : ℕ) : ℂ) - 1 = α + 2 := by push_cast; ring

/-- The vector `e₀` of `V_α` at `r = 3` has weight `α + 2`. -/
theorem e0_mem : e0 α hα ∈ ((typical 3 α hα).ρ (Restricted.gen .H)).eigenspace (α + 2) := by
  refine Module.End.mem_eigenspace_iff.mpr ?_
  rw [typical_ρ_gen, mu_eq]; exact hwH_e0 _

/-- The vector `e₁` of `V_α` at `r = 3` has weight `α`. -/
theorem e1_mem : e1 α hα ∈ ((typical 3 α hα).ρ (Restricted.gen .H)).eigenspace α := by
  refine Module.End.mem_eigenspace_iff.mpr ?_
  rw [typical_ρ_gen, mu_eq]
  have h := hwH_e1 (α + 2)
  rwa [show α + 2 - 2 = α by ring] at h

/-- The vector `e₂` of `V_α` at `r = 3` has weight `α - 2`. -/
theorem e2_mem : e2 α hα ∈ ((typical 3 α hα).ρ (Restricted.gen .H)).eigenspace (α - 2) := by
  refine Module.End.mem_eigenspace_iff.mpr ?_
  rw [typical_ρ_gen, mu_eq]
  have h := hwH_e2 (α + 2)
  rwa [show α + 2 - 4 = α - 2 by ring] at h

/-- In `V_α` at `r = 3`, `E e₀ = 0`. -/
theorem E_e0 : (typical 3 α hα).ρ (Restricted.gen .E) (e0 α hα) = 0 := by
  rw [typical_ρ_gen]; exact hwE_e0 _

/-- `E e₁ = ({α + 2}/{1}) e₀`. -/
theorem E_e1 : (typical 3 α hα).ρ (Restricted.gen .E) (e1 α hα) =
    (qBracket 3 (α + 2) / qBracket 3 1) • e0 α hα := by
  have hb : qBracket 3 1 ≠ 0 := qBracket_one_ne_zero 3
  have h : eCoeff 3 (α + 2) 1 = qBracket 3 (α + 2) / qBracket 3 1 := by
    rw [eCoeff, Nat.cast_one, show α + 2 - 1 + 1 = α + 2 by ring]; field_simp
  rw [typical_ρ_gen, mu_eq, ← h]; exact hwE_e1 _

/-- `E e₂ = ({2}{α + 1}/{1}²) e₁ = ({α + 1}/{1}) e₁`, as `{2} = {1}` at `r = 3`. -/
theorem E_e2 : (typical 3 α hα).ρ (Restricted.gen .E) (e2 α hα) =
    (qBracket 3 (α + 1) / qBracket 3 1) • e1 α hα := by
  have hb : qBracket 3 1 ≠ 0 := qBracket_one_ne_zero 3
  have h : eCoeff 3 (α + 2) 2 = qBracket 3 (α + 1) / qBracket 3 1 := by
    rw [eCoeff, Nat.cast_ofNat, show α + 2 - 2 + 1 = α + 1 by ring, qBracket_three_two]
    field_simp
  rw [typical_ρ_gen, mu_eq, ← h]; exact hwE_e2 _

/-- In `V_α` at `r = 3`, `F e₀ = e₁`. -/
theorem F_e0 : (typical 3 α hα).ρ (Restricted.gen .F) (e0 α hα) = e1 α hα := by
  rw [typical_ρ_gen]; exact hwF_e0 _

/-- In `V_α` at `r = 3`, `F e₁ = e₂`. -/
theorem F_e1 : (typical 3 α hα).ρ (Restricted.gen .F) (e1 α hα) = e2 α hα := by
  rw [typical_ρ_gen]; exact hwF_e1 _

/-- In `V_α` at `r = 3`, `F e₂ = 0`. -/
theorem F_e2 : (typical 3 α hα).ρ (Restricted.gen .F) (e2 α hα) = 0 := by
  rw [typical_ρ_gen]; exact hwF_e2 _

/-- In `V_α` at `r = 3`, `K e₀ = q^{α+2} e₀`. -/
theorem K_e0 : (typical 3 α hα).ρ (Restricted.gen .K) (e0 α hα) = qPow 3 (α + 2) • e0 α hα :=
  (typical 3 α hα).k_eq_qPow _ _ (e0_mem α hα)

/-- In `V_α` at `r = 3`, `K e₁ = q^α e₁`. -/
theorem K_e1 : (typical 3 α hα).ρ (Restricted.gen .K) (e1 α hα) = qPow 3 α • e1 α hα :=
  (typical 3 α hα).k_eq_qPow _ _ (e1_mem α hα)

/-- In `V_α` at `r = 3`, `K e₂ = q^{α-2} e₂`. -/
theorem K_e2 : (typical 3 α hα).ρ (Restricted.gen .K) (e2 α hα) = qPow 3 (α - 2) • e2 α hα :=
  (typical 3 α hα).k_eq_qPow _ _ (e2_mem α hα)

/-- `−KF e₀ = −q^α e₁` in `V_α`. -/
theorem neg_K_F_e0 :
    (-((typical 3 α hα).ρ (Restricted.gen .K) ∘ₗ (typical 3 α hα).ρ (Restricted.gen .F)))
      (e0 α hα) = (-qPow 3 α) • e1 α hα := by
  rw [LinearMap.neg_apply, LinearMap.comp_apply, F_e0, K_e1, neg_smul]

/-- `−KF e₁ = −q^{α−2} e₂` in `V_α`. -/
theorem neg_K_F_e1 :
    (-((typical 3 α hα).ρ (Restricted.gen .K) ∘ₗ (typical 3 α hα).ρ (Restricted.gen .F)))
      (e1 α hα) = (-qPow 3 (α - 2)) • e2 α hα := by
  rw [LinearMap.neg_apply, LinearMap.comp_apply, F_e1, K_e2, neg_smul]

/-- `0` is a colour of a typical module at `r = 3`. -/
theorem zero_mem : (0 : ℂ) ∈ typicalColours 3 := Or.inr ⟨0, by simp⟩

variable (β : ℂ) (hβ : β ∈ typicalColours 3)

/-- The three terms of a sum `∑_{n < 3} c n • Eⁿ ⊗ Fⁿ` on `e₂ ⊗ e₀` in `V_α ⊗ V_β`:
`E e₂ ⊗ F e₀ = ({α + 1}/{1}) e₁ ⊗ e₁` and `E² e₂ ⊗ F² e₀ = ({α + 1}{α + 2}/{1}²) e₀ ⊗ e₂`. -/
theorem sum_map_pow_e2_e0 (c : ℕ → ℂ) :
    (∑ n ∈ Finset.range 3, c n • TensorProduct.map ((typical 3 α hα).ρ (Restricted.gen .E) ^ n)
        ((typical 3 β hβ).ρ (Restricted.gen .F) ^ n)) (e2 α hα ⊗ₜ e0 β hβ) =
      c 0 • (e2 α hα ⊗ₜ[ℂ] e0 β hβ) +
        (c 1 * (qBracket 3 (α + 1) / qBracket 3 1)) • (e1 α hα ⊗ₜ[ℂ] e1 β hβ) +
        (c 2 * (qBracket 3 (α + 1) / qBracket 3 1 * (qBracket 3 (α + 2) / qBracket 3 1))) •
          (e0 α hα ⊗ₜ[ℂ] e2 β hβ) := by
  rw [sum_range_three_map_pow_tmul, E_e2, F_e0, map_smul, E_e1, F_e1, smul_smul,
    ← smul_tmul', ← smul_tmul', smul_smul, smul_smul]

end TypicalThree

end QuantumSl2.WeightModule
