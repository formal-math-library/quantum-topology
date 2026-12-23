/-
Quantum dimensions at the root of a level.
-/
import Canon.Lemmas.Export.Invariant.QuantumDimensionEval
import Canon.Lemmas.QuantumGroup.LevelParameter
import Canon.Lemmas.QuantumInvariant.Sl2KinkValue
import Canon.Lemmas.RootSystem.LevelWeightsRankOne
import Canon.Lemmas.Tilting.LowRank.DimensionTable
import Canon.Lemmas.Verlinde.KacPeterson
import Canon.QuantumInvariant.WRT.Level

/-!
# Quantum dimensions at the root of a level

At the root of the level `k` the quantum dimension of a module takes the value
`∏ sin (π (β, λ + ρ) / ℓ) / sin (π (β, ρ) / ℓ)`, the product over the positive roots, where `ℓ` is
the lacing number times `k + h^∨`.

## Main results

* `Published3.LevelDimension.eval_quantumDimension`: the value of the quantum dimension.
* `Published3.LevelDimension.eval_quantumDim`: the same for the trace on a block.
* `Published3.LevelDimension.sum_typeA_one_two`: the values `1`, `√2`, `1` for `SU(2)` at the
  level `2`.
-/

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue WRT.Lie

noncomputable section

namespace Published3.LevelDimension

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ}

/-- The two notations for the root of a level. -/
theorem param_eq (C : CartanDatum I) (k : ℕ) :
    IsLevelValue.param C k = C.levelRMatrixRoot k := by
  rw [C.levelRMatrixRoot_val, IsLevelValue.param]
  congr 1
  rw [show C.rootLengthRatio = C.lacingNumber from rfl,
    show (2 : ℂ) * C.lacingNumber * C.index * (k + C.dualCoxeterNumber) =
      2 * (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index) by ring,
    show (2 : ℂ) * Real.pi * Complex.I = 2 * (Real.pi * Complex.I) by ring,
    mul_div_mul_left _ _ two_ne_zero]

/-- Weyl's product at a power of the variable is a Laurent polynomial, and its value is Weyl's
product at the power of the number. -/
theorem laurentEval_qWeylProduct (hC : C.IsFiniteType) (ζ : ℂˣ) (y : I → ℤ) :
    ∃ h : C.qWeylProduct (ratParam ^ C.index) y ∈ laurentRing ℂ,
      laurentEval (ζ : ℂ) ζ.ne_zero ⟨_, h⟩ = C.qWeylProduct (ζ ^ C.index) y := by
  have hm : ∀ m : ℤ, ((ratParam ^ m : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ laurentRing ℂ := fun m => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem_laurentRing _
  let x : (I → ℤ) → ↥(laurentRing ℂ) := fun β =>
    ⟨_, hm (C.index * C.form β y)⟩ - ⟨_, hm (C.index * -C.form β y)⟩
  have hx : ((∏ β ∈ hC.finite_positiveRoots.toFinset, x β : ↥(laurentRing ℂ)) : RatFunc ℂ) =
      C.qWeylProduct (ratParam ^ C.index) y := by
    rw [C.qWeylProduct_eq_prod _ hC, SubmonoidClass.coe_finsetProd]
    refine Finset.prod_congr rfl fun β _ => ?_
    rw [← zpow_mul, ← zpow_mul]
    rfl
  have hmem : C.qWeylProduct (ratParam ^ C.index) y ∈ laurentRing ℂ := by
    rw [← hx]
    exact Subtype.property _
  refine ⟨hmem, ?_⟩
  rw [show (⟨_, hmem⟩ : ↥(laurentRing ℂ)) = ∏ β ∈ hC.finite_positiveRoots.toFinset, x β from
    Subtype.ext hx.symm, map_prod, C.qWeylProduct_eq_prod _ hC]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [map_sub, laurentEval_ratParam_zpow ζ.ne_zero, laurentEval_ratParam_zpow ζ.ne_zero,
    ← zpow_mul, ← zpow_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]

/-- Weyl's product at the root of a level is a power of `2i` times the product of sines. -/
theorem qWeylProduct_level (hC : C.IsSimple) (k : ℕ) (y : I → ℤ) :
    C.qWeylProduct (C.levelRMatrixRoot k ^ C.index) y =
      (2 * Complex.I) ^ hC.1.finite_positiveRoots.toFinset.card *
        (C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) y : ℂ) :=
  C.qWeylProduct_eq_sinWeylProduct hC.1 (by
    rw [C.levelRMatrixRoot_zpow_index (C.index_pos hC.1).ne']
    push_cast
    rfl) y

/-- The trace of `K_{-2ρ}` on a block of level at most `k` has at the root of the level the value
given by the products of sines. -/
theorem eval_quantumDim (hC : C.IsSimple) (k : ℕ)
    (hρ : IsHighestWeightSum C ratParam ρ col) {x : I → ℤ} (hx : x ∈ Set.range col) :
    RatFunc.eval (RingHom.id ℂ) (C.levelRMatrixRoot k : ℂ)
        (IsStrongKirbyLevel.quantumDim C ratParam ρ col x) =
      (C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) x : ℂ) := by
  have h := Export.quantumDim_mul_qWeylProduct C ratParam ρ hC.1 not_isOfFinOrder_ratFuncX hρ hx
  obtain ⟨h₁, e₁⟩ := laurentEval_qWeylProduct hC.1 (C.levelRMatrixRoot k) C.rho
  obtain ⟨h₂, e₂⟩ := laurentEval_qWeylProduct hC.1 (C.levelRMatrixRoot k) (x + C.rho)
  have h₀ : IsStrongKirbyLevel.quantumDim C ratParam ρ col x ∈ laurentRing ℂ :=
    sum_K_neg_twoRho_mem_laurentRing hC.1 hρ x
  have e := congrArg (laurentEval (C.levelRMatrixRoot k : ℂ) (C.levelRMatrixRoot k).ne_zero)
    (show (⟨_, h₀⟩ : ↥(laurentRing ℂ)) * ⟨_, h₁⟩ = ⟨_, h₂⟩ from Subtype.ext h)
  rw [map_mul, e₁, e₂, qWeylProduct_level hC, qWeylProduct_level hC, laurentEval_apply] at e
  have hpos := hC.sinWeylProduct_add_rho_pos (fun i => (hC.d_dvd_lacingNumber i).mul_right _)
    (Verlinde.zero_mem_alcove hC k)
  rw [zero_add] at hpos
  rw [CartanDatum.sinWeylDim, Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hpos.ne')]
  have hI : ((2 : ℂ) * Complex.I) ^ hC.1.finite_positiveRoots.toFinset.card ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  refine mul_left_cancel₀ hI ?_
  rw [← e]
  ring

/-- **The quantum dimension at the root of a level.** It is the quotient of the products of sines,
a positive real number. -/
theorem eval_quantumDimension (hC : C.IsSimple) (k : ℕ) {x : I → ℤ} (hx : C.IsDominant x) :
    RatFunc.eval (algebraMap ℚ ℂ) ((C.levelRMatrixRoot k : ℂ) ^ C.index) (C.quantumDimension x) =
      (C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) x : ℂ) := by
  obtain ⟨N, ρ, hN, hρ⟩ := exists_isHighestWeightSum_const C ratParam hC.1
    (pow_index_pow_ne_one C ratParam hC.1 not_isOfFinOrder_ratFuncX) hx
  rw [← Export.eval_quantumDim_eq_eval_quantumDimension hC hρ ⟨⟨0, hN⟩, rfl⟩
    (C.levelRMatrixRoot k).ne_zero, eval_quantumDim hC k hρ ⟨⟨0, hN⟩, rfl⟩]

/-- The quantum dimensions of `SU(2)` at the level `2` are `1`, `√2` and `1`. -/
theorem sum_typeA_one_two (f : ℝ → ℝ) :
    ∑ x ∈ Verlinde.levelWeights (CartanDatum.typeA 1) 2, f ‖RatFunc.eval (algebraMap ℚ ℂ)
      (((CartanDatum.typeA 1).levelRMatrixRoot 2 : ℂ) ^ (CartanDatum.typeA 1).index)
        ((CartanDatum.typeA 1).quantumDimension x)‖ = f 1 + f √2 + f 1 := by
  have hC : (CartanDatum.typeA 1).IsSimple := CartanDatum.isSimple_typeA le_rfl
  have hw : Verlinde.levelWeights (CartanDatum.typeA 1) 2 =
      (Finset.range 3).image fun (n : ℕ) (_ : Fin 1) => (n : ℤ) := by
    ext x
    rw [← Finset.mem_coe, Verlinde.LevelWeights.coe_eq, CartanDatum.typeA1_mem_levelWeights_iff,
      Finset.mem_image]
    refine ⟨fun h => ⟨(x 0).toNat, Finset.mem_range.2 (by omega), funext fun i => ?_⟩, ?_⟩
    · rw [Subsingleton.elim i 0, Int.toNat_of_nonneg h.1]
    · rintro ⟨n, hn, rfl⟩
      have := Finset.mem_range.1 hn
      constructor <;> dsimp only <;> omega
  have hv : ∀ n : ℕ, ‖RatFunc.eval (algebraMap ℚ ℂ)
      (((CartanDatum.typeA 1).levelRMatrixRoot 2 : ℂ) ^ (CartanDatum.typeA 1).index)
        ((CartanDatum.typeA 1).quantumDimension fun _ => (n : ℤ))‖ =
      |Real.sin (Real.pi * (n + 1) / 4) / Real.sin (Real.pi / 4)| := fun n => by
    rw [eval_quantumDimension hC 2 fun _ => Int.natCast_nonneg n, Complex.norm_real,
      Real.norm_eq_abs, CartanDatum.typeA1_lacingNumber, CartanDatum.typeA1_dualCoxeterNumber,
      CartanDatum.sinWeylDim_typeA_one]
    norm_num
  rw [hw, Finset.sum_image fun a _ b _ h => by exact_mod_cast congrFun h 0, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hv, hv, hv]
  have h4 : (0 : ℝ) < √2 := by positivity
  have e1 : Real.sin (Real.pi * (((0 : ℕ) : ℝ) + 1) / 4) = √2 / 2 := by
    rw [← Real.sin_pi_div_four]
    congr 1
    push_cast
    ring
  have e2 : Real.sin (Real.pi * (((1 : ℕ) : ℝ) + 1) / 4) = 1 := by
    rw [show Real.pi * (((1 : ℕ) : ℝ) + 1) / 4 = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two]
  have e3 : Real.sin (Real.pi * (((2 : ℕ) : ℝ) + 1) / 4) = √2 / 2 := by
    rw [← Real.sin_pi_div_four, ← Real.sin_pi_sub]
    congr 1
    push_cast
    ring
  rw [e1, e2, e3, Real.sin_pi_div_four, div_self (by positivity), abs_one, one_div_div,
    abs_of_pos (by positivity), Real.div_sqrt]

end Published3.LevelDimension

end
