import Canon.Bridge.Proofs.QuantumLie.Value
import Canon.Lemmas.Export.Invariant.QuantumDimensionEval
import Canon.Lemmas.QuantumInvariant.TorusKnot.QuantumDimension

/-!
# The quantum dimension as a rational function and as a trace

The quantum dimension of the simple module of highest weight `x` is the rational function
`QuantumGroup.CartanDatum.quantumDimension` of the quantum parameter, given by Weyl's product over
the positive roots. For a module over the specialisation of Lusztig's form at a number `v` the
quantum dimension is the trace of `K_2ρ` (`Canon.CartanDatum.quantumDimension`). On the Weyl module
of highest weight `x` this trace is the value at `v` of the rational function, for every `v ≠ 0`.

## Main results

* `SharedLemmasB.QuantumDimension.quantumDimension_neg_weightWord`: a module and its dual have the
  same quantum dimension.
* `SharedLemmasB.QuantumDimension.quantumDimension_weylModule`: the trace is the value.
-/

open QuantumGroup QuantumInvariant WRT.Lie

namespace SharedLemmasB.QuantumDimension

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- When a weight is moved by a word in the simple reflections and negated, Weyl's product changes
by a sign that does not depend on the weight. -/
theorem exists_qWeylProduct_neg_weightWord {k : Type*} [Field k] (ζ : kˣ) (hC : C.IsFiniteType)
    (w : List I) :
    ∃ n : ℕ, ∀ y, C.qWeylProduct ζ (-C.weightWord w y) = (-1) ^ n * C.qWeylProduct ζ y := by
  refine ⟨hC.finite_positiveRoots.toFinset.card + w.length, fun y => ?_⟩
  rw [C.qWeylProduct_eq_prod ζ hC]
  simp only [CartanDatum.form_neg_right, neg_neg]
  rw [Finset.prod_congr rfl fun β _ =>
      (neg_sub (((ζ ^ C.form β (C.weightWord w y) : kˣ) : k)) _).symm,
    Finset.prod_neg, ← C.qWeylProduct_eq_prod ζ hC, pow_add, mul_assoc]
  congr 1
  induction w with
  | nil => rw [C.weightWord_nil, List.length_nil, pow_zero, one_mul]
  | cons i w ih =>
    rw [C.weightWord_cons, C.qWeylProduct_simpleReflection ζ hC, ih, List.length_cons, pow_succ]
    ring

/-- The quantum dimension times Weyl's product at `ρ` is Weyl's product at `x + ρ`, with the
variable of the rational functions as parameter. -/
theorem quantumDimension_mul_qWeylProduct (hC : C.IsSimple) {x : I → ℤ} (hx : C.IsDominant x)
    {ζ : (RatFunc ℚ)ˣ} (hζ : (ζ : RatFunc ℚ) = RatFunc.X) :
    C.quantumDimension x * C.qWeylProduct ζ C.rho = C.qWeylProduct ζ (x + C.rho) := by
  rw [CartanDatum.quantumDimension, if_pos ⟨hC, hx⟩,
    finprod_mem_eq_finite_toFinset_prod _ hC.1.finite_positiveRoots, C.qWeylProduct_eq_prod ζ hC.1,
    C.qWeylProduct_eq_prod ζ hC.1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β hβ => ?_
  simp only [Units.val_zpow_eq_zpow_val, hζ]
  exact div_mul_cancel₀ _ (RatFunc.X_zpow_sub_X_zpow_neg_ne_zero
    (hC.1.form_rho_ne_zero (hC.1.finite_positiveRoots.mem_toFinset.1 hβ).1))

/-- The simple modules of highest weights `x` and `-w₀ x`, which are dual to each other, have the
same quantum dimension. -/
theorem quantumDimension_neg_weightWord (hC : C.IsSimple) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) {x : I → ℤ} (hx : C.IsDominant x) :
    C.quantumDimension (-C.weightWord w₀ x) = C.quantumDimension x := by
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hw₀
  let ζ : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hρ : -C.weightWord w₀ C.rho = C.rho := funext fun i => by
    rw [Pi.neg_apply, hσ, neg_neg]
    rfl
  have hdom : C.IsDominant (-C.weightWord w₀ x) := fun i => by
    rw [Pi.neg_apply, hσ, neg_neg]
    exact hx _
  have h₀ : C.qWeylProduct ζ C.rho ≠ 0 := by
    rw [C.qWeylProduct_eq_prod ζ hC.1, Finset.prod_ne_zero_iff]
    intro β hβ
    simp only [Units.val_zpow_eq_zpow_val]
    exact RatFunc.X_zpow_sub_X_zpow_neg_ne_zero
      (hC.1.form_rho_ne_zero (hC.1.finite_positiveRoots.mem_toFinset.1 hβ).1)
  obtain ⟨n, hn⟩ := exists_qWeylProduct_neg_weightWord ζ hC.1 w₀
  have hn₁ : ((-1) ^ n : RatFunc ℚ) = 1 := by
    have h := hn C.rho
    rw [hρ] at h
    exact (mul_eq_right₀ h₀).1 h.symm
  refine mul_right_cancel₀ h₀ ?_
  rw [quantumDimension_mul_qWeylProduct hC hdom rfl, quantumDimension_mul_qWeylProduct hC hx rfl,
    ← one_mul (C.qWeylProduct ζ (x + C.rho)), ← hn₁, ← hn, C.weightWord_add, neg_add, hρ]

/-- The trace of `K_2ρ` on the Weyl module of highest weight `x` at `v` is the value at `v` of the
quantum dimension of the simple module of highest weight `x`. -/
theorem quantumDimension_weylModule (hC : C.IsSimple) (v : ℂˣ) (x : I → ℕ) :
    C.toOther.quantumDimension v (Canon.LusztigSpecialisation.WeylModule C.toOther v x) =
      RatFunc.eval (algebraMap ℚ ℂ) v (C.quantumDimension fun i => x i) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hC.1.exists_isLongestWord
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hw₀
  have hx : C.IsDominant (-C.weightWord w₀ fun i => (x i : ℤ)) := fun i => by
    rw [Pi.neg_apply, hσ, neg_neg]
    exact Int.natCast_nonneg _
  have hi : (C.toOther.connectionIndex : ℤ) = C.index := C.natCast_connectionIndex_toOther hC.1
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂˣ, C.toOther.quantumParameter ζ = v := by
    have hpos : 0 < C.toOther.connectionIndex := by
      have := C.index_pos hC.1
      omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v : ℂ) hpos
    have hz₀ : z ≠ 0 := by
      rintro rfl
      exact v.ne_zero (by rw [← hz, zero_pow hpos.ne'])
    exact ⟨Units.mk0 z hz₀, Units.ext hz⟩
  obtain ⟨N, ρ, hN, hρ⟩ := exists_isHighestWeightSum_const C ratParam hC.1
    (pow_index_pow_ne_one C ratParam hC.1 not_isOfFinOrder_ratFuncX) hx
  have h := (eval_quantumDim hρ hw₀ hC.2.2 ζ x ⟨⟨0, hN⟩, rfl⟩).2
  rw [Export.eval_quantumDim_eq_eval_quantumDimension hC hρ ⟨⟨0, hN⟩, rfl⟩ ζ.ne_zero,
    quantumDimension_neg_weightWord hC hw₀ fun i => Int.natCast_nonneg (x i), hζ] at h
  rw [← hi, zpow_natCast, ← Units.val_pow_eq_pow_val] at h
  subst hζ
  exact h.symm

end SharedLemmasB.QuantumDimension
