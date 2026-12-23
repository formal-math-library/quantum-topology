import Canon.NumberTheory.ModularForms.Conventions

open Matrix ModularGroup OnePoint
open scoped MatrixGroups

namespace ModularGroup.ConventionsSanity

/-- An element of `SL(2, ℤ)` acts on `ℙ¹(ℚ)` through its image in `GL(2, ℚ)`. -/
theorem sl_smul_eq_mapGL_smul (γ : SL(2, ℤ)) (c : OnePoint ℚ) :
    γ • c = SpecialLinearGroup.mapGL ℚ γ • c :=
  rfl

/-- `τ(0) = -1 / -1 = 1`, the first step of `τ²(0) = ∞`. -/
theorem tau_smul_zero : tau • ((0 : ℚ) : OnePoint ℚ) = ((1 : ℚ) : OnePoint ℚ) := by
  rw [sl_smul_eq_mapGL_smul, smul_some_eq_ite]
  simp only [Fin.isValue, SpecialLinearGroup.mapGL_coe_matrix, algebraMap_int_eq,
    SpecialLinearGroup.map_apply_coe, coe_tau, Int.reduceNeg, RingHom.mapMatrix_apply,
    Int.coe_castRingHom, map_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, Int.cast_one, mul_zero, Int.cast_neg, zero_add, neg_eq_zero, one_ne_zero,
    ↓reduceIte, Int.cast_zero, ne_eq, not_false_eq_true, div_self]

/-- Test (source, §8.2): as linear fractional transformations `τ(1) = ∞` and `τ²(0) = ∞`.

Catalogue: nt-not-standard-order-2-and-order-3-generators-of-psl2-z. -/
theorem tau_smul_one_and_tau_sq_smul_zero :
    tau • ((1 : ℚ) : OnePoint ℚ) = ∞ ∧ (tau ^ 2) • ((0 : ℚ) : OnePoint ℚ) = ∞ := by
  have h1 : tau • ((1 : ℚ) : OnePoint ℚ) = ∞ := by
    rw [sl_smul_eq_mapGL_smul, smul_some_eq_ite]
    simp only [Fin.isValue, SpecialLinearGroup.mapGL_coe_matrix, algebraMap_int_eq,
      SpecialLinearGroup.map_apply_coe, coe_tau, Int.reduceNeg, RingHom.mapMatrix_apply,
      Int.coe_castRingHom, map_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, Int.cast_one, mul_one, Int.cast_neg, add_neg_cancel, ↓reduceIte]
  exact ⟨h1, by rw [sq, mul_smul, tau_smul_zero, h1]⟩

/-- Test (source, §8.2), for `σ = S`: `σ(0) = ∞` and `σ²(∞) = ∞`.

Catalogue: nt-not-standard-order-2-and-order-3-generators-of-psl2-z. -/
theorem S_smul_zero_and_S_sq_smul_infty :
    S • ((0 : ℚ) : OnePoint ℚ) = ∞ ∧ (S ^ 2) • (∞ : OnePoint ℚ) = ∞ := by
  have h0 : S • ((0 : ℚ) : OnePoint ℚ) = ∞ := by
    rw [sl_smul_eq_mapGL_smul, smul_some_eq_ite]
    simp only [Fin.isValue, SpecialLinearGroup.mapGL_coe_matrix, algebraMap_int_eq,
      SpecialLinearGroup.map_apply_coe, coe_S, Int.reduceNeg, RingHom.mapMatrix_apply,
      Int.coe_castRingHom, map_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, Int.cast_one, mul_zero, Int.cast_zero, add_zero, ↓reduceIte]
  have hinf : S • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
    rw [sl_smul_eq_mapGL_smul, smul_infty_eq_ite]
    simp only [Fin.isValue, SpecialLinearGroup.mapGL_coe_matrix, algebraMap_int_eq,
      SpecialLinearGroup.map_apply_coe, coe_S, Int.reduceNeg, RingHom.mapMatrix_apply,
      Int.coe_castRingHom, map_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, Int.cast_one, one_ne_zero, ↓reduceIte, Int.cast_zero, div_one]
  exact ⟨h0, by rw [sq, mul_smul, hinf, h0]⟩

/-- `τ` has order `3` in `SL(2, ℤ)` (`τ³ = I`); `-τ = (0 1; -1 1)` and `S T = (0 -1; 1 1)`,
which act on `ℍ` with the same or a conjugate fixed point, have order `6`.

Catalogue: nt-not-standard-order-2-and-order-3-generators-of-psl2-z. -/
theorem orderOf_tau : orderOf tau = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m <;> decide

/-- The class of `τ` has order `3` in `PSL(2, ℤ)`.

Catalogue: nt-not-standard-order-2-and-order-3-generators-of-psl2-z. -/
theorem orderOf_mk_tau : orderOf (QuotientGroup.mk tau : PSL(2, ℤ)) = 3 := by
  have hc : ∀ g : SpecialLinearGroup (Fin 2) ℤ,
      g ∈ Subgroup.center (SpecialLinearGroup (Fin 2) ℤ) →
        (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
    intro g hg
    obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
    rw [← hr, Matrix.scalar_apply]
    exact Matrix.diagonal_apply_ne _ (by decide)
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨?_, fun m hm hm0 => ?_⟩
  · rw [← QuotientGroup.mk_pow, show tau ^ 3 = 1 by decide, QuotientGroup.mk_one]
  · rw [← QuotientGroup.mk_pow, Ne, QuotientGroup.eq_one_iff]
    intro h
    have h01 := hc _ h
    revert h01
    interval_cases m <;> decide

end ModularGroup.ConventionsSanity

namespace Module.End.ConventionsSanity

/-- On `V^ε = V ⧸ Im(ι - ε)` the endomorphism `ι` acts as `ε`: `[ι v] = ε [v]`; for an
involution, `ι` acts trivially on `V^+`.

Catalogue: nt-not-subspace-quotient-subscript-superscript-notation-v-s-v-s. -/
theorem eigenQuotient_mk_apply {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ι : Module.End R V) (ε : R) (v : V) :
    (Submodule.Quotient.mk (ι v) : eigenQuotient ι ε) = ε • Submodule.Quotient.mk v := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact ⟨v, by simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply]⟩

/-- Degenerate case `ι = 1`: `V^+ = V ⧸ Im(0) = V`, so `ℚ^+ ≠ 0`.

Catalogue: nt-not-subspace-quotient-subscript-superscript-notation-v-s-v-s. -/
theorem nontrivial_eigenQuotient_one : Nontrivial (eigenQuotient (1 : Module.End ℚ ℚ) 1) := by
  show Nontrivial (ℚ ⧸ LinearMap.range ((1 : Module.End ℚ ℚ) - (1 : ℚ) • 1))
  rw [Submodule.Quotient.nontrivial_iff, one_smul, sub_self, LinearMap.range_zero]
  exact bot_ne_top

/-- Degenerate case `ι = -1` over `ℚ`: `V^+ = V ⧸ Im(-2) = 0`, since `-2` is surjective.

Catalogue: nt-not-subspace-quotient-subscript-superscript-notation-v-s-v-s. -/
theorem subsingleton_eigenQuotient_neg_one :
    Subsingleton (eigenQuotient (-1 : Module.End ℚ ℚ) 1) := by
  show Subsingleton (ℚ ⧸ LinearMap.range ((-1 : Module.End ℚ ℚ) - (1 : ℚ) • 1))
  rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
  intro x
  refine ⟨-x / 2, ?_⟩
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, Module.End.one_apply,
    smul_eq_mul]
  ring

end Module.End.ConventionsSanity
