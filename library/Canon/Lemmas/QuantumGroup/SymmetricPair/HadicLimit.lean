/-
The classical limit of the h-adic quantum group with values in the enveloping algebra of Serre's
presentation.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseAlgebra
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalLift
import Canon.Lemmas.QuantumGroup.SerreEnvelopingChevalley
import Canon.Lemmas.QuantumGroup.UhRelations

/-!
# The classical limit of `U_h(𝔤)` in `U(𝔤)`

For every Cartan datum there is a homomorphism from `U_h(𝔤)` over `ℂ` at `q = e^h` to the
enveloping algebra of Serre's presentation that evaluates the series at `0` and sends `E_i`,
`F_i` and `(K_i - 1) / (q_i - 1)` to `e_i`, `f_i` and `h_i`.

* `QuantumGroup.UhB.exists_classicalLimitHom`
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} (C : CartanDatum I)

/-- `q ^ n - 1` is `h` times a series with constant coefficient `n`. -/
theorem exists_q_pow_sub_one_eq (n : ℕ) :
    ∃ r : ℂ⟦X⟧, ((q ℂ 1 ^ n : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) - 1 = X * r ∧ constantCoeff r = n := by
  have h0 : constantCoeff ((q ℂ 1 ^ n : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow, constantCoeff_q, one_pow]
  refine ⟨PowerSeries.mk fun p => coeff (p + 1) ((q ℂ 1 ^ n : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧), ?_, ?_⟩
  · conv_lhs => rw [eq_X_mul_shift_add_const ((q ℂ 1 ^ n : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧), h0]
    rw [map_one, add_sub_cancel_right]
  · rw [constantCoeff_mk, zero_add, ← zpow_natCast, coeff_one_q_zpow]
    simp

/-- `(K_i - 1) / (q_i - 1)` lies in `U_h(𝔤)` and is `H_i` modulo `h`. -/
theorem exists_K_sub_one_eq (i : I) :
    ∃ y : UhB ℂ C 1, (K ℂ C 1 i : UhB ℂ C 1) - 1 =
        (((q ℂ 1 ^ C.d i : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) - 1) • y ∧
      toModH ℂ C 1 y = toModH ℂ C 1 (H ℂ C 1 i) := by
  obtain ⟨r, hr, hr0⟩ := exists_q_pow_sub_one_eq (C.d i)
  obtain ⟨P, hP⟩ : ∃ P : (Polynomial ℂ)⟦X⟧,
      P = (exp (Polynomial ℂ)).subst (cartanArg ℂ (C.d i • 1)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Polynomial ℂ)⟦X⟧,
      g = PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (C.d i • 1) := ⟨_, rfl⟩
  have hPq : P = ((q (Polynomial ℂ) g : ((Polynomial ℂ)⟦X⟧)ˣ) : (Polynomial ℂ)⟦X⟧) := by
    rw [hP, q_val, cartanArg, hg, mul_assoc]
  obtain ⟨P', hP', hP'0⟩ : ∃ P' : (Polynomial ℂ)⟦X⟧,
      P - 1 = X * P' ∧ constantCoeff P' = Polynomial.C (C.d i : ℂ) * Polynomial.X := by
    refine ⟨PowerSeries.mk fun p => coeff (p + 1) P, ?_, ?_⟩
    · have h0 : constantCoeff P = 1 := by rw [hPq, constantCoeff_q]
      conv_lhs => rw [eq_X_mul_shift_add_const P, h0]
      rw [map_one, add_sub_cancel_right]
    · rw [constantCoeff_mk, zero_add, hPq, q_coeff_one, hg]
      simp [mul_comm]
  have hru : IsUnit r := isUnit_iff_constantCoeff.mpr (by
    rw [hr0]; exact (Nat.cast_ne_zero.mpr (C.d_pos i).ne').isUnit)
  obtain ⟨s, hs⟩ := hru.exists_left_inv
  refine ⟨s • cartan ℂ C 1 i P', ?_, ?_⟩
  · rw [hr, smul_smul, mul_assoc, mul_comm r, hs, mul_one, K_val, ← hP,
      ← map_one (cartan ℂ C 1 i), ← map_sub, hP', map_mul]
    rw [show cartan ℂ C 1 i (X : (Polynomial ℂ)⟦X⟧) = (X : ℂ⟦X⟧) • (1 : UhB ℂ C 1) by
      rw [cartan, RingHom.comp_apply, preCartan, map_X, mk_X], smul_mul_assoc, one_mul]
  · have hs0 : constantCoeff s * (C.d i : ℂ) = 1 := by
      rw [← hr0, ← map_mul, hs, map_one]
    rw [toModH_smul, toModH_cartan, hP'0, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      ← Algebra.smul_def]
    have h1 : mk ℂ C 1 (PowerSeries.C ((C.d i : ℂ) •
        FreeAlgebra.ι ℂ (Sum.inr (Sum.inr i) : I ⊕ I ⊕ I))) =
        (PowerSeries.C (C.d i : ℂ) : ℂ⟦X⟧) • H ℂ C 1 i := by
      rw [Nat.cast_smul_eq_nsmul, map_nsmul, map_nsmul, map_natCast, Nat.cast_smul_eq_nsmul]
      rfl
    rw [h1, ← toModH_smul, smul_smul, toModH_smul, map_mul, constantCoeff_C, hs0]
    exact one_smul _ _

/-- **The classical limit of `U_h(𝔤)` in `U(𝔤)`.**  There is a homomorphism of rings from
`U_h(𝔤)` to `U(𝔤)` that evaluates the series at `0` and sends `E_i`, `F_i` to `e_i`, `f_i` and
an element `y` with `K_i - 1 = (q_i - 1) y` to `h_i`. -/
theorem exists_classicalLimitHom [DecidableEq I] :
    ∃ π : UhB ℂ C 1 →+* C.Enveloping,
      (∀ i, π (E ℂ C 1 i) = CartanDatum.Enveloping.e C i) ∧
      (∀ i, π (F ℂ C 1 i) = CartanDatum.Enveloping.f C i) ∧
      (∀ i, ∃ y, (K ℂ C 1 i : UhB ℂ C 1) - 1 = (((q ℂ 1 ^ C.d i : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) - 1) • y ∧
        π y = CartanDatum.Enveloping.h C i) ∧
      ∀ (r : ℂ⟦X⟧) u, π (r • u) = constantCoeff r • π u := by
  obtain ⟨φ, hE, hF, hH⟩ :=
    exists_algHom_modH ℂ C 1 (CartanDatum.Enveloping.isChevalleyFamily C)
  refine ⟨(φ : ModH ℂ C 1 →+* C.Enveloping).comp (toModH ℂ C 1 : UhB ℂ C 1 →+* ModH ℂ C 1),
    hE, hF, fun i => ?_, fun r u => ?_⟩
  · obtain ⟨y, hy, hy'⟩ := exists_K_sub_one_eq C i
    exact ⟨y, hy, (congrArg φ hy').trans (hH i)⟩
  · exact (congrArg φ (toModH_smul r u)).trans (map_smul φ _ _)

end UhB

end QuantumGroup
