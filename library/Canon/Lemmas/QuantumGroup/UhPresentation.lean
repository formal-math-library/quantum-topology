/-
The h-adic quantized enveloping algebra in the generators and relations of its sources.
-/
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.QuantumGroup.UhExp
import Canon.QuantumGroup.UhLift
import Mathlib.Algebra.CharP.Algebra

/-!
# The presentation of the h-adic quantized enveloping algebra

Habiro and Lê have the generators `E_α`, `F_α` and `H_α = d_α H`, the unit `v = exp (h / 2)`, and
quotients by `v_α - v_α⁻¹` in the relations.  The algebra `UhB` has the universal property of these
generators and relations.

## Main results

* `QuantumGroup.UhB.existsUnique_algHom_iff`
-/

namespace QuantumGroup.UhB

open PowerSeries

/-- **The presentation of `U_h`** in its sources.  Let `B` be a complete algebra without torsion.
There is exactly one homomorphism to `B` with given images `e_α`, `f_α` and `h_α` of `E_α`, `F_α`
and `H_α = d_α H` if and only if these satisfy the relations (49)–(53) of Habiro and Lê, for
`v = exp (t h)` and `K_α = exp (t h h_α)`.  They have `t = 1 / 2`, and Lyubashenko has `t = 1`.  In
finite type `U_h` has no torsion itself, by `QuantumGroup.UhB.eq_zero_of_smul_eq_zero`. -/
theorem existsUnique_algHom_iff {k : Type*} [Field k] [Algebra ℚ k] {I : Type*} [DecidableEq I]
    (C : CartanDatum I) {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) {v : (k⟦X⟧)ˣ}
    (hv : (v : k⟦X⟧) = (exp k).subst (X * t)) {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (hB : ∀ b : B, (X : k⟦X⟧) • b = 0 → b = 0)
    (e f h : I → B) :
    (∃! φ : UhB k C t →ₐ[k⟦X⟧] B, ∀ i,
        φ (E k C t i) = e i ∧ φ (F k C t i) = f i ∧ φ (C.d i • H k C t i) = h i) ↔
      (∀ i j, h i * h j = h j * h i ∧ h i * e j - e j * h i = C.pairing i j • e j ∧
        h i * f j - f j * h i = -(C.pairing i j • f j) ∧
        (((v ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - ((v ^ C.d i)⁻¹ : (k⟦X⟧)ˣ)) • (e i * f j - f j * e i) =
          if i = j then Hadic.exp k ((X * t) • h i) - Hadic.exp k (-(X * t) • h i) else 0) ∧
      ∀ i j, i ≠ j →
        ∑ s ∈ Finset.range (C.serreExp i j + 1),
          ((-1 : k⟦X⟧) ^ s * qBinomial (v ^ C.d i) (C.serreExp i j) s) •
            (e i ^ (C.serreExp i j - s) * e j * e i ^ s) = 0 ∧
        ∑ s ∈ Finset.range (C.serreExp i j + 1),
          ((-1 : k⟦X⟧) ^ s * qBinomial (v ^ C.d i) (C.serreExp i j) s) •
            (f i ^ (C.serreExp i j - s) * f j * f i ^ s) = 0 := by
  obtain rfl : v = q k t := Units.ext hv
  have := algebraRat.charZero k
  have hd (i : I) : (C.d i : k) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  constructor
  · rintro ⟨φ, hφ, -⟩
    obtain rfl : (fun i => φ (E k C t i)) = e := funext fun i => (hφ i).1
    obtain rfl : (fun i => φ (F k C t i)) = f := funext fun i => (hφ i).2.1
    obtain rfl : (fun i => φ (C.d i • H k C t i)) = h := funext fun i => (hφ i).2.2
    have hp (i j : I) (x : UhB k C t) : C.d i • C.cartan i j • x = C.pairing i j • x := by
      rw [CartanDatum.pairing, mul_smul, natCast_zsmul]
    refine ⟨fun i j => ⟨?_, ?_, ?_, ?_⟩, fun i j hij => ⟨?_, ?_⟩⟩
    · rw [← map_mul, ← map_mul, smul_mul_smul_comm, H_mul_H k C t i j, mul_comm (C.d i),
        smul_mul_smul_comm]
    · rw [← map_mul, ← map_mul, ← map_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub,
        H_mul_E_sub k C t i j, hp, map_zsmul]
    · rw [← map_mul, ← map_mul, ← map_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub,
        H_mul_F_sub k C t i j, smul_neg, hp, map_neg, map_zsmul]
    · rw [← map_mul, ← map_mul, ← map_sub, ← map_smul]
      split_ifs with hij
      · subst hij
        have hx (a : k⟦X⟧) : (X * C.d i • a) • H k C t i = (X * a) • C.d i • H k C t i := by
          rw [← Nat.cast_smul_eq_nsmul k⟦X⟧ (C.d i) (H k C t i), smul_smul, nsmul_eq_mul]
          ring_nf
        have he (a : k⟦X⟧) : φ (Hadic.exp k ((X * a) • C.d i • H k C t i)) =
            Hadic.exp k ((X * a) • φ (C.d i • H k C t i)) := by
          rw [Hadic.map_exp k φ ⟨a • C.d i • H k C t i, mul_smul _ _ _⟩, map_smul]
        rw [smul_E_mul_F_sub, K_eq_exp, K_inv_eq_exp, ← smul_neg, hx, hx, map_sub, he, he, mul_neg]
      · rw [E_mul_F_of_ne k C t hij, sub_self, smul_zero, map_zero]
    · have := congrArg φ (qSerre_E k C t hij)
      simpa only [qSerre, map_sum, map_smul, map_mul, map_pow, map_zero] using this
    · have := congrArg φ (qSerre_F k C t hij)
      simpa only [qSerre, map_sum, map_smul, map_mul, map_pow, map_zero] using this
  · rintro ⟨h₁, h₂⟩
    set c : I → k⟦X⟧ := fun i => PowerSeries.C ((C.d i : k)⁻¹) with hc
    have hcd (i : I) : c i * (C.d i : k⟦X⟧) = 1 := by
      rw [hc, ← map_natCast (PowerSeries.C (R := k)), ← map_mul, inv_mul_cancel₀ (hd i), map_one]
    have hback (i : I) : C.d i • c i • h i = h i := by
      rw [← Nat.cast_smul_eq_nsmul k⟦X⟧, smul_smul, mul_comm, hcd, one_smul]
    have hpair (i j : I) (x : B) : c i • C.pairing i j • x = C.cartan i j • x := by
      rw [CartanDatum.pairing, ← Int.cast_smul_eq_zsmul k⟦X⟧ ((C.d i : ℤ) * C.cartan i j) x,
        smul_smul, Int.cast_mul, Int.cast_natCast, ← mul_assoc, hcd, one_mul,
        Int.cast_smul_eq_zsmul]
    have hcancel {r : k⟦X⟧} (hr : r ≠ 0) {b : B} (hrb : r • b = 0) : b = 0 := by
      obtain ⟨n, u, rfl⟩ : ∃ n : ℕ, ∃ u : (k⟦X⟧)ˣ, r = X ^ n * (u : k⟦X⟧) :=
        ⟨r.order.toNat, Unit_of_divided_by_X_pow_order r, by
          rw [Unit_of_divided_by_X_pow_order_nonzero hr]
          exact X_pow_order_mul_divXPowOrder.symm⟩
      rw [mul_comm, mul_smul, ← Units.smul_def, smul_eq_zero_iff_eq] at hrb
      clear hr
      induction n with
      | zero => simpa using hrb
      | succ n ih => exact ih (hB _ (by rwa [smul_smul, ← pow_succ']))
    have hs (i : I) : ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - ((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) ≠ 0 := by
      intro h0
      have h1 := congrArg (coeff 1) h0
      rw [← q_nsmul_eq, ← q_neg_eq, map_sub, q_coeff_one, q_coeff_one, map_zero, map_neg,
        sub_neg_eq_add, ← two_mul, map_nsmul] at h1
      simp [ht, hd i] at h1
    have hexp (i : I) (a : k⟦X⟧) : (X * C.d i • a) • c i • h i = (X * a) • h i := by
      rw [smul_smul, nsmul_eq_mul]
      congr 1
      linear_combination (X * a) * hcd i
    have hef (i : I) : e i * f i - f i * e i =
        cartanEval k (c i • h i) (cartanSeries k (C.d i • t)) := by
      refine sub_eq_zero.1 (hcancel (hs i) ?_)
      have e1 : -cartanArg k (C.d i • t) = cartanArg k (C.d i • -t) := by simp [cartanArg]
      rw [smul_sub, (h₁ i i).2.2.2, if_pos rfl, q_pow_val, q_pow_inv_val,
        smul_cartanEval_cartanSeries, e1, cartanEval_exp_eq_exp, cartanEval_exp_eq_exp, hexp, hexp,
        mul_neg, sub_self]
    have hef' (i j : I) (hij : i ≠ j) : e i * f j = f j * e i := by
      have := (h₁ i j).2.2.2
      rw [if_neg hij] at this
      exact sub_eq_zero.1 (hcancel (hs i) this)
    have hrel := preEval_eq_zero_of_relations (k := k) (C := C) (t := t) e f (fun i => c i • h i)
      (fun i j => by simp only [smul_mul_smul_comm, mul_comm (c i), (h₁ i j).1])
      (fun i j => by
        simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, (h₁ i j).2.1, hpair])
      (fun i j => by
        simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, (h₁ i j).2.2.1, smul_neg, hpair])
      hef hef' (fun i j hij => (h₂ i j hij).1) fun i j hij => (h₂ i j hij).2
    refine ⟨lift k C t e f _ hrel, fun i => ⟨lift_E e f _ hrel i, lift_F e f _ hrel i, by
      rw [map_nsmul, lift_H, hback]⟩, fun ψ hψ => hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_⟩
    · rw [(hψ i).1, lift_E]
    · rw [(hψ i).2.1, lift_F]
    · rw [lift_H, ← (hψ i).2.2, ← Nat.cast_smul_eq_nsmul k⟦X⟧, map_smul, smul_smul, hcd, one_smul]

end QuantumGroup.UhB
