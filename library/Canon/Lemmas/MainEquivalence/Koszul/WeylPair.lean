import Canon.Lemmas.MainEquivalence.Koszul.QuotientRange
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Length

/-!
# Powers of an operator with a partner

Let `f` and `v` be operators with `f v - v f = 1` over a field of characteristic zero, such as a
derivative and its variable. Then kernel and cokernel of `f ^ e` are `e` times as long as those of
`f`.

## Main results

* `Module.End.length_ker_pow_of_partner`, `Module.End.length_quotient_range_pow_of_partner`
-/

namespace Module.End

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  {f v : Module.End K M}

omit [CharZero K] in
/-- The commutator with a power of the partner. -/
theorem mul_pow_succ_of_partner (h : f * v = v * f + 1) (n : ℕ) :
    f * v ^ (n + 1) = v ^ (n + 1) * f + (n + 1) • v ^ n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    calc f * v ^ (n + 2) = (f * v ^ (n + 1)) * v := by rw [mul_assoc, ← pow_succ]
      _ = v ^ (n + 1) * (v * f + 1) + (n + 1) • (v ^ n * v) := by
        rw [ih, add_mul, mul_assoc, h, smul_mul_assoc]
      _ = v ^ (n + 2) * f + (n + 1 + 1) • v ^ (n + 1) := by
        rw [mul_add, mul_one, ← mul_assoc, ← pow_succ, ← pow_succ, add_assoc, succ_nsmul' _ (n + 1)]

omit [CharZero K] in
/-- The operator takes the power of its partner on its kernel to a factorial. -/
theorem pow_apply_pow_of_partner (h : f * v = v * f + 1) {m : M} (hm : f m = 0) (n : ℕ) :
    (f ^ n) ((v ^ n) m) = n.factorial • m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := LinearMap.congr_fun (mul_pow_succ_of_partner h n) m
    rw [mul_apply, LinearMap.add_apply, mul_apply, hm, map_zero, zero_add,
      LinearMap.smul_apply] at e
    rw [pow_succ, mul_apply, e, map_nsmul, ih, smul_smul, Nat.factorial_succ]

/-- The kernel of a power lies in the range. -/
theorem ker_pow_le_range_of_partner (h : f * v = v * f + 1) (n : ℕ) :
    LinearMap.ker (f ^ n) ≤ LinearMap.range f := by
  induction n with
  | zero =>
    rintro x hx
    obtain rfl : x = 0 := hx
    exact zero_mem _
  | succ n ih =>
    intro x hx
    have hm : f ((f ^ n) x) = 0 := by
      rw [← mul_apply, ← pow_succ']
      exact hx
    set m := (f ^ n) x
    have h₁ := ih (LinearMap.mem_ker.2 (show (f ^ n) (x - (n.factorial : K)⁻¹ • (v ^ n) m) = 0 by
      rw [map_sub, map_smul, pow_apply_pow_of_partner h hm, ← Nat.cast_smul_eq_nsmul K, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul, sub_self]))
    have h₂ : (v ^ n) m ∈ LinearMap.range f := ⟨((n + 1 : ℕ) : K)⁻¹ • (v ^ (n + 1)) m, by
      have e := LinearMap.congr_fun (mul_pow_succ_of_partner h n) m
      rw [mul_apply, LinearMap.add_apply, mul_apply, hm, map_zero, zero_add,
        LinearMap.smul_apply] at e
      rw [map_smul, e, ← Nat.cast_smul_eq_nsmul K, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero), one_smul]⟩
    simpa using add_mem h₁ (Submodule.smul_mem _ (n.factorial : K)⁻¹ h₂)

/-- **The kernel of `f ^ e` is `e` times as long as that of `f`.** -/
theorem length_ker_pow_of_partner (h : f * v = v * f + 1) (e : ℕ) :
    Module.length K (LinearMap.ker (f ^ e)) = e * Module.length K (LinearMap.ker f) := by
  induction e with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Module.length_eq_zero_iff.2 (Submodule.subsingleton_iff_eq_bot.2 LinearMap.ker_id)
  | succ n ih =>
    have hle : LinearMap.ker (f ^ n) ≤ LinearMap.ker (f ^ (n + 1)) := by
      rw [pow_succ']
      exact LinearMap.ker_le_ker_comp _ _
    have hf : ∀ x ∈ LinearMap.ker (f ^ (n + 1)), (f ^ n) x ∈ LinearMap.ker f := fun x hx => by
      rw [LinearMap.mem_ker, ← mul_apply, ← pow_succ']
      exact hx
    rw [Module.length_eq_add_of_exact (Submodule.inclusion hle) ((f ^ n).restrict hf)
      (Submodule.inclusion_injective _) (fun m => ?_) (fun x => ?_), ih, Nat.cast_succ, add_mul,
      one_mul]
    · have hm : (f ^ (n + 1)) ((v ^ n) m.1) = 0 := by
        rw [pow_succ', mul_apply, pow_apply_pow_of_partner h m.2, map_nsmul,
          LinearMap.mem_ker.1 m.2, smul_zero]
      refine ⟨(n.factorial : K)⁻¹ • ⟨(v ^ n) m.1, hm⟩, Subtype.ext ?_⟩
      rw [map_smul]
      change (n.factorial : K)⁻¹ • (f ^ n) ((v ^ n) m.1) = m.1
      rw [pow_apply_pow_of_partner h m.2, ← Nat.cast_smul_eq_nsmul K, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul]
    · constructor
      · intro hx
        exact ⟨⟨x.1, congrArg Subtype.val hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact Subtype.ext y.2

/-- **The cokernel of `f ^ e` is `e` times as long as that of `f`.** -/
theorem length_quotient_range_pow_of_partner (h : f * v = v * f + 1) (e : ℕ) :
    Module.length K (M ⧸ LinearMap.range (f ^ e)) =
      e * Module.length K (M ⧸ LinearMap.range f) := by
  induction e with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Module.length_eq_zero_iff.2 (Submodule.Quotient.subsingleton_iff.2
      LinearMap.range_id)
  | succ n ih =>
    obtain ⟨a, b, ha, hb, hab⟩ :=
      f.exists_exact_quotient_range_pow (ker_pow_le_range_of_partner h n)
    rw [Module.length_eq_add_of_exact a b ha hb hab, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

end Module.End
