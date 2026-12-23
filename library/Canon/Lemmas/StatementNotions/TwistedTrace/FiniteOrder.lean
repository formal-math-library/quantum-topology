import Canon.Lemmas.LinearAlgebra.TraceRootsOfUnity
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Traces of an operator of finite order

Let the order of an operator `f` be prime to `l`, and let the traces of its powers that are not zero
divide a power of `l` in the algebraic integers.  Then none of them is zero: modulo a prime `r` the
trace of a power does not change if the part of `r`-power order is left out, so the traces are
prime to the order by induction.

## Main results

* `StatementNotions.exists_ringHom_charP`: the algebraic integers modulo a prime.
* `StatementNotions.trace_pow_ne_zero`: the traces are not zero.
-/

namespace StatementNotions

open Finset

/-- The algebraic integers map to a domain of any prime characteristic. -/
theorem exists_ringHom_charP {r : ℕ} (hr : r.Prime) :
    ∃ (F : Type) (_ : CommRing F) (_ : IsDomain F) (_ : CharP F r),
      Nonempty (integralClosure ℤ ℂ →+* F) := by
  have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hr.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hr)
  obtain ⟨Q, hQ, hQr⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(r : ℤ)}).primesOver (integralClosure ℤ ℂ)))
  refine ⟨_ ⧸ Q, inferInstance, inferInstance, (CharP.charP_iff_prime_eq_zero hr).2 ?_,
    ⟨Ideal.Quotient.mk Q⟩⟩
  have h : (r : ℤ) ∈ Q.under ℤ := hQr.over ▸ Ideal.mem_span_singleton_self _
  simpa using (Ideal.Quotient.eq_zero_iff_mem (I := Q)).2 (Ideal.mem_comap.1 h)

/-- **The traces of the powers of an operator of finite order** are not zero if those that are not
zero divide a power of a number prime to the order. -/
theorem trace_pow_ne_zero {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] [AddCommGroup W] [Module ℂ W] {l m n : ℕ} (hm : 0 < m) (hl : m.Coprime l)
    {f : Module.End ℂ V} {p : Module.End ℂ W} (hf : f ^ m = 1)
    (hfp : ∀ k : ℕ, LinearMap.trace ℂ V (f ^ k) ^ 2 =
      LinearMap.trace ℂ V (f ^ k) * LinearMap.trace ℂ W (p ^ k))
    (hp : ∀ k : ℕ, ∃ b : ℂ, IsIntegral ℤ b ∧ LinearMap.trace ℂ W (p ^ k) * b = (l : ℂ) ^ n)
    (k : ℕ) : LinearMap.trace ℂ V (f ^ k) ≠ 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ m
  let z : integralClosure ℤ ℂ := ⟨ζ, hζ.isIntegral hm⟩
  let t (k : ℕ) : integralClosure ℤ ℂ :=
    ∑ i ∈ range m, (Module.finrank ℂ (f.eigenspace (ζ ^ i)) : integralClosure ℤ ℂ) * z ^ (i * k)
  have ht (k) : LinearMap.trace ℂ V (f ^ k) = t k := by
    rw [Module.End.trace_pow_eq_sum_of_pow_eq_one hm hζ hf]
    simp [t, z]
  have hz : z ^ m = 1 := Subtype.ext (by simpa [z] using hζ.pow_eq_one)
  -- modulo a prime `r` only the part of order prime to `r` counts
  have key {r : ℕ} (hr : r.Prime) (hrm : r ∣ m) {k k' : ℕ} (h : k ≡ k' [MOD ordCompl[r] m])
      (h' : t k' ≠ 0) : t k ≠ 0 := by
    obtain ⟨F, _, _, _, ⟨φ⟩⟩ := exists_ringHom_charP hr
    have hk : (t k' : ℂ) = LinearMap.trace ℂ W (p ^ k') := by
      have := hfp k'
      rw [ht, sq] at this
      exact mul_left_cancel₀ (by simpa using h') this
    obtain ⟨b, hb, hbl⟩ := hp k'
    have h₁ : t k' * ⟨b, hb⟩ = (l : integralClosure ℤ ℂ) ^ n :=
      Subtype.ext (by simpa [hk] using hbl)
    have : ExpChar F r := .prime hr
    have hφ : φ z ^ ordCompl[r] m = 1 := by
      rw [← ExpChar.pow_prime_pow_mul_eq_one_iff r (m.factorization r),
        Nat.ordProj_mul_ordCompl_eq_self, ← map_pow, hz, map_one]
    have h₂ : φ (t k) = φ (t k') := by
      simp only [t, map_sum, map_mul, map_natCast, map_pow]
      refine sum_congr rfl fun i _ => congrArg (_ * ·) ?_
      rw [pow_eq_pow_mod _ hφ, (h.mul_left i), ← pow_eq_pow_mod _ hφ]
    intro h₀
    have h₃ : (l : F) = 0 := by
      have := congrArg φ h₁
      rw [map_mul, ← h₂, h₀, map_zero, zero_mul, map_pow, map_natCast] at this
      exact eq_zero_of_pow_eq_zero this.symm
    exact hr.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hl hrm ((CharP.cast_eq_zero_iff F r l).1 h₃))
  have hd (d : ℕ) : ∀ k, 0 < d → m ∣ k * d → t k ≠ 0 := by
    induction d using induction_on_primes with
    | zero => simp
    | one =>
      intro k
      rw [mul_one]
      rintro - ⟨j, rfl⟩ h
      have := ht (m * j)
      rw [pow_mul, hf, one_pow, LinearMap.trace_one, h] at this
      exact (Module.finrank_pos (R := ℂ) (M := V)).ne' (by exact_mod_cast this)
    | prime_mul r d hr ih =>
      intro k hrd hmk
      have hd := pos_of_mul_pos_right hrd r.zero_le
      rw [mul_left_comm] at hmk
      by_cases hrm : r ∣ m
      · have hc := Nat.coprime_ordCompl hr hm.ne'
        obtain ⟨k', h₁, h₂⟩ := Nat.chineseRemainder (hc.pow_left (m.factorization r)) 0 k
        refine key hr hrm h₂.symm (ih k' hd ?_)
        rw [← Nat.ordProj_mul_ordCompl_eq_self m r]
        refine (hc.pow_left _).mul_dvd_of_dvd_of_dvd
          ((Nat.modEq_zero_iff_dvd.1 h₁).mul_right d) (((h₂.mul_right d).dvd_iff dvd_rfl).2 ?_)
        exact hc.symm.dvd_of_dvd_mul_left ((Nat.ordCompl_dvd m r).trans hmk)
      · exact ih k hd ((hr.coprime_iff_not_dvd.2 hrm).symm.dvd_of_dvd_mul_left hmk)
  rw [ht]
  simpa using hd m k hm (dvd_mul_left _ _)

end StatementNotions
