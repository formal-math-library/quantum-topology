/-
Regularity of finite-dimensional algebras with a positive anti-involution.
-/
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Algebras with a positive anti-involution

A finite-dimensional algebra with an anti-involution `σ` such that `σ x * x = 0` only for `x = 0`
is semisimple, so each of its elements `x` can be written `x * y * x`.

## Main results

* `QuantumGroup.Centred.isSemisimpleRing_of_antiInvolution`
* `QuantumGroup.Centred.exists_mul_mul_eq_self`
-/

namespace QuantumGroup.Centred

/-- In a semisimple ring every element has a quasi-inverse. -/
theorem exists_mul_mul_eq_self {A : Type*} [Ring A] [IsSemisimpleRing A] (x : A) :
    ∃ y, x * y * x = x := by
  obtain ⟨e, he, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hspan ▸ Ideal.mem_span_singleton_self x)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hspan.symm ▸ Ideal.mem_span_singleton_self e)
  refine ⟨b, ?_⟩
  rw [mul_assoc, hb, ← ha, mul_assoc, he.eq]

/-- A finite-dimensional algebra with an anti-involution `σ` for which `σ x * x` vanishes only
at `x = 0` is semisimple. -/
theorem isSemisimpleRing_of_antiInvolution {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (σ : A → A) (hmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hinv : ∀ x, σ (σ x) = x) (hpos : ∀ x, σ x * x = 0 → x = 0) : IsSemisimpleRing A := by
  have hA : IsArtinianRing A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  refine hpos x ?_
  set y := σ x * x with hy
  have hsy : σ y = y := by rw [hy, hmul, hinv]
  have hmem : y ∈ Ring.jacobson A := Ideal.mul_mem_left _ _ hx
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have hzero : y ^ n = 0 := by
    have := Ideal.pow_mem_pow hmem n
    rw [hn] at this
    simpa using this
  have hpow : ∀ k, σ (y ^ (k + 1)) = y ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa using hsy
    | succ k ih => rw [pow_succ, hmul, hsy, ih, ← pow_succ', pow_succ]
  have hstep : ∀ k, y ^ (k + 2) = 0 → y ^ (k + 1) = 0 := fun k hk => by
    refine hpos _ ?_
    rw [hpow, ← pow_add, show k + 1 + (k + 1) = k + 2 + k by omega, pow_add, hk, zero_mul]
  have hdesc : ∀ k, y ^ (k + 1) = 0 → y = 0 := by
    intro k
    induction k with
    | zero => intro h; simpa using h
    | succ k ih => exact fun h => ih (hstep k h)
  exact hdesc n (pow_eq_zero_of_le n.le_succ hzero)

end QuantumGroup.Centred
