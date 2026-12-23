/-
The trace of an operator with one generalised eigenvalue.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# The trace of an operator with one generalised eigenvalue

## Main results

* `Published5.QCharacterTrace.trace_restrict_eq`
-/

open Module Set

namespace Published5.QCharacterTrace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The trace of an operator with the one generalised eigenvalue `a` is `a` times the dimension. -/
theorem trace_restrict_eq {f : End K V} {W : Submodule K V} (hf : MapsTo f W W) {a : K}
    (ha : W ≤ f.maxGenEigenspace a) :
    LinearMap.trace K W (f.restrict hf) = (finrank K W : K) * a := by
  have h : IsNilpotent (f.restrict hf - a • 1) := by
    refine ⟨finrank K V, LinearMap.ext fun w => Subtype.ext ?_⟩
    have hw := ha w.2
    rw [End.maxGenEigenspace_eq_genEigenspace_finrank, End.mem_genEigenspace_nat] at hw
    have hpow : ∀ (n : ℕ) (w : W), (((f.restrict hf - a • 1) ^ n) w : V) =
        ((f - a • 1) ^ n) w := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        intro w
        rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ih]
        rfl
    rw [hpow]
    exact hw
  have h0 := (LinearMap.isNilpotent_trace_of_isNilpotent h).eq_zero
  rw [map_sub, map_smul, LinearMap.trace_one, sub_eq_zero, smul_eq_mul, mul_comm] at h0
  exact h0

end Published5.QCharacterTrace
