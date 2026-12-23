import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Ideal.Span

namespace IntPolyCover

open Polynomial

/-- The family `(3, X + 1, 5)` of `ℤ[X]`, indexed by `Fin 3`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
noncomputable abbrev g₀ : Fin 3 → ℤ[X] := ![3, X + 1, 5]

/-- The family `(3, X + 1, 5)` generates the unit ideal of `ℤ[X]`: `1 = 2·3 − 5`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
theorem span_range_g₀ : Ideal.span (Set.range g₀) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h3 : (3 : ℤ[X]) ∈ Ideal.span (Set.range g₀) := Ideal.subset_span ⟨0, rfl⟩
  have h5 : (5 : ℤ[X]) ∈ Ideal.span (Set.range g₀) := Ideal.subset_span ⟨2, rfl⟩
  have h1 : (1 : ℤ[X]) = 2 * 3 - 5 := by norm_num
  rw [h1]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h3) h5

/-- The family `(3, 5)` of `ℤ[X]`, indexed by `Fin 2`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
noncomputable abbrev g₁ : Fin 2 → ℤ[X] := ![3, 5]

/-- The family `(3, 5)` generates the unit ideal of `ℤ[X]`: `1 = 2·3 − 5`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
theorem span_range_g₁ : Ideal.span (Set.range g₁) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h3 : (3 : ℤ[X]) ∈ Ideal.span (Set.range g₁) := Ideal.subset_span ⟨0, rfl⟩
  have h5 : (5 : ℤ[X]) ∈ Ideal.span (Set.range g₁) := Ideal.subset_span ⟨1, rfl⟩
  have h1 : (1 : ℤ[X]) = 2 * 3 - 5 := by norm_num
  rw [h1]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h3) h5

end IntPolyCover
