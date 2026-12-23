/-
Divisibility in a lattice through its integral linear forms.
-/
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Divisible weights

An element of a lattice is a multiple of `n` if all linear forms have values divisible by `n` on it.

* `Supplements.SmallHopf.exists_eq_nsmul_of_forall_dvd`: the criterion.
-/

namespace Supplements.SmallHopf

/-- A weight on which all characters `μ` have values divisible by `n` is a multiple of `n`. -/
theorem exists_eq_nsmul_of_forall_dvd {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {n : ℕ} {x : Λ} (h : ∀ μ : Λ →+ ℤ, (n : ℤ) ∣ μ x) :
    ∃ z : Λ, x = n • z := by
  let b := Module.Free.chooseBasis ℤ Λ
  choose c hc using fun i => h (b.coord i).toAddMonoidHom
  refine ⟨∑ i, c i • b i, ?_⟩
  rw [Finset.smul_sum]
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : b.repr x i = n * c i := hc i
  rw [h1, mul_smul, natCast_zsmul]

end Supplements.SmallHopf
