/-
Elements of a relative tensor product as finite sums of pure tensors.
-/
import Mathlib.Algebra.BigOperators.Fin
import Canon.Morita.RelativeTensor

/-!
# Finite sums of pure tensors

`Morita.Bimodule.Tensor.exists_sum_tmul`: every element of the tensor product `X ⊗_B Y` of two
bimodules is a finite sum `∑ xᵢ ⊗ yᵢ` of pure tensors.
-/

open MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type*} [CommRing k] {A B C : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
  [Module k Y] {s : Bimodule k A B X} {t : Bimodule k B C Y}

/-- Every element of `X ⊗_B Y` is a finite sum of pure tensors. -/
theorem Tensor.exists_sum_tmul (z : Tensor s t) :
    ∃ (r : ℕ) (x : Fin r → X) (y : Fin r → Y), z = ∑ i, tmul s t (x i) (y i) := by
  induction z using Tensor.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul x y => exact ⟨1, fun _ => x, fun _ => y, by simp⟩
  | add z w hz hw =>
    obtain ⟨r, x, y, rfl⟩ := hz
    obtain ⟨r', x', y', rfl⟩ := hw
    exact ⟨r + r', Fin.append x x', Fin.append y y', by simp [Fin.sum_univ_add]⟩

end Bimodule

end Morita
