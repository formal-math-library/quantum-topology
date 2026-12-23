/-
The scalars of the unrolled quantum group in its two presentations.
-/
import Canon.CGP.ModifiedDim
import Canon.QuantumGroup.Unrolled
import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule

/-!
# Scalars of the unrolled quantum group

The powers of `q = exp (π i / r)`, the brackets `{x}` and the modified dimensions of the typical
modules are written twice, for the field theories and for the weight modules.  They are the same
numbers.  The root of unity of the Turaev–Viro sums at `2 r` is the `q` of the unrolled quantum
group at `r`.

## Main results

* `SharedLemmasB.UnrolledScalars.qPow_eq`, `qBrace_eq`, `modifiedDim_eq`: the scalars agree.
* `SharedLemmasB.UnrolledScalars.turaevViroRoot_two_mul`: the roots of unity agree.
-/

namespace SharedLemmasB.UnrolledScalars

/-- The powers of `q = exp (π i / r)` agree. -/
theorem qPow_eq (r : ℕ) (x : ℂ) : CGP.qPow r x = QuantumSl2.qPow r x :=
  rfl

/-- The brackets `{x} = q ^ x - q ^ (-x)` agree. -/
theorem qBrace_eq (r : ℕ) (x : ℂ) : CGP.qBrace r x = QuantumSl2.qBracket r x :=
  rfl

/-- The modified dimension of a typical module is the factor by which invariants of weight modules
are normalised. -/
theorem modifiedDim_eq (r : ℕ) (α : ℂ) : CGP.modifiedDim r α = QuantumSl2.normalization r α :=
  rfl

/-- The root of unity of the Turaev–Viro sums at `2 r` is the parameter of the unrolled quantum
group at `r`. -/
theorem turaevViroRoot_two_mul (r : ℕ) :
    QuantumGroup.turaevViroRoot (2 * r) = QuantumGroup.UnrolledSl2.rootQ r := by
  refine Units.ext ?_
  simp only [QuantumGroup.turaevViroRoot, QuantumGroup.UnrolledSl2.rootQ, Units.val_mk0,
    Complex.expPrimitiveRoot, CGP.qPow]
  congr 1
  rcases eq_or_ne (r : ℂ) 0 with h | h
  · simp [h]
  · push_cast
    field_simp

end SharedLemmasB.UnrolledScalars
