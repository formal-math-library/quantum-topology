import Canon.Algebra.PositiveBasis
import Canon.Skein.Diagram.Taut

/-!
# Positive bases of a ring

A positive basis of an algebra is a family of its elements, `Algebra.IsPositiveBasis`, and over the
integers also a condition on a basis in the sense of Mathlib, `Module.Basis.IsPositive`: the
coordinates of the products are nonnegative.  The families with the first property are the bases
with the second one.

## Main results

* `SharedLemmasB.isPositive_iff`: a basis is positive exactly when its family is a positive basis.
* `SharedLemmasB.isPositiveBasis_iff_exists`: the positive bases are the families of the positive
  ones among the bases.
-/

namespace SharedLemmasB

variable {ι A : Type*} [Ring A]

/-- A basis of a ring over the integers is positive exactly when the family of its elements is a
positive basis. -/
theorem isPositive_iff (b : Module.Basis ι ℤ A) :
    b.IsPositive ↔ Algebra.IsPositiveBasis ℤ (b : ι → A) := by
  refine ⟨fun h => ⟨b.linearIndependent, b.span_eq, fun i j =>
    ⟨b.repr (b i * b j), h i j, (b.linearCombination_repr _).symm⟩⟩, fun h i j k => ?_⟩
  obtain ⟨m, hm, e⟩ := h.2.2 i j
  have : b.repr (b i * b j) = m :=
    (congrArg b.repr e).trans (b.repr_linearCombination m)
  exact this ▸ hm k

/-- A family of elements of a ring is a positive basis over the integers exactly when it is the
family of a positive basis in the sense of `Module.Basis.IsPositive`. -/
theorem isPositiveBasis_iff_exists (x : ι → A) :
    Algebra.IsPositiveBasis ℤ x ↔ ∃ b : Module.Basis ι ℤ A, ⇑b = x ∧ b.IsPositive := by
  constructor
  · intro h
    have e : ⇑(Module.Basis.mk h.1 h.2.1.ge) = x := Module.Basis.coe_mk ..
    exact ⟨.mk h.1 h.2.1.ge, e, (isPositive_iff _).2 (e.symm ▸ h)⟩
  · rintro ⟨b, rfl, h⟩
    exact (isPositive_iff b).1 h

end SharedLemmasB
