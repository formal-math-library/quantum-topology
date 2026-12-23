import Canon.NumberTheory.TotallyPositive
import Canon.Other.Proofs.Category.Fusion.TotallyPositive

/-!
# Totally positive numbers: two definitions that agree

`Canon.IsTotallyPositive x` asks that `x` is algebraic over `ℚ` and that the complex roots of its
minimal polynomial are positive real numbers.  `IsTotallyPositiveB x` asks only the second: the
minimal polynomial of a transcendental element is zero and has every complex number as a root.
-/

namespace Published3.Links.TotallyPositive

/-- The totally positive elements of a field of characteristic zero are the same in both
definitions. -/
theorem isTotallyPositive_iff {k : Type*} [Field k] [CharZero k] (x : k) :
    Canon.IsTotallyPositive x ↔ IsTotallyPositiveB x := by
  constructor
  · rintro ⟨-, h⟩ z hz
    obtain ⟨him, hre⟩ := h z hz
    exact ⟨z.re, hre, Complex.ext rfl him⟩
  · intro h
    refine ⟨?_, fun z hz => ?_⟩
    · by_contra hx
      have h0 : minpoly ℚ x = 0 := minpoly.eq_zero fun hi => hx hi.isAlgebraic
      obtain ⟨r, hr, h0r⟩ := h 0 (by rw [h0, map_zero])
      exact hr.ne (Complex.ofReal_injective (h0r.symm.trans Complex.ofReal_zero.symm)).symm
    · obtain ⟨r, hr, rfl⟩ := h z hz
      exact ⟨Complex.ofReal_im r, hr⟩

end Published3.Links.TotallyPositive
