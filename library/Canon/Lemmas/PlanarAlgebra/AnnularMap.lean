/-
The right trace of a C*-planar algebra as a positive definite form.
-/
import Canon.Lemmas.PlanarAlgebra.AnnularAdjoint
import Canon.Lemmas.PlanarAlgebra.RightTrace

/-!
# The form of the right trace

In a C*-planar algebra the form `x, y ↦ rightTrace (star x * y)` is a Hermitian positive
definite form on each level.

## Main results

* `Presentation.IsCStar.rightTrace_star`, `Presentation.IsCStar.rightTrace_star_mul_self`,
  `Presentation.IsCStar.eq_zero_of_rightTrace_star_mul_self`.
-/

universe u v w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

namespace Presentation

section CStar

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] [∀ k, StarModule 𝕜 (P k)]
  {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule 𝕜 (P k)] in
/-- The right trace of the image of a combination of tangles is the value of its closure. -/
theorem rightTrace_toFun_eq_closureValue (Φ : Presentation 𝕜 L P incl) (k : ℕ)
    (z : MonoidAlgebra 𝕜 (TangleB L false k k)) :
    Φ.rightTrace k (Φ.toFun k z) = Φ.closureValue k z :=
  Φ.rightTrace_toFun_eq_closure k z

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule 𝕜 (P k)] in
/-- In a planar algebra the right trace is additive. -/
theorem IsPlanar.rightTrace_add {Φ : Presentation 𝕜 L P incl} (hΦ : Φ.IsPlanar) (k : ℕ)
    (x y : P k) : Φ.rightTrace k (x + y) = Φ.rightTrace k x + Φ.rightTrace k y := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  obtain ⟨b, rfl⟩ := Φ.surjective k y
  rw [← map_add, rightTrace_toFun_eq_closureValue, rightTrace_toFun_eq_closureValue,
    rightTrace_toFun_eq_closureValue, IsPlanar.closureValue_add hΦ]

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule 𝕜 (P k)] in
/-- In a planar algebra the right trace commutes with multiplication by scalars. -/
theorem IsPlanar.rightTrace_smul {Φ : Presentation 𝕜 L P incl} (hΦ : Φ.IsPlanar) (k : ℕ)
    (c : 𝕜) (x : P k) : Φ.rightTrace k (c • x) = c * Φ.rightTrace k x := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  rw [← map_smul, rightTrace_toFun_eq_closureValue, rightTrace_toFun_eq_closureValue,
    IsPlanar.closureValue_smul hΦ]

/-- In a C*-planar algebra the right trace of the adjoint is the conjugate of the right
trace. -/
theorem IsCStar.rightTrace_star {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar) (k : ℕ)
    (x : P k) : Φ.rightTrace k (star x) = starRingEnd 𝕜 (Φ.rightTrace k x) := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  rw [← hc.2.2.2.1 k a, rightTrace_toFun_eq_closureValue, rightTrace_toFun_eq_closureValue,
    IsCStar.closureValue_starCombination hc]

/-- In a C*-planar algebra the right trace is positive: the right trace of the adjoint of an
element times the element is a non-negative real number. -/
theorem IsCStar.rightTrace_star_mul_self {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar) (k : ℕ)
    (x : P k) : ∃ r : ℝ, 0 ≤ r ∧ Φ.rightTrace k (star x * x) = (r : 𝕜) := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  obtain ⟨r, hr, e⟩ := IsCStar.closureValue_star_mul_self hc k a
  exact ⟨r, hr, by rw [← hc.2.2.2.1 k a, ← map_mul, rightTrace_toFun_eq_closureValue, e]⟩

/-- In a C*-planar algebra the right trace is faithful. -/
theorem IsCStar.eq_zero_of_rightTrace_star_mul_self {Φ : Presentation 𝕜 L P incl}
    (hc : Φ.IsCStar) (k : ℕ) (x : P k) (h : Φ.rightTrace k (star x * x) = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  rw [← hc.2.2.2.1 k a, ← map_mul, rightTrace_toFun_eq_closureValue] at h
  exact IsCStar.toFun_eq_zero_of_closureValue_eq_zero hc k a h

end CStar

end Presentation

end PlanarAlgebraB
