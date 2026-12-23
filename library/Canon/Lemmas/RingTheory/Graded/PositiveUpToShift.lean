/-
Gradings that are positive up to shifts of the indecomposable projective modules.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.RingTheory.Idempotents

/-!
# Gradings that are positive up to shifts

In a graded algebra `A` an idempotent of degree zero that is primitive among those of degree zero
stands for an indecomposable graded projective module, and `e A^n e'` for the homomorphisms of
degree `n` between two of them. The grading is positive up to shifts if there are shifts of these
modules after which all the homomorphisms have non-negative degrees and those of degree zero
are scalars or isomorphisms.

* `GradedPieces.IsPrimitiveIn`: primitive idempotents of a piece.
* `GradedPieces.IsPositiveUpToShift`: positivity up to shifts.
-/

namespace GradedPieces

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- An idempotent in `A₀`, different from `0`, with no other idempotent of `A₀` beneath it. -/
def IsPrimitiveIn (A₀ : Submodule k A) (e : A) : Prop :=
  e ∈ A₀ ∧ IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ g ∈ A₀, IsIdempotentElem g → e * g * e = g → g = 0 ∨ g = e

/-- There are shifts of the primitive idempotents of degree zero after which every non-zero
`x ∈ e A^n e'` has non-negative degree, and is invertible if this degree is zero; and each
`e A^0 e` consists of the multiples of `e`. -/
def IsPositiveUpToShift (𝒜 : ℤ → Submodule k A) : Prop :=
  (∀ e, IsPrimitiveIn (𝒜 0) e → ∀ x ∈ 𝒜 0, e * x * e = x → ∃ r : k, x = r • e) ∧
  ∃ t : A → ℤ, ∀ e e', IsPrimitiveIn (𝒜 0) e → IsPrimitiveIn (𝒜 0) e' → ∀ (n : ℤ),
    ∀ x ∈ 𝒜 n, e * x * e' = x → x ≠ 0 → 0 ≤ n + t e' - t e ∧
      (n + t e' - t e = 0 → ∃ y ∈ 𝒜 (-n), e' * y * e = y ∧ x * y = e ∧ y * x = e')

variable {B : Type*} [Ring B] [Algebra k B] {𝒜 : ℤ → Submodule k A}

/-- An isomorphism of algebras carries positivity up to shifts to the images of the pieces. -/
theorem IsPositiveUpToShift.map (h : IsPositiveUpToShift 𝒜) (f : A ≃ₐ[k] B) :
    IsPositiveUpToShift fun n => (𝒜 n).map f.toAlgHom.toLinearMap := by
  have hprim : ∀ e, IsPrimitiveIn ((𝒜 0).map f.toAlgHom.toLinearMap) e →
      IsPrimitiveIn (𝒜 0) (f.symm e) := by
    rintro e ⟨⟨a, ha, rfl⟩, hi, h0, hm⟩
    refine ⟨by simpa using ha, ?_, by simpa using h0, fun g hg hgi he => ?_⟩
    · show _ * _ = _
      rw [← map_mul, hi.eq]
    · refine (hm (f g) ⟨g, hg, rfl⟩ (hgi.map f) ?_).imp (fun hz => ?_) (fun hz => ?_)
      · simpa using congrArg f he
      · simpa using hz
      · simpa using congrArg f.symm hz
  obtain ⟨hs, t, ht⟩ := h
  refine ⟨fun e he x hx hex => ?_, t ∘ f.symm, fun e e' he he' n x hx hex hx0 => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨r, hr⟩ := hs _ (hprim e he) a ha (by simpa using congrArg f.symm hex)
    exact ⟨r, by simpa using congrArg f hr⟩
  · obtain ⟨a, ha, rfl⟩ := hx
    have hne : a ≠ 0 := fun h0 => hx0 (by simp [h0])
    obtain ⟨hle, hinv⟩ := ht _ _ (hprim e he) (hprim e' he') n a ha
      (by simpa using congrArg f.symm hex) hne
    refine ⟨hle, fun hz => ?_⟩
    obtain ⟨y, hy, h1, h2, h3⟩ := hinv hz
    exact ⟨f y, ⟨y, hy, rfl⟩, by simpa using congrArg f h1, by simpa using congrArg f h2,
      by simpa using congrArg f h3⟩

end GradedPieces
