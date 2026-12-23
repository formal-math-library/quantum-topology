import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Projections of graded algebras

The projection to a homogeneous part commutes with multiplication by homogeneous elements, up to
their degree, and with linear maps that preserve degrees.
-/

namespace GradedAlgebra

open DirectSum

variable {ι R A B : Type*} [DecidableEq ι] [CommSemiring R] [Semiring A] [Algebra R A]

section

variable [AddMonoid ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

lemma proj_mem (i : ι) (a : A) : proj 𝒜 i a ∈ 𝒜 i := by
  rw [proj_apply]
  exact SetLike.coe_mem _

lemma proj_of_mem {i : ι} {a : A} (ha : a ∈ 𝒜 i) : proj 𝒜 i a = a :=
  (proj_apply 𝒜 i a).trans (decompose_of_mem_same 𝒜 ha)

/-- Projections commute with linear maps that preserve degrees. -/
lemma proj_map [Semiring B] [Algebra R B] (ℬ : ι → Submodule R B) [GradedAlgebra ℬ]
    (f : A →ₗ[R] B) (hf : ∀ i, ∀ a ∈ 𝒜 i, f a ∈ ℬ i) (i : ι) (a : A) :
    proj ℬ i (f a) = f (proj 𝒜 i a) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous j m =>
    rcases eq_or_ne j i with rfl | hne
    · rw [proj_of_mem ℬ (hf j _ m.2), proj_of_mem 𝒜 m.2]
    · rw [proj_apply, proj_apply, decompose_of_mem_ne ℬ (hf j _ m.2) hne,
        decompose_of_mem_ne 𝒜 m.2 hne, map_zero]
  | add a b ha hb => simp [map_add, ha, hb]

end

section

variable [AddGroup ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

lemma proj_mul_of_right_mem {j : ι} {b : A} (hb : b ∈ 𝒜 j) (i : ι) (a : A) :
    proj 𝒜 i (a * b) = proj 𝒜 (i - j) a * b := by
  simp only [proj_apply]
  conv_lhs => rw [← sub_add_cancel i j]
  exact coe_decompose_mul_add_of_right_mem 𝒜 hb

end

end GradedAlgebra
