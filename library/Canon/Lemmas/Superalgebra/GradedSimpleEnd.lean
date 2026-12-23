/-
Graded-simple superalgebras with the field as supercentre: the map `A ⊗̂ Aˢᵒᵖ → End_k(A)`.
-/
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.GroupLaw
import Canon.Lemmas.Superalgebra.GradedSimpleTensor

/-!
# The map `A ⊗̂ Aˢᵒᵖ → End_k(A)` of a central simple superalgebra

Let `A` be a nonzero finite-dimensional superalgebra over a field whose only homogeneous
two-sided ideals are `0` and `A` and whose supercentre is the field.  Then the algebra map
`A ⊗̂ Aˢᵒᵖ → End_k(A)`, `a ⊗ b ↦ (x ↦ ± a x b)`, is bijective: its kernel is a homogeneous
two-sided ideal of the graded-simple algebra `A ⊗̂ Aˢᵒᵖ`, and the two sides have the same
dimension.
-/

universe u v

open scoped TensorProduct

namespace GradedTensorProduct

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

/-- For a nonzero superalgebra `A` over a field whose only homogeneous two-sided ideals are `0`
and `A` and whose supercentre is the field, the map `A ⊗̂ Aˢᵒᵖ → End_k(A)` is injective. -/
theorem toEnd_injective [Nontrivial A]
    (hA : ∀ I : Ideal A, I.IsTwoSided → I.IsHomogeneous 𝒜 → I = ⊥ ∨ I = ⊤)
    (hAc : Algebra.HasTrivialSupercenter 𝒜) : Function.Injective (toEnd 𝒜) := by
  have hker : (RingHom.ker (toEnd 𝒜)).IsHomogeneous
      (TenfoldWay.tensorGrading 𝒜 (Algebra.SuperOpposite.grading 𝒜)) := fun i z hz => by
    rw [RingHom.mem_ker] at hz ⊢
    have h := map_proj (TenfoldWay.tensorGrading 𝒜 (Algebra.SuperOpposite.grading 𝒜))
      (Module.End.parityGrading 𝒜) (toEnd 𝒜) (fun _ _ h => toEnd_mem 𝒜 h) i z
    rw [hz, map_zero] at h
    exact h
  rcases eq_bot_or_eq_top_of_isHomogeneous 𝒜 (Algebra.SuperOpposite.grading 𝒜) hA hAc
    (Algebra.SuperOpposite.eq_bot_or_eq_top_of_isHomogeneous 𝒜 hA) _ inferInstance hker
    with h | h
  · exact (RingHom.injective_iff_ker_eq_bot _).mpr h
  · have h1 : (1 : 𝒜 ᵍ⊗[k] Algebra.SuperOpposite.grading 𝒜) ∈ RingHom.ker (toEnd 𝒜) :=
      h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact absurd h1 one_ne_zero

/-- For a nonzero finite-dimensional superalgebra `A` over a field whose only homogeneous
two-sided ideals are `0` and `A` and whose supercentre is the field, the map
`A ⊗̂ Aˢᵒᵖ → End_k(A)` is bijective: it is injective, and both sides have dimension
`(dim A)²`. -/
theorem toEnd_bijective [Nontrivial A] [FiniteDimensional k A]
    (hA : ∀ I : Ideal A, I.IsTwoSided → I.IsHomogeneous 𝒜 → I = ⊥ ∨ I = ⊤)
    (hAc : Algebra.HasTrivialSupercenter 𝒜) : Function.Bijective (toEnd 𝒜) := by
  have : FiniteDimensional k (Algebra.SuperOpposite 𝒜) :=
    Module.Finite.equiv (Algebra.SuperOpposite.toSuperOpposite 𝒜)
  have : FiniteDimensional k (𝒜 ᵍ⊗[k] Algebra.SuperOpposite.grading 𝒜) :=
    Module.Finite.equiv (GradedTensorProduct.of k 𝒜 (Algebra.SuperOpposite.grading 𝒜))
  have hdom : Module.finrank k (𝒜 ᵍ⊗[k] Algebra.SuperOpposite.grading 𝒜) =
      Module.finrank k A * Module.finrank k A := by
    rw [← (GradedTensorProduct.of k 𝒜 (Algebra.SuperOpposite.grading 𝒜)).finrank_eq,
      Module.finrank_tensorProduct, ← (Algebra.SuperOpposite.toSuperOpposite 𝒜).finrank_eq]
  have hcod : Module.finrank k (Module.End k A) = Module.finrank k A * Module.finrank k A :=
    Module.finrank_linearMap k k A A
  have hinj := toEnd_injective 𝒜 hA hAc
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (toEnd 𝒜).toLinearMap) (hdom.trans hcod.symm)).mp hinj⟩

end GradedTensorProduct
