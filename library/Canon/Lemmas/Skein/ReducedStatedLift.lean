/-
Homomorphisms whose kernel is the ideal of bad arcs factor through the reduced stated skein
algebra, injectively.
-/
import Canon.Skein.ReducedStated
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Embedding the reduced stated skein algebra

Dividing the stated skein algebra by the two-sided ideal that the bad arcs generate gives the
reduced one.  So a homomorphism of algebras, defined on the opposite of the stated skein algebra,
whose zeros are exactly the elements of that ideal passes to the opposite of the quotient, and
the homomorphism it induces there is injective.

## Main results

* `Skein.ReducedStatedSkein.exists_algHom_op_injective_of_ker`: the factorisation and its
  injectivity.
-/

open scoped Manifold ContDiff
open Set MulOpposite

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (r : Rˣ)

/-- **A homomorphism whose kernel is the ideal of bad arcs embeds the reduced stated skein
algebra.**  Let `T` be a homomorphism of algebras from the opposite of the stated skein algebra
of an oriented surface to an algebra `B`, which vanishes exactly on the two-sided ideal generated
by the bad arcs.  Then `T` factors through the opposite of the reduced stated skein algebra, and
the induced homomorphism is injective. -/
theorem ReducedStatedSkein.exists_algHom_op_injective_of_ker {B : Type*} [Ring B] [Algebra R B]
    (T : (StatedSkein o R r)ᵐᵒᵖ →ₐ[R] B)
    (hker : ∀ x : StatedSkein o R r, T (op x) = 0 ↔ x ∈ StatedSkein.badArcIdeal o R r) :
    ∃ T' : (ReducedStatedSkein o R r)ᵐᵒᵖ →ₐ[R] B,
      (∀ x : StatedSkein o R r,
        T' (op (ReducedStatedSkein.ofStatedSkein o R r x)) = T (op x)) ∧
      Function.Injective T' := by
  set c := (TwoSidedIdeal.span (StatedSkein.badArcs o R r)).ringCon with hc
  set f : StatedSkein o R r →ₐ[R] Bᵐᵒᵖ := AlgHom.opComm.symm T with hf
  have hfx : ∀ x, f x = op (T (op x)) := fun x => rfl
  have hrel : ∀ x y : StatedSkein o R r, c x y ↔ f x = f y := by
    intro x y
    rw [hfx, hfx, op_inj, ← sub_eq_zero, ← map_sub, ← op_sub, hker]
    exact (TwoSidedIdeal.rel_iff _ x y)
  have H : c ≤ RingCon.ker f.toRingHom := fun x y h => (hrel x y).1 h
  refine ⟨AlgHom.opComm (c.liftₐ f H), fun x => ?_, ?_⟩
  · rfl
  · intro a b hab
    obtain ⟨a, rfl⟩ := op_surjective a
    obtain ⟨b, rfl⟩ := op_surjective b
    obtain ⟨x, rfl⟩ := c.mk'_surjective a
    obtain ⟨y, rfl⟩ := c.mk'_surjective b
    have hxy : f x = f y := by
      rw [hfx, hfx]
      exact congrArg op hab
    exact congrArg op ((RingCon.eq c).2 ((hrel x y).2 hxy))

end Skein
