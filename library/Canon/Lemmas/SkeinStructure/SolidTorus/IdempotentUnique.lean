/-
Uniqueness of the closed idempotents in the skein of the solid torus.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.SkeinStructure.Interface.IdempotentClosure

/-!
# The closed idempotents are unique

When closing words factors through a linear map on the Hecke algebra, the closed idempotent `Q_μ`
does not depend on the combination of words chosen for `e_μ`, nor on the scalar `α`, which is
determined by `e_μ` unless this element, and with it `Q_μ`, is zero.

## Main results

* `SkeinStructure.isIdempotentClosure_unique`: two closed idempotents of one diagram are equal.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.FramedAnnulus

variable {K : Type*} [Field K] {v s : Kˣ} {μ : YoungDiagram}

/-- Two closed idempotents of the same diagram are equal, given the closure map of the Hecke
algebra on as many strands as the diagram has cells. -/
theorem isIdempotentClosure_unique
    (τ : SkeinAlgebra K (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹) μ.cells.card →ₗ[K]
      AnnulusAlgebra v s)
    (hτ : ∀ w : List (Fin (μ.cells.card - 1) × Bool),
      τ (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk _ (FreeGroup.mk w))) = closure _ _ _ w)
    {Q Q' : AnnulusAlgebra v s} (hQ : IsIdempotentClosure v s μ Q)
    (hQ' : IsIdempotentClosure v s μ Q') : Q = Q' := by
  obtain ⟨α, hα, hsq, h⟩ := exists_smul_eq_apply_of_isIdempotentClosure τ hτ hQ
  obtain ⟨β, hβ, hsq', h'⟩ := exists_smul_eq_apply_of_isIdempotentClosure τ hτ hQ'
  refine smul_right_injective _ hα ?_
  show α • Q = α • Q'
  rcases smul_eq_zero.1 (show (α - β) • aistonMortonElement (1 : Kˣ) s μ = 0 by
    rw [sub_smul, sub_eq_zero, ← hsq, hsq']) with hαβ | he
  · rw [h, sub_eq_zero.1 hαβ, h']
  · rw [he, map_zero, smul_eq_zero] at h'
    rw [h, he, map_zero, h'.resolve_left hβ, smul_zero]

end SkeinStructure
