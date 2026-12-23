/-
From subfactor planar algebras on shaded spaces to those on labelled tangles.
-/
import Canon.Lemmas.PlanarAlgebra.SubfactorLink.Presentation
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsDictionary

/-!
# The two forms of a subfactor planar algebra

A subfactor planar algebra given by the operations of shaded tangles on spaces `P (s, n)` gives a
subfactor planar algebra presented on labelled tangles: the spaces `P (+, n)` are the levels,
with the product, the unit, the adjoint, the inclusion and the trace they have, and they serve as
the labels of their own elements.

## Main results

* `PlanarEmbedding.exists_presentation_of_isSubfactor`: the presentation of the spaces
  `P (+, n)`.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar
open PlanarAlgebraB (TangleB Presentation)

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ}

/-- **A subfactor planar algebra on shaded spaces gives one on labelled tangles.**  Its levels
are the spaces `P (+, n)` with their product, unit and adjoint, a box labelled by an element is
that element, adding a string is the inclusion, the loop parameter is `δ` and the closures give
the trace. -/
theorem exists_presentation_of_isSubfactor (h : IsSubfactor O δ) :
    ∃ (Q : ℕ → Type u) (_ : ∀ n, Ring (Q n)) (_ : ∀ n, StarRing (Q n))
      (_ : ∀ n, Algebra ℂ (Q n)) (_ : ∀ n, StarModule ℂ (Q n))
      (incl : ∀ n, Q n →ₐ[ℂ] Q (n + 1)) (e : ∀ n, P (false, n) ≃ₗ[ℂ] Q n)
      (Φ : Presentation ℂ Q Q incl),
      Φ.IsSubfactorPlanarAlgebra ∧ (∀ s, Φ.loopParameter s = δ) ∧
      (∀ n, e n (O.unit false n) = 1) ∧
      (∀ n a b, e n (O.mul a b) = e n a * e n b) ∧
      (∀ n a, e n (O.star a) = star (e n a)) ∧
      (∀ n a, e (n + 1) (O.incl a) = incl n (e n a)) ∧
      (∀ n a, Φ.toFun n (MonoidAlgebra.of ℂ _ (TangleB.box (e n a))) = e n a) ∧
      ∀ n a, Φ.partitionFunction false
        (MonoidAlgebra.of ℂ _ (TangleB.closure n (TangleB.box (e n a)))) = O.rightTrace a := by
  refine ⟨(subfactorCalculus h).EndBox, inferInstance, inferInstance, inferInstance,
    inferInstance, (subfactorCalculus h).stringHom, boxEquiv h,
    (subfactorCalculus h).presentation,
    (subfactorCalculus h).presentation_isSubfactorPlanarAlgebra,
    (subfactorCalculus h).presentation_loopParameter, boxEquiv_unit h,
    fun _ => boxEquiv_mul h, fun _ => boxEquiv_star h,
    fun n a => SubfactorCalculus.EndBox.ext (towerSingle_incl h a), fun n a => ?_, fun n a => ?_⟩
  · rw [(subfactorCalculus h).presentation_of, (subfactorCalculus h).valHom_box]
  · rw [trace_eq_closure h a, (subfactorCalculus h).partitionFunction_eq,
      (subfactorCalculus h).netValue_of, (subfactorCalculus h).netHom_apply,
      (subfactorCalculus h).tangleVal_closure (subfactorCalculus h).label_mem,
      (subfactorCalculus h).tangleVal_box (subfactorCalculus h).label_mem]
    rfl

end PlanarEmbedding

end
