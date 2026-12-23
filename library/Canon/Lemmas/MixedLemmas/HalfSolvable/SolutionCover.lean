/-
The infinite cyclic covering of a solution, with its orientation.
-/
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.MixedLemmas.HalfSolvable.OrientedCover

/-!
# The infinite cyclic covering of a solution

The solutions of any level of the zero surgery on a knot have an infinite cyclic covering, which is
oriented.

## Main results

* `MixedLemmas.HalfSolvable.exists_covering_of_isSolution`
-/

open AlgebraicTopology CategoryTheory TopManifold

noncomputable section

namespace MixedLemmas.HalfSolvable

/-- **The infinite cyclic covering of a solution**, and orientations of the solution and of the
covering. -/
theorem exists_covering_of_isSolution {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    {m : ℕ} {i : C(M, W)}
    (l : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) ≃+ ℤ) (h : IsSolution m i) :
    Nonempty (Orientation (2 + 2) W) ∧ ∃ (E : Type) (_ : TopologicalSpace E) (p : C(E, W))
      (t : E ≃ₜ E), IsInfiniteCyclicCovering p t ∧ Nonempty (Orientation (2 + 2) E) := by
  obtain ⟨hspin, hconn, -, -, hbij⟩ := h.isH1Bordism
  obtain ⟨o⟩ : Nonempty (Orientation (2 + 2) W) := hspin.2.2.1
  exact ⟨⟨o⟩, exists_oriented_covering hspin.1 o ((AddEquiv.ofBijective
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom i)).hom.toAddMonoidHom hbij).symm.trans l)⟩

end MixedLemmas.HalfSolvable
