/-
The reduced skein algebra of a connected surface without boundary.
-/
import Canon.Lemmas.Skein.ClosedDomain.OreFactor
import Canon.Lemmas.Skein.MarkedEmpty
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Skein.ReducedSkein

/-!
# The reduced skein algebra of a closed surface

A marked surface without boundary has no marked points, so its reduced skein algebra is the
opposite of the skein algebra of the surface, and for a connected compact surface this is an Ore
factor.

## Main statements

* `Skein.ReducedSkeinAlgebra.nonempty_algEquiv_op_skeinAlgebra`.
* `Skein.ReducedSkeinAlgebra.isOreFactor_of_boundary_eq_empty`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

universe u

namespace Skein

namespace ReducedSkeinAlgebra

/-- Without marked points the reduced skein algebra is the opposite of the skein algebra. -/
theorem nonempty_algEquiv_op_skeinAlgebra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) :
    Nonempty (ReducedSkeinAlgebra o (∅ : Set F) R A ≃ₐ[R] (SkeinAlgebra o R A)ᵐᵒᵖ) := by
  obtain ⟨e, he, hmul⟩ := exists_linearEquiv_skeinModule o R A
  have hbot : boundaryParallelIdeal o (∅ : Set F) R A = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => by
      have hx' : x ∈ boundaryParallelSubmodule o (∅ : Set F) R A := hx
      rw [boundaryParallelSubmodule_empty] at hx'
      exact (Submodule.mem_bot R).1 hx'
  let e' : MarkedSkeinModule o (∅ : Set F) R A ≃ₐ[R] (SkeinAlgebra o R A)ᵐᵒᵖ :=
    AlgEquiv.ofLinearEquiv (e.trans (MulOpposite.opLinearEquiv R))
      (congrArg MulOpposite.op (he (MarkedLink.empty I ∅) ∅ rfl))
      fun x y => congrArg MulOpposite.op (hmul x y)
  exact ⟨((Ideal.quotientEquivAlgOfEq R hbot).trans (AlgEquiv.quotientBot R _)).trans e'⟩

/-- The reduced skein algebra of a connected compact surface without boundary is an Ore
factor. -/
theorem isOreFactor_of_boundary_eq_empty {F : Type*} [TopologicalSpace F] [T2Space F]
    [CompactSpace F] [ConnectedSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (o : Manifold.Orientation (𝓡∂ 2) F) {B : Set F}
    (hF : (𝓡∂ 2).boundary F = ∅) (hB : B ⊆ (𝓡∂ 2).boundary F) {R K : Type u} [CommRing R]
    [Field K] [IsAlgClosed K] [Algebra R K] (A : Rˣ) :
    Algebra.IsOreFactor R K (ReducedSkeinAlgebra o B R A) := by
  obtain rfl : B = ∅ := subset_empty_iff.1 (hF ▸ hB)
  obtain ⟨y⟩ := (inferInstance : Nonempty F)
  obtain ⟨g, hg⟩ := Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty o hF y
  have hy : connectedComponent y = univ := PreconnectedSpace.connectedComponent_eq_univ y
  obtain ⟨e⟩ := nonempty_algEquiv_op_skeinAlgebra o R A
  exact ((SkeinAlgebra.isOreFactor_of_isOfType o
    (hg.of_homeomorph ((Homeomorph.setCongr hy).trans (Homeomorph.Set.univ F))) A).op).of_algEquiv
      e.symm

end ReducedSkeinAlgebra

end Skein
