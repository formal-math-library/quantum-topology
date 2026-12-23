/-
Giroux's correspondence between contact structures and open books.
-/
import Canon.Manifold3.OpenBook

/-!
# Statements on open books and contact structures

* `Manifold3.exists_openBook_and_stabilisations_isotopic`: every contact structure is supported by
  an open book, unique up to isotopy and positive stabilisation.
-/

open scoped Manifold ContDiff

universe u

namespace Manifold3

/-- Giroux's theorem on a closed oriented three-manifold: every positive cooriented contact
structure is supported by an open book, and open books that support isotopic structures become
isotopic after finitely many positive stabilisations of each.

Catalogue: qt-thm-w-step-giroux-torsion-free-open-books
Convention: the manifold is not empty, as the empty one has a contact structure and no open book with a binding; it need not be connected. -/
theorem exists_openBook_and_stabilisations_isotopic
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    (∀ α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, IsContactForm o α →
      ∃ B : OpenBook o, IsSupportingOpenBook o α B.binding B.proj) ∧
    ∀ (α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (B B' : OpenBook o),
      IsSupportingOpenBook o α B.binding B.proj → IsSupportingOpenBook o α' B'.binding B'.proj →
      IsContactIsotopic o α α' →
        ∃ C C' : OpenBook o, Relation.ReflTransGen OpenBook.IsPositiveStabilisation B C ∧
          Relation.ReflTransGen OpenBook.IsPositiveStabilisation B' C' ∧ C.IsIsotopic C' :=
  sorry

end Manifold3
