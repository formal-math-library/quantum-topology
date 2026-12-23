import Canon.Other.Proofs.HigherCategory.Morita.Space

/-!
# Families of algebras in iterated bimodules

The cells of the space of composite algebras are families of algebras over the maps into a
multi-simplex: for binary indices iterated bimodules and, in the last direction, maps between
them. The composite ones are given by relative tensor products.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ}

/-- For `v = (k, [l])`, a family over `Δ^l` of algebras over the maps into `k`: a section which at
every vertex of `Δ^l` sends inert maps to equivalences.


-/
structure BimoduleFamily (G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (v : MultiSimplex (n + 1)) where
  /-- The section over the maps into the first `n` indices, with parameter in the last one. -/
  toSection : NerveSection (moritaProjection v ⦋0⦌) G
  /-- At every vertex inert maps go to equivalences. -/
  isAlgebra : ∀ i, (toSection.atVertex i 0).PreservesCocartesian (MultiSimplex.inert n)

namespace BimoduleFamily

variable {G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {v v' : MultiSimplex (n + 1)}

/-- A family is composite if at every vertex its values are the relative tensor products of its
values at the cellular maps.


-/
def IsRelativeTensorComposite (s : BimoduleFamily G v) : Prop :=
  ∀ i, IsCompositeAlgebra (s.toSection.atVertex i 0)

/-- The restriction along a map of the indices; along the maps onto end points it gives sources
and targets.


-/
def restrict (s : BimoduleFamily G v) (g : v' ⟶ v) : BimoduleFamily G v' where
  toSection := s.toSection.transport (𝟙 G) g (𝟙 _)
  isAlgebra i e _ he :=
    s.isAlgebra ((g (Fin.last n)).toOrderHom i)
      (e ⋙ (Over.map ((MultiSimplex.firstIndices n).map g)).op)
      (isStronglyCocartesian_forget_op _ _) he

/-- The family of algebras of a vertex of the space of composite algebras.

-/
def ofCell {J : Type} [SmallCategory J] {F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {j : J}
    (x : ((moritaSpace F).obj (j, op v)) _⦋0⦌) : BimoduleFamily (F.obj j) v :=
  ⟨x.1, fun i ↦ x.2.1 i 0⟩

end BimoduleFamily

end Canon
