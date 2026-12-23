import Canon.Other.Proofs.HigherCategory.FactorizationHomology.LittleDiscs
import Canon.Other.Proofs.HigherCategory.Quasicategory.SymmetricMonoidal
import Canon.Other.Proofs.HigherCategory.Quasicategory.Section

/-!
# Algebras over the little discs operad

An algebra over the little `n`-discs operad in a symmetric monoidal quasicategory is a section of
the relative nerve over little discs which sends the edges over inert maps of pointed sets to
coCartesian edges.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

/-- A map of finite pointed sets is inert when every point other than the base point of the target
has exactly one preimage.

-/
def SegalGamma.IsInert {X Y : SegalGamma} (f : X ⟶ Y) : Prop :=
  ∀ j : Fin Y.card, ∃! i, f.toFun i = some j

/-- An algebra over the little `n`-discs operad in a symmetric monoidal quasicategory `S`, that
is an `E_n`-algebra in its little discs form: a section over the nerve of little discs which sends
every edge over an inert map of pointed sets to an edge that becomes an equivalence after pushing
forward.


-/
structure DiscAlgebra (n : ℕ) (S : SymmetricMonoidalQuasicategory.{u}) where
  /-- The underlying section. -/
  toSection : NerveSection (LittleDiscs.toGamma n) S.diagram
  /-- Inert maps go to coCartesian edges. -/
  inert : ∀ e : (LittleDiscs.nerve n).obj (op ⦋1⦌),
    SegalGamma.IsInert (NerveSection.chain (LittleDiscs.toGamma n) e).hom →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (toSection.app e))

end Canon
