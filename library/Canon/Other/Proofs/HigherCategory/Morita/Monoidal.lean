import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.HigherCategory.SegalSpace.KTuplyMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.OuterInner
import Canon.Other.Proofs.HigherCategory.SegalSpace.UnderlyingNFold

/-!
# Monoidal structures on higher Morita categories

An `E_{m+n}`-monoidal quasicategory is an `E_m`-monoid in `E_n`-monoidal quasicategories. Forming
composite algebras at each of its values and completing gives the `E_m`-monoidal higher Morita
category.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

namespace EnMonoidalQuasicategory

variable {m n : ℕ}

/-- An `E_{m+n}`-monoidal quasicategory as a diagram on `(Δ^op)^m` of diagrams on `(Δ^op)^n`: its
value at `a` is the diagram `k ↦ C(a, k)`, so at `([1], …, [1])` an `E_n`-monoidal quasicategory
and in general its powers.


-/
def outerDiagram (C : EnMonoidalQuasicategory.{u} (m + n)) :
    (MultiSimplex m)ᵒᵖ ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} :=
  Functor.curry.obj ((prodOpEquiv (MultiSimplex m)).inverse ⋙
    (MultiSimplex.joinIndex m n).op ⋙ C.diagram)

end EnMonoidalQuasicategory

/-- `ι` exhibits, at each choice of the first `k` indices, its source as the underlying `n`-fold
Segal space of its target.


-/
def MultiSimplicialSpace.IsInnerUnderlyingNFold {k n : ℕ}
    {U X : MultiSimplicialSpace.{u} (k + n)} (ι : U ⟶ X) : Prop :=
  ∀ a : MultiSimplex k, MultiSimplicialSpace.IsUnderlyingNFold
    (Functor.whiskerLeft (MultiSimplex.innerIncl a).op ι : U.innerPart a ⟶ X.innerPart a)

end Canon
