import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BraidAtlas
import Canon.StatementNotions.WebsterWilliamson.AlgebraicQuotient

/-!
# Quotients of affine varieties

## Main results

* `WebsterWilliamson.QuotientStack.IsAlgebraic.of_corepresentableBy`: the quotient of an affine
  variety by an affine algebraic group is algebraic.
* `WebsterWilliamson.braidStack.isAlgebraic`: the quotient stack of a closed braid is algebraic.
-/

open AlgebraicGeometry CategoryTheory Opposite

namespace WebsterWilliamson

variable {k : Type} [Field k]

/-- The quotient of an affine variety by an affine algebraic group is algebraic. -/
theorem QuotientStack.IsAlgebraic.of_corepresentableBy {S : QuotientStack k}
    {H A : CommAlgCat.{0} k} [Algebra.Smooth k H] [Algebra.FiniteType k A]
    (hH : (S.group ⋙ forget GrpCat).CorepresentableBy H) (hA : S.space.CorepresentableBy A) :
    IsAlgebraic S where
  exists_group := ⟨_, isAffine_algSpec H, smooth_algSpec H, ⟨isoAlgSpec hH⟩⟩
  exists_space := ⟨_, locallyOfFiniteType_algSpec A, quasiCompact_algSpec A, isSeparated_algSpec A,
    ⟨isoAlgSpec hA⟩⟩

instance braidStack.isAlgebraic {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (braidStack w k).IsAlgebraic := by
  obtain ⟨h⟩ := nonempty_corepresentableBy_splitTorus (k := k) (Fin (w.length + 1) × Fin n)
  exact .of_corepresentableBy h (A := .of k (CoordinateRing w k))
    (corepresentableByOfExistsUnique (universalPoint w k) fun B y ↦
      let ⟨f, hf, hf'⟩ := existsUnique_mapPoint (B := B) y
      ⟨CommAlgCat.ofHom f, hf, fun g hg ↦ CommAlgCat.hom_ext (hf' g.hom hg)⟩)

end WebsterWilliamson
