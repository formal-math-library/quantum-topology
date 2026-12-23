import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.InducedSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSheaves
import Canon.Lemmas.WeightDuality.SiteComparison

/-!
# Weil sheaves on small étale sites

A Weil sheaf on a quotient stack has a restriction to the small étale site of every affine scheme
that is smooth over the stack, for every level.

## Main definitions

* `WeightDuality.smallCharts p m`: the étale schemes over `p`, as charts of level `m`.
* `WeightDuality.toSmall p m R`: the restriction of Weil sheaves to the small étale site of `p`.
-/

open CategoryTheory AlgebraicGeometry WebsterWilliamson QuotientStack LisseEtale

noncomputable section

namespace WeightDuality

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

instance (p : LisseEtale S F) : (smallToLisse p).IsContinuous
    (Scheme.AffineEtale.topology p.spectrum) (lisseEtaleTopology S F) :=
  Functor.isContinuous_comp _ _ _ ((lisseEtaleTopology S F).over p) _

instance (p : LisseEtale S F) : (smallToLisse p).IsCocontinuous
    (Scheme.AffineEtale.topology p.spectrum) (lisseEtaleTopology S F) :=
  isCocontinuous_comp _ _ _ ((lisseEtaleTopology S F).over p)

/-- The étale schemes over `p`, as charts of level `m`. -/
abbrev smallCharts (p : LisseEtale S F) (m : ℕ) : p.spectrum.AffineEtale ⥤ Chart S F :=
  smallToLisse p ⋙ charts S F m

instance (p : LisseEtale S F) (m : ℕ) : (smallCharts p m).IsContinuous
    (Scheme.AffineEtale.topology p.spectrum) (etaleTopology S F) :=
  Functor.isContinuous_comp _ _ _ (lisseEtaleTopology S F) _

instance (p : LisseEtale S F) (m : ℕ) : (smallCharts p m).IsCocontinuous
    (Scheme.AffineEtale.topology p.spectrum) (etaleTopology S F) :=
  isCocontinuous_comp _ _ _ (lisseEtaleTopology S F)

variable (p : LisseEtale S F) (m : ℕ) (R : Type) [CommRing R]

/-- The restriction of Weil sheaves to the small étale site of a scheme over the stack. -/
def toSmall : Charts.WeilSheaf S F R ⥤ EtaleDuality.EtaleSheaf R p.spectrum :=
  siteRestriction (Scheme.AffineEtale.topology p.spectrum) (etaleTopology S F) (smallCharts p m) R ⋙
    (Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)).functor

end WeightDuality
