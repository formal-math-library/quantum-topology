import Canon.Lemmas.CategoryTheory.Abelian.ExtEquiv
import Canon.Lemmas.CategoryTheory.Abelian.FiniteExtFunctors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.EnoughPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.InducedSheaves
import Canon.Lemmas.WeightDuality.SiteComparison
import Canon.Lemmas.WeightDuality.TerminalRestriction

/-!
# Extensions of sheaves on a quotient stack and on small étale sites

Let `K` be a sheaf on a quotient stack that is compatible with inverse images. The extensions of its
restriction to an affine scheme `p`, extended by zero, are extensions on the small étale site of
`p`.

## Main definitions

* `WebsterWilliamson.smallRestriction R p`: the restriction of sheaves to affine étale schemes.

## Main results

* `WebsterWilliamson.IsCartesian.finite_ext`
-/

universe w w'

open CategoryTheory Limits AlgebraicGeometry Abelian WeightDuality

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] (R : Type) [CommRing R] (p : LisseEtale S F)

instance : (smallToLisse p).IsContinuous (Scheme.AffineEtale.topology p.spectrum)
    (lisseEtaleTopology S F) :=
  Functor.isContinuous_comp _ _ _ ((lisseEtaleTopology S F).over p) _

instance : (smallToLisse p).IsCocontinuous (Scheme.AffineEtale.topology p.spectrum)
    (lisseEtaleTopology S F) :=
  isCocontinuous_comp (ofSmall p) (Over.forget p) _ (K := (lisseEtaleTopology S F).over p)

/-- The restriction of sheaves on a quotient stack to the affine étale schemes over `p`. -/
abbrev smallRestriction : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤
    Sheaf (Scheme.AffineEtale.topology p.spectrum) (ModuleCat.{0} R) :=
  siteRestriction _ _ (smallToLisse p) R

/-- The extension by zero of sheaves on the small étale site of `p`. -/
abbrev smallExtension : Sheaf (Scheme.AffineEtale.topology p.spectrum) (ModuleCat.{0} R) ⥤
    Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  (smallToLisse p).sheafPullback _ _ _

/-- The restriction to `p` of a sheaf that is compatible with inverse images, extended by zero,
comes from the small étale site of `p`. -/
theorem IsCartesian.exists_iso {R : Type} [CommRing R]
    {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hK : IsCartesian S F R K) :
    Nonempty ((smallExtension R p).obj ((smallRestriction R p).obj K) ≅
      ((extendedRestriction (lisseEtaleTopology S F) R).obj p).obj K) := by
  obtain ⟨c, ⟨e⟩⟩ := exists_iso_ofSmall (Y := Over.mk (𝟙 p)) .id
  have := isIso_fromRestriction (J := Scheme.AffineEtale.topology p.spectrum) (R := R)
    ((Over.mkIdTerminal.ofIso e).isTerminalOfObj (ofSmall p) c)
  have h := (hK.isInducedOver c).isIso ((smallToLisse p).sheafAdjunctionContinuous
    (ModuleCat.{0} R) (Scheme.AffineEtale.topology p.spectrum) (lisseEtaleTopology S F))
  exact ⟨(smallExtension R p).mapIso ((asIso (fromRestriction _ R c)).symm.app _) ≪≫
    @asIso _ _ _ _ _ h ≪≫ ((extendedRestriction (lisseEtaleTopology S F) R).mapIso
      ((Over.forget p).mapIso e.symm)).app K⟩

variable [IsAlgClosure k F]

instance : PreservesFiniteLimits (smallExtension R p) :=
  preservesFiniteLimits_sheafPullback (ofSmall p) coverPreserving_ofSmall
    (isConservativeFamilyOfPoints_toPoint S F)

variable {R p}

/-- A sheaf that is compatible with inverse images has, over `p`, only finitely many extensions, if
it has on the small étale site of `p`. -/
theorem IsCartesian.finite_ext
    [HasExt.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))]
    [HasExt.{w'} (Sheaf p.spectrum.smallEtaleTopology (ModuleCat.{0} R))]
    {K L : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hK : IsCartesian S F R K) {n : ℕ}
    (h : Finite (Abelian.Ext
      ((Scheme.AffineEtale.sheafEquiv p.spectrum _).functor.obj ((smallRestriction R p).obj K))
      ((Scheme.AffineEtale.sheafEquiv p.spectrum _).functor.obj ((smallRestriction R p).obj L))
        n)) :
    Finite (Abelian.Ext (((extendedRestriction (lisseEtaleTopology S F) R).obj p).obj K) L n) := by
  have adj := (smallToLisse p).sheafAdjunctionContinuous (ModuleCat.{0} R)
    (Scheme.AffineEtale.topology p.spectrum) (lisseEtaleTopology S F)
  have := adj.left_adjoint_additive
  have := adj.leftAdjoint_preservesColimits
  let E := Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)
  have : E.symm.functor.Additive := ⟨rfl⟩
  have : E.inverse.Additive := this
  have : E.functor.Additive := E.symm.inverse_additive
  have adj' : E.inverse ⋙ smallExtension R p ⊣ smallRestriction R p ⋙ E.functor :=
    E.symm.toAdjunction.comp adj
  obtain ⟨e⟩ := hK.exists_iso p
  refine finite_ext_of_iso ((smallExtension R p).mapIso (E.unitIso.symm.app _) ≪≫ e) ?_
  exact @Finite.of_equiv _ _ h (Classical.choice (adj'.nonempty_extEquiv _ L n)).symm

end WebsterWilliamson
