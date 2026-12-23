import Canon.Lemmas.WeightDuality.SmallComparison

/-!
# Inverse images of Weil sheaves on small étale sites

For a morphism `p ⟶ q` of affine schemes over a quotient stack and a Weil sheaf on the stack, there
is a map from the inverse image of the sheaf on `q` to the sheaf on `p`. It is an isomorphism, if
the sheaf is compatible with inverse images.

## Main definitions

* `WeightDuality.lissePull f R`: the map for sheaves on the lisse-étale site.
* `WeightDuality.toSmallPull f R m`: the map for the sheaves of level `m` of Weil sheaves.

## Main results

* `WeightDuality.isIso_toSmallPull_app`
* `WeightDuality.isInverseImageOnSections_of_isIso_toSmallPull`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry WebsterWilliamson QuotientStack EtaleDuality

noncomputable section

namespace WeightDuality

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p q : LisseEtale S F} (f : p ⟶ q) (R : Type) [CommRing R]

variable (p) in
/-- The restriction of sheaves on the lisse-étale site to the small étale site of a scheme. -/
abbrev lisseToSmall : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤ EtaleSheaf R p.spectrum :=
  siteRestriction _ _ (smallToLisse p) R ⋙ (Scheme.AffineEtale.sheafEquiv _ _).functor

/-- The maps to the direct images are natural. -/
theorem smallPushHom_naturality {K K' : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (φ : K ⟶ K') : (lisseToSmall q R).map φ ≫ smallPushHom f K' =
      smallPushHom f K ≫ (EtaleSheaf.push R (schemeMap f)).map ((lisseToSmall p R).map φ) := by
  let := f.algHom.toRingHom.toAlgebra
  exact affinePushHom_naturality (A := q.ring) (C := p.ring)
    ((siteRestriction _ _ (smallToLisse q) R).map φ)
    ((siteRestriction _ _ (smallToLisse p) R).map φ)
    (NatTrans.ext (funext fun d ↦ (φ.hom.naturality ((smallProj f).app d.unop).op).symm))

/-- The map from the inverse image of the restriction of a sheaf to `q` to its restriction to
`p`. -/
def lissePull : lisseToSmall q R ⋙ EtaleSheaf.pull R (schemeMap f) ⟶ lisseToSmall p R where
  app K := ((EtaleSheaf.pullPushAdj R (schemeMap f)).homEquiv ((lisseToSmall q R).obj K)
    ((lisseToSmall p R).obj K)).symm (smallPushHom f K)
  naturality _ _ φ :=
    ((EtaleSheaf.pullPushAdj R (schemeMap f)).homEquiv_naturality_left_symm _ _).symm.trans
      ((congrArg _ (smallPushHom_naturality f R φ)).trans
        ((EtaleSheaf.pullPushAdj R (schemeMap f)).homEquiv_naturality_right_symm _ _))

variable (p) in
/-- The restriction of a Weil sheaf to a small étale site only depends on its level `m`. -/
def toSmallIso (m : ℕ) : toSmall p m R ≅
    siteRestriction _ _ (LisseEtale.charts S F m) R ⋙ lisseToSmall p R :=
  Functor.isoWhiskerRight (Functor.sheafPushforwardContinuousComp (smallToLisse p)
    (LisseEtale.charts S F m) (ModuleCat.{0} R) _ _ _).symm _ ≪≫ Functor.associator _ _ _

/-- The map from the inverse image of the restriction of a Weil sheaf to `q` to its restriction to
`p`. -/
def toSmallPull (m : ℕ) : toSmall q m R ⋙ EtaleSheaf.pull R (schemeMap f) ⟶ toSmall p m R :=
  Functor.whiskerRight (toSmallIso q R m).hom _ ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (siteRestriction _ _ (LisseEtale.charts S F m) R) (lissePull f R) ≫
      (toSmallIso p R m).inv

variable {f R}

/-- The map for a Weil sheaf is an isomorphism, if it is one for the sheaf of level `m`. -/
theorem isIso_toSmallPull_app_iff {W : Charts.WeilSheaf S F R} {m : ℕ} :
    IsIso ((toSmallPull f R m).app W) ↔ IsIso ((lissePull f R).app (levelSheaf W m)) := by
  let a := (EtaleSheaf.pull R (schemeMap f)).mapIso ((toSmallIso q R m).app W)
  let b := (toSmallIso p R m).app W
  let c := (lissePull f R).app (levelSheaf W m)
  let i := 𝟙 ((EtaleSheaf.pull R (schemeMap f)).obj ((lisseToSmall q R).obj (levelSheaf W m)))
  exact (isIso_comp_left_iff a.hom (i ≫ c ≫ b.inv)).trans ((isIso_comp_left_iff i
    (c ≫ b.inv)).trans (@isIso_comp_right_iff _ _ _ _ _ c b.inv b.isIso_inv))

/-- For a Weil sheaf that is compatible with inverse images, the restriction to `p` is the inverse
image of that to `q`. -/
theorem isIso_toSmallPull_app {W : Charts.WeilSheaf S F R} {m : ℕ}
    (hW : IsCartesian S F R (levelSheaf W m)) : IsIso ((toSmallPull f R m).app W) :=
  isIso_toSmallPull_app_iff.2 (isIso_smallPushHom hW)

/-- If the restriction of a Weil sheaf to `p` is the inverse image of that to `q`, then the sections
on `p` and `q` are compatible with the inverse image along `p ⟶ q`. -/
theorem isInverseImageOnSections_of_isIso_toSmallPull {W : Charts.WeilSheaf S F R} {m : ℕ}
    (h : IsIso ((toSmallPull f R m).app W)) : Weil.IsInverseImageOnSections (levelSheaf W m) f :=
  isInverseImageOnSections_of_isIso (isIso_toSmallPull_app_iff.1 h)

end WeightDuality
