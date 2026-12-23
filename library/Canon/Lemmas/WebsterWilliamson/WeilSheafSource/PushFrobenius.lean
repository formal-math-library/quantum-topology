import Canon.Lemmas.ComplementaryLemmas.EtaleFrobenius.Cartesian
import Canon.Lemmas.EtaleDuality.Basic

/-!
# The Frobenius morphism does not change étale sheaves

Let `X` be a scheme over a field with `q` elements. The Frobenius morphism of `X` raises functions
to the power `q`. For an étale scheme `U` over `X`, the base change of `U` along the Frobenius
morphism is `U`, by the Frobenius morphism of `U`. So the direct image of étale sheaves along the
Frobenius morphism is the identity (Beilinson, Bernstein and Deligne, *Faisceaux pervers*, 5.1.1).

## Main definitions

* `WebsterWilliamson.SmallSite.frobeniusBaseChangeIso p s`: the isomorphism for étale schemes.
* `WebsterWilliamson.SmallSite.pushFrobeniusOverIso p s R`: the isomorphism for étale sheaves.

## Main results

* `WebsterWilliamson.SmallSite.pushFrobeniusOverIso_inv_app`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry EtaleDuality ComplementaryLemmas.EtaleFrobenius

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

variable {k : Type} [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{0}}
  (s : X ⟶ Spec (.of k))

/-- The Frobenius morphism of an étale scheme over `X` identifies it with its base change along the
Frobenius morphism of `X`. -/
def frobeniusBaseChange (U : X.Etale) :
    U ≅ (Scheme.frobeniusOver p s).etaleBaseChange.obj U :=
  MorphismProperty.Over.isoMk (isPullback_frobeniusOver p U.hom s).isoPullback
    (isPullback_frobeniusOver p U.hom s).isoPullback_hom_snd

/-- The isomorphism with the base change is the Frobenius morphism of the étale scheme. -/
theorem frobeniusBaseChange_fst (U : X.Etale) :
    (frobeniusBaseChange p s U).hom.left ≫ pullback.fst _ _ =
      Scheme.frobeniusOver p (U.hom ≫ s) :=
  (isPullback_frobeniusOver p U.hom s).isoPullback_hom_fst

/-- The isomorphism with the base change is the only morphism with this projection. -/
theorem eq_frobeniusBaseChange {U : X.Etale}
    {a : U ⟶ (Scheme.frobeniusOver p s).etaleBaseChange.obj U}
    (ha : a.left ≫ pullback.fst _ _ = Scheme.frobeniusOver p (U.hom ≫ s)) :
    a = (frobeniusBaseChange p s U).hom :=
  MorphismProperty.Over.Hom.ext (pullback.hom_ext (ha.trans (frobeniusBaseChange_fst p s U).symm)
    ((MorphismProperty.Over.w a).trans
      (MorphismProperty.Over.w (frobeniusBaseChange p s U).hom).symm))

/-- Base change of étale schemes along the Frobenius morphism of `X` is the identity. -/
def frobeniusBaseChangeIso : 𝟭 _ ≅ (Scheme.frobeniusOver p s).etaleBaseChange :=
  NatIso.ofComponents (frobeniusBaseChange p s) fun {U V} g ↦ by
    refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
    · have h : U.hom ≫ s = g.left ≫ V.hom ≫ s := by
        rw [← Category.assoc, MorphismProperty.Over.w]
      have h₁ : (g ≫ (frobeniusBaseChange p s V).hom).left ≫ pullback.fst _ _ =
          g.left ≫ Scheme.frobeniusOver p (V.hom ≫ s) :=
        (Category.assoc _ _ _).trans (congrArg (g.left ≫ ·) (frobeniusBaseChange_fst p s V))
      refine h₁.trans ((frobeniusOver_comp p g.left (V.hom ≫ s)).symm.trans ?_)
      rw [← h, ← frobeniusBaseChange_fst]
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg ((frobeniusBaseChange p s U).hom.left ≫ ·) (pullback.lift_fst _ _ _).symm
    · exact (MorphismProperty.Over.w (g ≫ (frobeniusBaseChange p s V).hom)).trans
        (MorphismProperty.Over.w ((frobeniusBaseChange p s U).hom ≫
          (Scheme.frobeniusOver p s).etaleBaseChange.map g)).symm

variable (R : Type) [CommRing R]

/-- The direct image of étale sheaves along the Frobenius morphism is the identity. -/
def pushFrobeniusOverIso : 𝟭 _ ≅ EtaleSheaf.push R (Scheme.frobeniusOver p s) :=
  (Functor.sheafPushforwardContinuousId' (frobeniusBaseChangeIso p s).symm (ModuleCat.{0} R) _).symm

/-- The sections of the direct image over an étale scheme `U` are the sections over the base change
of `U`. They are restricted to `U` along the Frobenius morphism of `U`. -/
theorem pushFrobeniusOverIso_inv_app (M : EtaleSheaf R X) (U : X.Etale)
    (a : U ⟶ (Scheme.frobeniusOver p s).etaleBaseChange.obj U)
    (ha : a.left ≫ pullback.fst _ _ = Scheme.frobeniusOver p (U.hom ≫ s)) :
    ((pushFrobeniusOverIso p s R).inv.app M).hom.app (op U) = M.obj.map a.op := by
  rw [eq_frobeniusBaseChange p s ha]
  rfl

end WebsterWilliamson.SmallSite
