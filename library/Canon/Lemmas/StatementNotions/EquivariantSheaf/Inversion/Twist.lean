/-
Turning the torus round reverses twists.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistInverse
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Inversion.Basic

/-!
# Twists, cohomology and turning the torus round

The transport of the twist by `k` is the twist of the transport by `-k`.  Transport commutes with
cohomology and with the inclusion of modules in one degree, and it is an equivalence.

## Main results

* `StatementNotions.EquivariantSheaf.Inversion.derivedTwistIso`
* `StatementNotions.EquivariantSheaf.Inversion.transportTwistSingleIso`
* `StatementNotions.EquivariantSheaf.Inversion.homologyIso`
-/

open CategoryTheory CategoryTheory.Linear AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace StatementNotions.EquivariantSheaf.Inversion

variable {P : Type} [Preorder P] {X X' : GradedRingDiagram P} (e : Inversion X' X)

/-- Changing the sign of the weights twice does nothing. -/
def siteSymmIso : e.symm.site ⋙ e.site ≅ 𝟭 X.Site :=
  NatIso.ofComponents (fun A => eqToIso (congrArg (Site.mk A.pos) (neg_neg A.wt)))
    fun {A B} f => Site.comp_eqToHom_eq (neg_neg A.wt) (neg_neg B.wt) _ f
      ((e.app B.pos).apply_symm_apply f.1)

/-- Transport there and back. -/
def restrictionSymmIso : e.restriction ⋙ e.symm.restriction ≅ 𝟭 X.Modules :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _ ((Functor.associator _ _ M.obj).symm ≪≫
      Functor.isoWhiskerRight e.siteSymmIso M.obj ≪≫ Functor.leftUnitor _))
    fun {M N} α => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => by
      show α.hom.app _ ≫ 𝟙 _ ≫ N.obj.map (e.siteSymmIso.hom.app A) ≫ 𝟙 _ =
        (𝟙 _ ≫ M.obj.map (e.siteSymmIso.hom.app A) ≫ 𝟙 _) ≫ α.hom.app A
      simp [α.hom.naturality]))

/-- **Turning the torus round is an equivalence of the categories of modules.** -/
def restrictionEquivalence : X.Modules ≌ X'.Modules :=
  CategoryTheory.Equivalence.mk e.restriction e.symm.restriction e.restrictionSymmIso.symm
    e.symm.restrictionSymmIso

instance : e.restriction.IsEquivalence :=
  e.restrictionEquivalence.isEquivalence_functor

section Twist

variable {k k' : ℤ} (h : k + k' = 0)

/-- Lowering the weights by `k` after the change of sign or by `k' = -k` before it. -/
def siteShiftIso : e.site ⋙ Site.shiftWeight k ≅ Site.shiftWeight k' ⋙ e.site :=
  NatIso.ofComponents
    (fun A => eqToIso (congrArg (Site.mk A.pos) (show -A.wt - k = -(A.wt - k') by omega)))
    fun {A B} f => Site.comp_eqToHom_eq (show -A.wt - k = -(A.wt - k') by omega)
      (show -B.wt - k = -(B.wt - k') by omega) _ _
      ((Site.shiftWeight_map_val k (e.site.map f)).trans
        (congrArg (e.app B.pos) (Site.shiftWeight_map_val k' f).symm))

/-- Turning the torus round reverses the twists of modules. -/
def twistIso : X.twist k ⋙ e.restriction ≅ e.restriction ⋙ X'.twist k' :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _ (Functor.isoWhiskerRight (e.siteShiftIso h) M.obj))
    fun {_ _} α => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A =>
      (α.hom.naturality ((e.siteShiftIso h).hom.app A)).symm))

/-- **Turning the torus round reverses twists.** -/
def derivedTwistIso : X.derivedTwist k ⋙ e.transport ≅ e.transport ⋙ X'.derivedTwist k' :=
  (Functor.mapDerivedComp _ _).symm ≪≫ NatIso.mapDerived (e.twistIso h) ≪≫
    Functor.mapDerivedComp _ _

/-- **Transport of a twisted sheaf in one degree.** -/
def transportTwistSingleIso (n : ℤ) (M : X.Modules) :
    e.transport.obj ((X.derivedTwist k).obj ((DerivedCategory.singleFunctor X.Modules n).obj M)) ≅
      (X'.derivedTwist k').obj
        ((DerivedCategory.singleFunctor X'.Modules n).obj (e.restriction.obj M)) :=
  (e.derivedTwistIso h).app _ ≪≫
    (X'.derivedTwist k').mapIso ((e.restriction.mapDerivedCategorySingleFunctor n).app M)

end Twist

/-- **Transport commutes with cohomology.** -/
def homologyIso (i : ℤ) :
    e.transport ⋙ DerivedCategory.homologyFunctor X'.Modules i ≅
      DerivedCategory.homologyFunctor X.Modules i ⋙ e.restriction :=
  e.restriction.mapDerivedHomologyIso i

/-- The cohomology of a transported complex in one weight is that of the complex in the opposite
weight. -/
def homologyAtIso (i : ℤ) (K : DerivedCategory X.Modules) (A : X'.Site) :
    ((DerivedCategory.homologyFunctor X'.Modules i).obj (e.transport.obj K)).obj.obj A ≅
      ((DerivedCategory.homologyFunctor X.Modules i).obj K).obj.obj (⟨A.pos, -A.wt⟩ : X.Site) :=
  ((IsLinearCopresheaf ℂ X'.Site).ι ⋙ (evaluation _ _).obj A).mapIso ((e.homologyIso i).app K)

end StatementNotions.EquivariantSheaf.Inversion

end
