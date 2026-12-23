import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternJoinShadow
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.Append
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Acting on the value of a family of discs puts the marked disc beside it

The shadow of the marked disc and a pushed family is homotopic to the shadow of the family with
the marked point appended. So an object acting from the right on the value of a family of discs
is the value of that family pushed with the marked disc, labelled by the object, naturally in the
object, the labels and the isotopies.

## Main definitions

* `Canon.whiskerSquareIso`: moving a comparison along an isomorphism of functors before it.
* `Canon.GluingPattern.joinShadowIso`: the deformation on fundamental groupoids.
* `Canon.GluingPattern.joinValueIso`: the identification.

## Main results

* `Canon.GluingPattern.joinValueIso_app`: at a family, the appending followed by the deformation.
-/

open CategoryTheory MonoidalCategory Function Set Topology

noncomputable section

namespace Canon

universe v u

/-- An isomorphism, natural in an object, of actions on the values of two functors, moved along an
isomorphism of functors before them. -/
def whiskerSquareIso {A₀ B₀ B₁ D D₀ D₁ G G₀ G₁ G₂ : Type*} [Category A₀] [Category B₀]
    [Category B₁] [Category D] [Category D₀] [Category D₁] [Category G] [Category G₀] [Category G₁]
    [Category G₂] (Q₀ : A₀ ⥤ B₀) (R₀ : B₀ ⥤ D₀ ⥤ D) (Q₁ : A₀ ⥤ B₁) (R₁ : B₁ ⥤ D₁ ⥤ D)
    {V : G₀ ⥤ D₀} {W : G₁ ⥤ D₁} {U : G₀ ⥤ G₁} {S : G ⥤ G₀} {T : G ⥤ G₂} {K : G₂ ⥤ G₁}
    (β : Q₀ ⋙ R₀ ⋙ (Functor.whiskeringLeft _ _ _).obj V ≅
      Q₁ ⋙ R₁ ⋙ (Functor.whiskeringLeft _ _ _).obj (U ⋙ W))
    (θ : T ⋙ K ≅ S ⋙ U) :
    Q₀ ⋙ R₀ ⋙ (Functor.whiskeringLeft _ _ _).obj (S ⋙ V) ≅
      Q₁ ⋙ R₁ ⋙ (Functor.whiskeringLeft _ _ _).obj (T ⋙ (K ⋙ W)) :=
  NatIso.ofComponents (fun c =>
    Functor.isoWhiskerLeft S (β.app c) ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight θ.symm W) (R₁.obj (Q₁.obj c)))
    fun {c d} g => by
      ext x
      have h := congr_app (β.hom.naturality g) (S.obj x)
      simp only [Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_map,
        Functor.whiskeringLeft_obj_obj, NatTrans.comp_app, Functor.whiskerLeft_app] at h
      simp
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

namespace GluingPattern

open ListedMove

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n : ℕ} (P : GluingPattern n) (r : ℕ)

/-- The deformation of the shadow of a marked and pushed family into the appended shadow, as an
isomorphism of functors on fundamental groupoids. -/
def joinShadowIso :
    FundamentalGroupoid.map (P.markedPush.join r) ⋙ FundamentalGroupoid.map (P.shadow (r + 1)) ≅
      FundamentalGroupoid.map (P.shadow r) ⋙ FundamentalGroupoid.map (P.appendLast r) :=
  eqToIso (FundamentalGroupoid.map_comp (P.shadow (r + 1)) (P.markedPush.join r)).symm ≪≫
    asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso (P.joinShadow r)) ≪≫
    eqToIso (FundamentalGroupoid.map_comp (P.appendLast r) (P.shadow r))

theorem joinShadowIso_app (e : DiscEmbeddings P.orientation r) :
    (P.joinShadowIso r).hom.app ⟨e⟩ = Path.Homotopic.Quotient.mk ((P.joinShadow r).evalAt e) := by
  simp only [joinShadowIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app, asIso_hom]
  exact (Category.id_comp _).trans (Category.comp_id _)

variable {P} (J : Fin n → (freeModule a ≅ freeModule a)) (hJ : P.JumpsExchange J)

/-- An object acting from the right on the values of families of discs, as the values of the
families pushed with the marked disc, labelled by it. -/
def joinValueIso :
    moduleRightAction a ⋙ Functor.whiskeringRight (Fin r → A) _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (FundamentalGroupoid.map (P.shadow r) ⋙ patternValue J hJ r) ≅
      DiscTuple.prepend A r ⋙ Functor.whiskeringLeft _ _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (FundamentalGroupoid.map (P.markedPush.join r) ⋙
            (FundamentalGroupoid.map (P.shadow (r + 1)) ⋙ patternValue J hJ (r + 1))) :=
  whiskerSquareIso _ _ _ _ (appendValueIso r J hJ) (P.joinShadowIso r)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] in
/-- At one family, for any comparison `β` of functors on families in place of the appending. -/
theorem joinValueIso_app_of {B : Type*} [Category B] (Q : A ⥤ B ⥤ B)
    {V : FundamentalGroupoid (P.PointFamily r) ⥤ (Fin r → A) ⥤ B}
    (W : FundamentalGroupoid (P.PointFamily (r + 1)) ⥤ (Fin (r + 1) → A) ⥤ B)
    (β : Q ⋙ Functor.whiskeringRight (Fin r → A) _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj V ≅
      DiscTuple.prepend A r ⋙ Functor.whiskeringLeft _ _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj (FundamentalGroupoid.map (P.appendLast r) ⋙ W))
    (e : DiscEmbeddings P.orientation r) (c : A) (X : Fin r → A) {f}
    (hf : (((β.app c).hom.app ((FundamentalGroupoid.map (P.shadow r)).obj ⟨e⟩)).app X) = f) :
    ((((whiskerSquareIso _ _ _ _ β (P.joinShadowIso r)).app c).app ⟨e⟩).app X).hom =
      f ≫ (W.map ((P.joinShadowIso r).inv.app ⟨e⟩)).app (Fin.cons c X) := by
  subst hf
  rfl

/-- At one family: appending, then the deformation backwards. -/
theorem joinValueIso_app (e : DiscEmbeddings P.orientation r) (c : A) (X : Fin r → A) :
    ((((joinValueIso r J hJ).app c).app ⟨e⟩).app X).hom =
      (appendObjIso a (P.keyList_key_appendLast (P.shadow r e)) c X).hom ≫
        ((patternValue J hJ (r + 1)).map ((P.joinShadowIso r).inv.app ⟨e⟩)).app (Fin.cons c X) := by
  rw [joinValueIso]
  exact joinValueIso_app_of r (moduleRightAction a) (patternValue J hJ (r + 1))
    (appendValueIso r J hJ) e c X rfl

end GluingPattern

end Canon

end
