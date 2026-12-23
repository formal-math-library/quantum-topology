import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphFactorSmooth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Pullback

/-!
# Inverse images of external products, naturally in both factors

The inverse image of `M ⊠ N` along a product of maps is the external product of the inverse
images, naturally in the pair `(M, N)`.

## Main results

* `LanglandsSatake.nonempty_tensorModules_pullback_iso`
* `LanglandsSatake.nonempty_externalProduct_prodMap_iso`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry Opposite

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images commute with tensor products over the functions, naturally in the pair. -/
theorem nonempty_tensorModules_pullback_iso {Z X : Over (Spec (CommRingCat.of k))}
    [Smooth Z.hom] [Smooth X.hom] (g : Z ⟶ X) :
    Nonempty (tensorModules X ⋙ (transferBimodule g).sheafTensorOnSheaves ≅
      (transferBimodule g).sheafTensorOnSheaves.prod (transferBimodule g).sheafTensorOnSheaves ⋙
        tensorModules Z) := by
  exact ⟨tensorModulesPullbackIso g⟩

/-- Commuting squares of functors in each variable give one for curried functors equal to their
composites.  The square of the pairs comes first, so that it fixes the categories of pairs. -/
theorem nonempty_uncurry_square_of_eq {A₁ A₂ B₁ B₂ B₁' B₂' C₁ C₂ D D' : Type*} [Category A₁]
    [Category A₂] [Category B₁] [Category B₂] [Category B₁'] [Category B₂'] [Category C₁]
    [Category C₂] [Category D] [Category D']
    {E : A₁ ⥤ A₂ ⥤ D} {E' : C₁ ⥤ C₂ ⥤ D'} {T : B₁ × B₂ ⥤ D} {Q : D ⥤ D'} {Q₁ : B₁ ⥤ B₁'}
    {Q₂ : B₂ ⥤ B₂'} {T' : B₁' × B₂' ⥤ D'} {F₁ : A₁ ⥤ C₁} {F₂ : A₂ ⥤ C₂}
    (t : T ⋙ Q ≅ Q₁.prod Q₂ ⋙ T') {P₁ : A₁ ⥤ B₁} {P₂ : A₂ ⥤ B₂} {R₁ : C₁ ⥤ B₁'}
    {R₂ : C₂ ⥤ B₂'} (hE : E = Functor.curry.obj (P₁.prod P₂ ⋙ T))
    (hE' : E' = Functor.curry.obj (R₁.prod R₂ ⋙ T'))
    (α : P₁ ⋙ Q₁ ≅ F₁ ⋙ R₁) (β : P₂ ⋙ Q₂ ≅ F₂ ⋙ R₂) :
    Nonempty (Functor.uncurry.obj E ⋙ Q ≅ F₁.prod F₂ ⋙ Functor.uncurry.obj E') := by
  subst hE hE'
  let γ : P₁.prod P₂ ⋙ Q₁.prod Q₂ ≅ F₁.prod F₂ ⋙ R₁.prod R₂ :=
    NatIso.ofComponents (fun p => Iso.prod (α.app p.1) (β.app p.2))
      fun {p q} h => Prod.ext (α.hom.naturality h.1) (β.hom.naturality h.2)
  exact ⟨Functor.isoWhiskerRight (Functor.currying.counitIso.app _) Q ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ t ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight γ T' ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.currying.counitIso.app _).symm⟩

/-- **The inverse image of an external product along a product of maps.** -/
theorem nonempty_externalProduct_prodMap_iso {X X' Y Y' : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth X'.hom] [Smooth Y.hom] [Smooth Y'.hom] (f : X' ⟶ X) (f' : Y' ⟶ Y) :
    Nonempty (Functor.uncurry.obj (externalProduct X Y) ⋙
        (transferBimodule (prod.map f f')).sheafTensorOnSheaves ≅
      (transferBimodule f).sheafTensorOnSheaves.prod (transferBimodule f').sheafTensorOnSheaves ⋙
        Functor.uncurry.obj (externalProduct X' Y')) := by
  have := smooth_prod_hom ‹Smooth X.hom› ‹Smooth Y.hom›
  have := smooth_prod_hom ‹Smooth X'.hom› ‹Smooth Y'.hom›
  obtain ⟨t⟩ := nonempty_tensorModules_pullback_iso (prod.map f f')
  refine nonempty_uncurry_square_of_eq t
    (P₁ := (transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves)
    (P₂ := (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves)
    (R₁ := (transferBimodule (prod.fst : X' ⨯ Y' ⟶ X')).sheafTensorOnSheaves)
    (R₂ := (transferBimodule (prod.snd : X' ⨯ Y' ⟶ Y')).sheafTensorOnSheaves) ?_ ?_ ?_ ?_
  · rw [externalProduct]
  · rw [externalProduct]
  · exact (transferPullbackCompIso (prod.map f f') prod.fst ≪≫
      transferPullbackCongr (prod.map_fst f f') ≪≫
        (transferPullbackCompIso (prod.fst : X' ⨯ Y' ⟶ X') f).symm)
  · exact (transferPullbackCompIso (prod.map f f') prod.snd ≪≫
      transferPullbackCongr (prod.map_snd f f') ≪≫
        (transferPullbackCompIso (prod.snd : X' ⨯ Y' ⟶ Y') f').symm)

end SatakePackage.LanglandsSatake

end
