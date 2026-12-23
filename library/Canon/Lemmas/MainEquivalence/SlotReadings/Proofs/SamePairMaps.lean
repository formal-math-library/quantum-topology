import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SamePairs

/-!
# One colour on the modules of two functors

Let two functors take modules with colours to sheaves on spectral spaces, and keep the colours.  A
map between a colour beside two modules gives the map between the values, which is the tensor
product with the sheaf of the colour.

## Main results

* `SatakeTheory.MainEquivalence.ColouredFunctor.sameIso_comp`: the map of the values.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 𝒵 𝒵' : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵] [Category* 𝒵']
  {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P' O}
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P c Z} {P₀ : 𝒵 ⥤ PlainOperator.{u + 1}}
  {c₀ : 𝒵 ⥤ 𝒳} {F : 𝒵 ⥤ 𝒴} {P₁ : 𝒵' ⥤ PlainOperator.{u + 1}} {c₁ : 𝒵' ⥤ 𝒳} {F' : 𝒵' ⥤ 𝒴}
  {s t : ℕ}

open CommonSlots SystemOp

variable (hF : ColouredFunctor P' P₀ c₀ P c F) (hF' : ColouredFunctor P' P₁ c₁ P c F')
  {l : Fin s → Fin (t + 1)} {N M : 𝒵} {N' M' : 𝒵'}
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}
  (E : ModuleAction P' P₀ c₀ id l ((R.colour t).obj A) N M)
  (E' : ModuleAction P' P₁ c₁ id l ((R.colour t).obj A) N' M')
  {D D' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s)))}
  {j : F.obj N ≅ (T.module s).obj D}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) j.hom)
  {j' : F'.obj N' ≅ (T.module s).obj D'}
  (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) j'.hom)
  {K K' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (t + 1))))}
  {m : F.obj M ≅ (T.module (t + 1)).obj K}
  (hk : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (t + 1))) m.hom)
  {m' : F'.obj M' ≅ (T.module (t + 1)).obj K'}
  (hk' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (t + 1))) m'.hom)

/-- **Values of one colour under two functors**: a map between the pairs gives the map of values. -/
theorem ColouredFunctor.sameIso_comp {w : F.obj E.pair ⟶ F'.obj E'.pair}
    (hw : P.IsHomLift (𝟙 (ModuleFibre.withModule (oneColour.{u} t true) s)) w)
    (h₁ : c.map w ≫ hF'.colours.hom.app E'.pair ≫ E'.colour.hom =
      hF.colours.hom.app E.pair ≫ E.colour.hom) {β : D ⟶ D'}
    (h₂ : w ≫ F'.map E'.module ≫ j'.hom = F.map E.module ≫ j.hom ≫ (T.module s).map β)
    {κ : K ⟶ K'}
    (h₃ : w ≫ F'.map E'.value ≫ m'.hom = F.map E.value ≫ m.hom ≫ (T.module (t + 1)).map κ) :
    (hF.sameIso E hj hk).hom ≫ κ =
      _ ◁ (systemRelabel l).map β ≫ (hF'.sameIso E' hj' hk').hom := by
  let x := hF.samePair (T := T) E hj
  let x' := hF'.samePair (T := T) E' hj'
  let p : x.object ⟶ x'.object := ⟨𝟙 _, w, hw⟩
  rw [← id_tensorHom]
  refine (x.isValue _).square (x'.isValue _) x.isUniversalArrow_colourOp x.isUniversalArrow_moduleOp
    ((T.slots (t + 1)).map p) ?_ ?_ ?_
  · refine (ofColours_comp T p x'.colour).symm.trans ((congrArg (ofColours T) ?_).trans
      (OpTo.map_id _).symm)
    exact (SheafOp.ofHom_comp R _ _).symm.trans (congrArg (SheafOp.ofHom R)
      (BaseChange.Hom.ext (Category.id_comp _) h₁))
  · refine (ofHom_comp T _ _).symm.trans ((congrArg (ofHom T l)
      (BaseChange.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        (h₂.trans (Category.assoc _ _ _).symm))).trans (ofHom_map T _ β))
  · have q : p ≫ x'.action (hF'.isStronglyCocartesian_value E' hk').toIsHomLift =
        x.action (hF.isStronglyCocartesian_value E hk).toIsHomLift ≫ (T.point (t + 1)).map κ :=
      BaseChange.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        (h₃.trans (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (ofModule T) q).trans (ofModule_map T _ κ))
    exact ((congrArg (· ≫ _) ((T.slots (t + 1)).map_comp p _)).trans (Category.assoc _ _ _)).symm

end SatakeTheory.MainEquivalence

end
