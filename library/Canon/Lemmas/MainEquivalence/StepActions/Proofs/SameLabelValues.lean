import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SamePairs
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.LabelValues

/-!
# Values of colours with their own labels

A colour acts on a module at its own labels.  Its value is the tensor product of the sheaf of the
colour with that of the module, read in two ways: with the labels of the colour as they are, or with
their identity map.  These agree.

## Main results

* `SatakeTheory.MainEquivalence.ColouredFunctor.valueIso_eq_sameIso`: the two readings agree.
* `SatakeTheory.MainEquivalence.ColouredFunctor.labelValue_eq`: the value of a colour at one label.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry LanglandsStatement InfinityCat
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open DerivedGeometry hiding moduleObject
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence.ColouredFunctor

open SystemOp

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 𝒵 𝒦 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵] [Category* 𝒦]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O} {P' : 𝒴 ⥤ PlainOperator.{u + 1}}
  {c : 𝒴 ⥤ 𝒳} {P₁ : 𝒵 ⥤ HeckeActionOperad.{u + 1}} {c₁ : 𝒵 ⥤ 𝒳} {ℰ : ℕ → Type*}
  [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P₁ c₁ Z} {F : 𝒴 ⥤ 𝒵}
  (hF : ColouredFunctor P P' c P₁ c₁ F)

section

variable {s t : ℕ} {l : Fin s → Fin (t + 1)}
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))} {N M : 𝒴}
  (E : ModuleAction P P' c id l ((R.colour t).obj A) N M)
  {D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s)))}
  {j : F.obj N ≅ (T.module s).obj D} (hj : P₁.IsHomLift (𝟙 (moduleObject.{u + 1} s)) j.hom)
  {K : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (t + 1))))}
  {m : F.obj M ≅ (T.module (t + 1)).obj K}
  (hk : P₁.IsHomLift (𝟙 (moduleObject.{u + 1} (t + 1))) m.hom)

/-- **The value of a colour with its own labels**, read with the identity map of the labels. -/
theorem valueIso_eq_sameIso
    (hi : P.IsHomLift (𝟙 (wholeObj.{u} t)) (Iso.refl ((R.colour t).obj A)).hom) :
    ((systemRestrict hm X W t).map (eqToHom (obj_sheafRelabel_id A).symm) ⊗ₘ 𝟙 _) ≫
      (hF.valueIso E hi hj hk).hom = (hF.sameIso E hj hk).hom := by
  let x := hF.samePair (T := T) E hj
  have ha := (hF.isStronglyCocartesian_value E hk).toIsHomLift
  have h := (x.isValue ha).square ((hF.pair (T := T) E hi hj).isValue ha)
    x.isUniversalArrow_colourOp x.isUniversalArrow_moduleOp (𝟙 _)
      (α := (systemRestrict hm X W t).map (eqToHom (obj_sheafRelabel_id A).symm)) (β := 𝟙 _)
        (γ := 𝟙 _) ?_ ?_ ?_
  · exact h.symm.trans (Category.comp_id _)
  · exact (Category.id_comp _).trans ((congrArg (ofColours T) ((SheafOp.ofPart_id _).trans
      (congrArg (fun f => OpTo.map (SheafOp.ofHom R f) _) (labelledColour_ext
        (congrArg (_ ≫ ·) (Category.comp_id _)))))).trans (ofColours_map T x.colour _))
  · exact (Category.id_comp _).trans (OpTo.map_id _).symm
  · exact (Category.id_comp _).trans (OpTo.map_id _).symm

end

variable {D : 𝒦 ⥤ 𝒴} {S : 𝒦 ⥤ ColoursQCoh hm (localSystemsWithTuples X W (Labels.{u} 0))}
  {i : D ⋙ F ≅ S ⋙ T.module 1} (hi : ∀ a, P₁.IsHomLift (𝟙 (moduleObject.{u + 1} 1)) (i.hom.app a))
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))} {A : 𝒦 ⥤ 𝒦}
  (v : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (id : Fin 1 → Fin 1) id))
    ((Functor.const 𝒦).obj ((R.colour 0).obj V)) D (A ⋙ D))

/-- **The value of a colour at one label.** -/
theorem labelValue_eq (a : 𝒦) : hF.labelValue hi v a =
    _ ◁ eqToHom (obj_systemRelabel_id (S.obj a)).symm ≫
      (hF.sameIso (v.action a) (j := i.app a) (hi a) (m := i.app (A.obj a)) (hi _)).hom := by
  rw [← hF.valueIso_eq_sameIso (v.action a) (j := i.app a) (hi a) (m := i.app (A.obj a)) (hi _)
    (IsHomLift.id ((R.point 0).obj V).obj_total), ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  rfl

end SatakeTheory.MainEquivalence.ColouredFunctor

end
