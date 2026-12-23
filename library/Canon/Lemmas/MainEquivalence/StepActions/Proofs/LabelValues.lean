import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SameLabels
import Canon.Lemmas.MainEquivalence.Hecke.ValueActions
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.KeptLabels
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LanglandsPairs

/-!
# Values of colours as maps of sheaves

Let a functor take modules with colours to sheaves on spectral spaces, and keep the colours.  Then
the value of a colour on a module with one label, both at this label, is a map of sheaves.

## Main definitions

* `SatakeTheory.MainEquivalence.ColouredFunctor.labelValue`: the value of a colour.
* `SatakeTheory.MainEquivalence.ColouredFunctor.IsLabelValue`: its restriction to another space.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor.LaxMonoidal (μ)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 𝒵 𝒦 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵] [Category* 𝒦]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O} {P' : 𝒴 ⥤ PlainOperator.{u + 1}}
  {c : 𝒴 ⥤ 𝒳} {P₁ : 𝒵 ⥤ HeckeActionOperad.{u + 1}} {c₁ : 𝒵 ⥤ 𝒳} {ℰ : ℕ → Type*}
  [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P₁ c₁ Z} {F : 𝒴 ⥤ 𝒵}
  (hF : ColouredFunctor P P' c P₁ c₁ F) {D : 𝒦 ⥤ 𝒴}
  {S : 𝒦 ⥤ ColoursQCoh hm (localSystemsWithTuples X W (Labels.{u} 0))}
  {i : D ⋙ F ≅ S ⋙ T.module 1} (hi : ∀ a, P₁.IsHomLift (𝟙 (moduleObject.{u + 1} 1)) (i.hom.app a))
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))} {A : 𝒦 ⥤ 𝒦}
  (v : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (id : Fin 1 → Fin 1) id))
    ((Functor.const 𝒦).obj ((R.colour 0).obj V)) D (A ⋙ D))

/-- **The value of a colour** at the label of a module, as a map of sheaves. -/
def ColouredFunctor.labelValue (a : 𝒦) :
    (systemRestrict hm X W 0).obj V ⊗ S.obj a ⟶ S.obj (A.obj a) :=
  ((systemRestrict hm X W 0).map (eqToHom (obj_sheafRelabel_id V).symm) ⊗ₘ
    eqToHom (obj_systemRelabel_id (S.obj a)).symm) ≫
      (hF.valueIso (T := T) (v.action a) (i := Iso.refl _)
        (IsHomLift.id ((R.point 0).obj V).obj_total) (j := i.app a) (hi a)
          (m := i.app (A.obj a)) (hi _)).hom

/-- **The value of a colour, restricted** by a monoidal functor `ρ`. -/
def ColouredFunctor.IsLabelValue {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮]
    {ρ : ColoursQCoh hm (localSystemsWithTuples X W (Labels.{u} 0)) ⥤ 𝒮} [ρ.Monoidal] {S' : 𝒦 ⥤ 𝒮}
    (γ : S' ≅ S ⋙ ρ) {C : 𝒮} (e : C = ρ.obj ((systemRestrict hm X W 0).obj V))
    (w : A ⋙ S' ≅ S' ⋙ tensorLeft C) : Prop :=
  ∀ a, (eqToHom e ⊗ₘ γ.hom.app a) ≫ μ ρ ((systemRestrict hm X W 0).obj V) (S.obj a) ≫
    ρ.map (hF.labelValue hi v a) = w.inv.app a ≫ γ.hom.app (A.obj a)

end SatakeTheory.MainEquivalence

end
