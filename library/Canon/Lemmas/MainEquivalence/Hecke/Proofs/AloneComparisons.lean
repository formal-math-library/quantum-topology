import Canon.Lemmas.MainEquivalence.Families.Proofs.ComappedComparisons
import Canon.Lemmas.MainEquivalence.Hecke.ColoursAlone
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons

/-!
# Comparisons of colours without a module

Readings of colours with modules give readings of the colours alone.  Comparisons of these compare
the colours beside modules that are not there.

## Main definitions and results

* `SatakeTheory.ColoursAlone.readings`: the readings.
* `SatakeTheory.MainEquivalence.ColourComparison.alone`: the comparisons.
* `SatakeTheory.MainEquivalence.ColourComparison.Commutes.alone`: they commute with arrows of colours.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory

open MainEquivalence

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳 𝒴 𝒳₁ 𝒴₁ 𝒳₂ 𝒴₂ : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒳₁] [Category* 𝒴₁]
  [Category* 𝒳₂] [Category* 𝒴₂] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₁' : 𝒴₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {P₂' : 𝒴₂ ⥤ PlainOperator.{u + 1}} {c₂ : 𝒴₂ ⥤ 𝒳₂}

/-- Lifts over the source of a functor are lifts over its target. -/
theorem isHomLift_comp_functor {𝒮 𝒯 : Type*} [Category* 𝒮] [Category* 𝒯] {F : 𝒴 ⥤ 𝒮} (T : 𝒮 ⥤ 𝒯)
    {X Y : 𝒮} {f : X ⟶ Y} {a b : 𝒴} {φ : a ⟶ b} (h : F.IsHomLift f φ) :
    (F ⋙ T).IsHomLift (T.map f) φ := by
  subst_hom_lift F f φ
  exact IsHomLift.map (F ⋙ T) φ

theorem ColoursAlone.isHomLift_toHecke (z : ColoursAlone P P' c)
    {A B : BaseChange PlainOperator.colours P} {S T : HeckeActionOperad.{u + 1}} {f : S ⟶ T}
    {φ : A ⟶ B} (h : (BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke).IsHomLift
      f φ) : (P' ⋙ PlainOperator.toHecke).IsHomLift f (z.alone.map φ) := by
  subst_hom_lift (BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke) f φ
  exact isHomLift_comp_functor PlainOperator.toHecke (z.isHomLift_map φ)

/-- **Readings of colours alone**, from those of colours with modules. -/
def ColoursAlone.readings (z : ColoursAlone P P' c)
    (R : ImagedReadings hlift hfac (P' ⋙ PlainOperator.toHecke)) : ColourReadings hlift hfac P :=
  R.comap z.alone z.isHomLift_toHecke

variable {R₁ : ImagedReadings hlift hfac (P₁' ⋙ PlainOperator.toHecke)}
  {R₂ : ImagedReadings hlift hfac (P₂' ⋙ PlainOperator.toHecke)} {z₁ : ColoursAlone P₁ P₁' c₁}
  {z₂ : ColoursAlone P₂ P₂' c₂} {S₁ T₁ : 𝒳₁} {S₂ T₂ : 𝒳₂}

namespace MainEquivalence.ColourComparison

/-- The comparison of colours alone beside given labels. -/
def alone (κ : ColourComparison (z₁.readings R₁) (z₂.readings R₂) T₁ T₂) {X : PlainOperator.{u + 1}}
    (h₁ : P₁.obj T₁ = X.points) (h₂ : P₂.obj T₂ = X.points) :
    Comparison R₁ R₂ moduleOutputs (z₁.alone.obj ⟨X, T₁, h₁⟩) (z₂.alone.obj ⟨X, T₂, h₂⟩) :=
  (κ.app h₁ h₂).ofComap (hF₁ := z₁.isHomLift_toHecke) (hF₂ := z₂.isHomLift_toHecke)

theorem Commutes.alone {κ : ColourComparison (z₁.readings R₁) (z₂.readings R₂) S₁ S₂}
    {ν : ColourComparison (z₁.readings R₁) (z₂.readings R₂) T₁ T₂} {a₁ : S₁ ⟶ T₁} {a₂ : S₂ ⟶ T₂}
    (h : κ.Commutes ν a₁ a₂) {X Y : PlainOperator.{u + 1}} (g : X ⟶ Y) (h₁ h₂ h₁' h₂' e₁ e₂) :
    (κ.alone h₁ h₂).Commutes (ν.alone h₁' h₂') (z₁.alone.map ⟨g, a₁, e₁⟩)
      (z₂.alone.map ⟨g, a₂, e₂⟩) :=
  (h g h₁ h₂ h₁' h₂' e₁ e₂).ofComap (hF₁ := z₁.isHomLift_toHecke) (hF₂ := z₂.isHomLift_toHecke)

end MainEquivalence.ColourComparison

end SatakeTheory

end
