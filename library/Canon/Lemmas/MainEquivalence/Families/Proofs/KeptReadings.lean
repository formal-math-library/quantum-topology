import Canon.Lemmas.MainEquivalence.Families.Proofs.ComappedReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.OutputReadings
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation

/-!
# Readings along functors that keep lifts

A functor over a functor of the bases may keep lifts and strongly cocartesian arrows.  The readings
of its target are then readings of its source, and universal ones stay universal.

## Main definitions and results

* `SatakeTheory.KeepsLifts.readings`: the readings of the source.
* `SatakeTheory.KeepsLifts.keepsSelections`
* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsUniversally.comap`
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴 𝒴' 𝒮 : Type*} [Category* 𝒴] [Category* 𝒴'] [Category* 𝒮] {P : 𝒴 ⥤ O}

namespace MainEquivalence.ImagedReadings

/-- Readings that are universal stay universal. -/
theorem ReadsUniversally.comap {R : ImagedReadings hlift hfac P} {P' : 𝒴' ⥤ O} {F : 𝒴' ⥤ 𝒴}
    {hF : ∀ {a b : 𝒴'} {S T : O} {f : S ⟶ T} {φ : a ⟶ b}, P'.IsHomLift f φ →
      P.IsHomLift f (F.map φ)} {ρ : Operation π} {x z : 𝒴'} {φ : x ⟶ z}
    (h : R.ReadsUniversally ρ (F.map φ)) : (R.comap F hF).ReadsUniversally ρ φ := by
  intro hx hz hφ
  have key : ∀ {y : 𝒴'} {S : O}, P'.obj y = S → P.obj (F.obj y) = S := fun hy =>
    have := hF (IsHomLift.id (p := P') hy)
    IsHomLift.domain_eq P (𝟙 _) (F.map (𝟙 _))
  exact h (key hx) (key hz) (hF hφ)

end MainEquivalence.ImagedReadings

open MainEquivalence

namespace KeepsLifts

variable {P' : 𝒴' ⥤ 𝒮} {T : 𝒮 ⥤ O} {F : 𝒴' ⥤ 𝒴} (h : KeepsLifts P' P T F)

include h in
theorem isHomLift_of_comp {a b : 𝒴'} {S S' : O} {f : S ⟶ S'} {φ : a ⟶ b}
    (hφ : (P' ⋙ T).IsHomLift f φ) : P.IsHomLift f (F.map φ) := by
  subst_hom_lift (P' ⋙ T) f φ
  exact h.isHomLift (IsHomLift.map P' φ)

/-- **Readings along a functor that keeps lifts.** -/
def readings (R : ImagedReadings hlift hfac P) : ImagedReadings hlift hfac (P' ⋙ T) :=
  R.comap F h.isHomLift_of_comp

/-- They keep selections. -/
theorem keepsSelections {R : ImagedReadings hlift hfac P} (hR : R.KeepsSelections) :
    (h.readings R).KeepsSelections :=
  hR.comap F h.isHomLift_of_comp

end KeepsLifts

end SatakeTheory

end
