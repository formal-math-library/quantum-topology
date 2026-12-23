import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadArrows
import Canon.Lemmas.MainEquivalence.Families.Proofs.SelectedPositions

/-!
# The readings of a family keep selections

An identity over a selection of positions is read, for the objects of a family, as the selection of
the sheaves at these positions.

## Main results

* `SatakeTheory.MainEquivalence.ImagedReadings.keepsSelections_ofFamily`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory InfinityCat DerivedGeometry
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] [Algebra ℚ k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {C Q : Type (u + 1)} [Category.{u} C] [Category.{u} Q]
  {p : C ⥤ Operation π × CommAlgCat.{u} k} {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ C} (hF : F ⋙ p = q) {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α)

/-- **The readings of a family keep selections.** -/
theorem ImagedReadings.keepsSelections_ofFamily :
    (ofFamily (hlift := hlift) (hfac := hfac) hc hF hα m hm).KeepsSelections :=
  fun f h h' e => isStronglyCocartesian_homotopyReading hc hF hα m hm f h h' e

end SatakeTheory.MainEquivalence

end
