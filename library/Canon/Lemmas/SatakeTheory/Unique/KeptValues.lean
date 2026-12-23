import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.SatakeTheory.Existence.KeptClasses
import Canon.Lemmas.SatakeTheory.Unique.Lines.BaseAction

/-!
# Maps that preserve values keep universal arrows

A map of coCartesian fibrations over the operators that preserves the values of operations keeps the
universal arrows of the homotopy categories.  So it takes universal images of tuples to such images
and is linear over the base colours.

## Main results

* `SatakeTheory.keepsAt_of_preservesValuesAndColimits`
* `SatakeTheory.IsImage.map`, `SatakeTheory.IsAction.map`
-/

universe w v₁ u₁ v₂ u₂ u

open CategoryTheory SSet InfinityCat LanglandsStatement
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- **Maps that preserve values keep universal arrows.** -/
theorem keepsAt_of_preservesValuesAndColimits {D : Type (u + 1)} [Category.{0} D]
    {A B : SSet.{u + 1}} [Quasicategory A] [Quasicategory B] {p : A ⟶ nerve D} {q : B ⟶ nerve D}
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) {Φ : A ⟶ B}
    (hΦ : PreservesValuesAndColimits p q Φ) ⦃R S : D⦄ (f : R ⟶ S)
    (x : ((truncation 2).obj A).HomotopyCategory) :
    KeepsAt (indexFunctor p) (indexFunctor q) (mapHomotopyCategory ((truncation 2).map Φ)) f x := by
  obtain ⟨h, he, -⟩ := hΦ
  exact KeepsTransports.keepsAt hp h (fun e _ hec =>
    (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).2
      (he e ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hp e).1 hec))) x

variable {𝒳 : Type u₁} [Category.{v₁} 𝒳] {𝒴 : Type u₂} [Category.{v₂} 𝒴]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {Q : 𝒴 ⥤ FactorisationOperad.{w}} {T : 𝒳 ⥤ 𝒴}
  (hk : ∀ ⦃R S : FactorisationOperad.{w}⦄ (f : R ⟶ S) (x : 𝒳), KeepsAt P Q T f x)

include hk

/-- Functors that keep universal arrows keep images of tuples. -/
theorem IsImage.map {R S : FactorisationOperad.{w}} {f : R ⟶ S} {A : Fin R.index.card → 𝒳} {y : 𝒳}
    (h : IsImage P f A y) : IsImage Q f (fun a => T.obj (A a)) (T.obj y) := by
  obtain ⟨x, π, φ, hπ, hφ⟩ := h
  exact ⟨T.obj x, fun a => T.map (π a), T.map φ, fun a => hk _ _ _ (hπ a), hk _ _ _ hφ⟩

/-- Functors that keep universal arrows keep the action of base objects. -/
theorem IsAction.map {A y z : 𝒳} (h : IsAction P A y z) :
    IsAction Q (T.obj A) (T.obj y) (T.obj z) := by
  have e : (fun a => T.obj ((![A, y] : Fin 2 → 𝒳) a)) = ![T.obj A, T.obj y] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  exact ⟨h.1, e ▸ h.2.map hk⟩

end SatakeTheory

end
