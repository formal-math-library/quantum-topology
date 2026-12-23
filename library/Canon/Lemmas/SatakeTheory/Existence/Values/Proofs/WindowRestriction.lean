import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow
import Canon.Lemmas.SatakeTheory.Values.Proofs.SmoothLifts

/-!
# Windows of a smooth local part

Let a map of prestacks reach all points smooth locally, keep finite rational fibres and see all
crystals, as the inclusion of the points with a chart does.  A window for crystals on the source is
one for crystals on the target.

## Main results

* `SatakeTheory.LiftsSmoothLocally.hasChartBound_pullback_iff`: bounds at charts.
* `SatakeTheory.IsCrystalWindow.of_pullback`: windows.
-/

universe u w

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsTheory DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {P' P : ClassicalPrestack k}
  {Φ : P'.toBasedCategory ⥤ᵇ P.toBasedCategory} (h : LiftsSmoothLocally Φ)
  (hΦ : ∀ a : P'.obj, HasFiniteRationalFibres P' a → HasFiniteRationalFibres P (Φ.obj a))

include h hΦ

/-- **Bounds at charts are those of the pullback.** -/
theorem LiftsSmoothLocally.hasChartBound_pullback_iff [IsAlgClosed k] {s : ℤ}
    {F : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} :
    HasChartBound P' s ((dmodPullback Φ).app _ F) ↔ HasChartBound P s F :=
  ⟨fun hF _ _ hz _ hn => h.valueVanishes hF hz hn, fun hF d _ hz n hn =>
    valueVanishes_pullback Φ hΦ (fun z hz => hF d z hz n hn) hz⟩

/-- **Windows of the source are windows of the target.** -/
theorem IsCrystalWindow.of_pullback [IsAlgClosed k]
    (hE : InfinityCat.IsEquivalence (dmodPullback Φ)) {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{w} A] {Q : Type*} [Category* Q] {c : CatCenter (HoCrystals P)}
    {c' : CatCenter (HoCrystals P')}
    (hc : ∀ X, negatedCrystals c X ↔ negatedCrystals c' ((hoPullback Φ).obj X))
    {S : ObjectProperty (HoCrystals P')} [S.IsClosedUnderIsomorphisms] {U : HoCrystals P' ⥤ Q}
    {T : ObjectProperty A} {V : DerivedCategory A ⥤ Q} {d : ℤ} (hw : IsCrystalWindow c' S U T V d) :
    IsCrystalWindow c (S.inverseImage (hoPullback Φ)) (hoPullback Φ ⋙ U) T V d := by
  have : (hoPullback Φ).IsEquivalence := isEquivalence_hoFunctor_map hE
  exact
    { le_negated := fun X hX => (hc X).2 (hw.le_negated _ hX)
      of_mono := hw.of_mono
      bijective_source := fun {F G} hF hG => (hw.bijective_source hF ((hc G).1 hG)).comp
        ((Functor.FullyFaithful.ofFullyFaithful (hoPullback Φ)).map_bijective F G)
      bijective_window := hw.bijective_window
      exists_source := fun hK => by
        obtain ⟨F, hF, ⟨e⟩⟩ := hw.exists_source hK
        let i := (hoPullback Φ).objObjPreimageIso F
        exact ⟨(hoPullback Φ).objPreimage F, S.prop_of_iso i.symm hF, ⟨U.mapIso i ≪≫ e⟩⟩
      exists_window := fun hG => hw.exists_window ((hc _).1 hG)
      isGE := fun hG hK e hs => hw.isGE ((hc _).1 hG) hK e ((h.hasChartBound_pullback_iff hΦ).2 hs)
      hasChartBound := fun hF hK e hs =>
        (h.hasChartBound_pullback_iff hΦ).1 (hw.hasChartBound hF hK e hs) }

end SatakeTheory

end
