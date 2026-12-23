/-
The slide at the formal colimit of the sequence of the Kirby colour, among colours.
-/
import Canon.Lemmas.FurtherTheory.KirbySlide
import Canon.Lemmas.StatementNotions.KirbyComplexColours.KirbySequence

/-!
# The slide among colours

The Kirby colour is the formal colimit of a sequence.  So the satellites of a framed tangle and of
its band sum agree with this colimit on the component slid over, naturally in all other colours.

## Main results

* `FoamCat.KirbyComplexes.nonempty_iso_colourSlide`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace FoamCat.KirbyComplexes

/-- Isomorphic second entries give isomorphic sections. -/
def sectLIso {C : Type*} [Category C] {D : Type*} [Category D] {Z Z' : D} (c : Z ≅ Z') :
    Prod.sectL C Z ≅ Prod.sectL C Z' :=
  NatIso.ofComponents (fun X => (Iso.refl X).prod c) fun _ => Prod.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- **The slide among colours at the colimit of the sequence of the Kirby colour.** -/
theorem nonempty_iso_colourSlide {k : Type} [Field k] [CharZero k] {r : ℕ} {u v : List Bool}
    {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)} (h : IsFramedBandSum T T' i J)
    {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    (hΦ : IsSatelliteFunctor T Φ) (hΦ' : IsSatelliteFunctor T' Φ')
    {Ψ₀ Ψ₀' : (Fin r → AnnularColour k) ⥤ Ind (TangleHomotopyCategory k (u.length + v.length))}
    (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ₀)
    (hΨ' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ₀') :
    Nonempty
      (Prod.sectL ({j : Fin r // j ≠ i} → AnnularColour k)
          (colimit (kirbySequence k ⋙ toKaroubi _ ⋙ Ind.yoneda)) ⋙ colourInsert i ⋙ Ψ₀ ≅
        Prod.sectL ({j : Fin r // j ≠ i} → AnnularColour k)
          (colimit (kirbySequence k ⋙ toKaroubi _ ⋙ Ind.yoneda)) ⋙ colourInsert i ⋙ Ψ₀') := by
  obtain ⟨g⟩ := FurtherTheory.nonempty_iso_kirbyColour h hΦ hΦ' hΨ hΨ'
  let c := sectLIso (C := {j : Fin r // j ≠ i} → AnnularColour k) (kirbySequenceColimitIso k)
  exact ⟨Functor.isoWhiskerRight c (colourInsert i ⋙ Ψ₀) ≪≫ g ≪≫
    (Functor.isoWhiskerRight c (colourInsert i ⋙ Ψ₀')).symm⟩

end FoamCat.KirbyComplexes

end
