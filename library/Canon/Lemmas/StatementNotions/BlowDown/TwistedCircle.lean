/-
A circle twisted together with some strands does not change what is dug.
-/
import Canon.Lemmas.StatementNotions.BlowDown.StandardEnds
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugUnique

/-!
# Blowing down a twisted circle

A circle which gets a full turn together with some strands can be erased: the same cobordisms are
dug from a framed tangle with the circle and without it.

## Main results

* `StatementNotions.dugClass_twistedCircle_iff`: the circle can be erased.
-/

open CategoryTheory MonoidalCategory
open TangleB (FT)
open TangleB.RibbonCat (ofList twistedCircle)
open FiniteTypeFoundations

noncomputable section

namespace StatementNotions

namespace BlowDown

/-- What is dug from a framed tangle is dug from any other that has the same surgery. -/
theorem SameSurgery.exists_isDugFrom {g f k k' : ℕ} {S : FramedTangleB (g + f) k}
    {T S' : FramedTangleB (g + f) k'} (h : SameSurgery S T) (hT : T.FreeEndIsotopic S')
    {B : BottomTopTangle g f} (hB : IsSurgeryOn S' B) {M : Cobordism g f} (hM : IsDugFrom M B) :
    ∃ (B₁ : BottomTopTangle g f) (M₁ : Cobordism g f), IsSurgeryOn S B₁ ∧ IsDugFrom M₁ B₁ ∧
      CobordismClass.mk M₁ = CobordismClass.mk M := by
  obtain ⟨B₁, B₂, F, hB₁, hB₂, hF, hFt⟩ := h
  obtain ⟨E, hE, hEt⟩ := Tubes.exists_homeomorph_of_isSurgeryOn hT hB₂ hB
  obtain ⟨M₁, j₁, hj₁⟩ := Tubes.exists_isEvidentDig B₁
  obtain ⟨j, hj⟩ := isDugFrom_iff_isEvidentDig.1 hM
  exact ⟨B₁, M₁, hB₁, isDugFrom_iff_isEvidentDig.2 ⟨j₁, hj₁⟩, Quot.sound
    (hj₁.equivalent hj (F.trans E) (fun q => (congrArg E (hF q)).trans (hE q))
      fun a p hp => (congrArg E (hFt a p)).trans (hEt a p hp))⟩

end BlowDown

open BlowDown

variable {g f : ℕ} {x : CobordismClass g f} {ε : ℤ} {v w p u : List Bool}

/-- What is dug from a class of framed tangles is dug from it with a twisted circle. -/
theorem DugClass.twistedCircle (hε : ε = 1 ∨ ε = -1) (L : ofList v ⟶ ofList w ⊗ ofList p)
    (U : ofList w ⊗ ofList p ⟶ ofList u) (hx : DugClass (FT.classFunctor.map (L ≫ U)) x) :
    DugClass (FT.classFunctor.map (L ≫ twistedCircle ε w ▷ ofList p ≫ U)) x := by
  obtain ⟨k, S', B₀, M₀, hcl, hB₀, hM₀, rfl⟩ := hx
  obtain ⟨S, T, hS, hsame, hT⟩ := exists_withCircle hε L U hB₀.hasStandardEnds hcl
  obtain ⟨B₁, M₁, hB₁, hM₁, e₁⟩ := hsame.exists_isDugFrom hT hB₀ hM₀
  exact ⟨_, S, B₁, M₁, hS, hB₁, hM₁, e₁⟩

/-- **A circle which is twisted together with some strands can be erased.** -/
theorem dugClass_twistedCircle_iff (hε : ε = 1 ∨ ε = -1) (L : ofList v ⟶ ofList w ⊗ ofList p)
    (U : ofList w ⊗ ofList p ⟶ ofList u) :
    DugClass (FT.classFunctor.map (L ≫ twistedCircle ε w ▷ ofList p ≫ U)) x ↔
      DugClass (FT.classFunctor.map (L ≫ U)) x := by
  refine ⟨fun hx => ?_, fun hx => hx.twistedCircle hε L U⟩
  -- some class is dug from the tangle without the circle, hence from that with it
  suffices h : ∃ y, DugClass (g := g) (f := f) (FT.classFunctor.map (L ≫ U)) y by
    obtain ⟨y, hy⟩ := h
    exact hx.unique (hy.twistedCircle hε L U) ▸ hy
  obtain ⟨k, S, B, M, hcl, hB, -⟩ := hx
  obtain ⟨_, S', -, hS', B₁, -, hB₁, -⟩ := exists_withoutCircle hε L U hB.hasStandardEnds hcl
  obtain ⟨M₁, j, hj⟩ := Tubes.exists_isEvidentDig B₁
  exact ⟨_, _, S', B₁, M₁, hS', hB₁, isDugFrom_iff_isEvidentDig.2 ⟨j, hj⟩, rfl⟩

end StatementNotions

end
