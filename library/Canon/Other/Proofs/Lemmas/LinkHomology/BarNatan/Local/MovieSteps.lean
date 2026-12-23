import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.DescendingColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FirstMoveStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorseStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlanarStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SaddleStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SecondMoveStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ThirdMoveStep

/-!
# Every step of a movie has a stable value

What a movie sweeps out in one of its steps has the class of the formal map of the step as a
stable value.

## Main results

* `LinkHomology.MovieStep.IsSweptOut.isStableValue`.
-/

noncomputable section

open Set

namespace Canon.LinkHomology

open CategoryTheory BarNatan LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' : LinkDiagram}
  {V : D.Drawing L} {V' : D'.Drawing L'}

/-- A step of a movie has the class of its formal map as stable value. -/
theorem MovieStep.IsSweptOut.isStableValue {step : MovieStep D D'}
    (h : step.IsSweptOut T a b V V') (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L') {χ : _}
    (hχ : step.IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram χ) :
    T.IsStableValue a ⟨L, D, V⟩ b ⟨L', D', V'⟩ ((toKobUpToSign ℤ).map χ) := by
  cases step with
  | relabel M => exact IsPlanarIsotopyPiece.isStableValue h hab hsub hL hL' hχ
  | move m =>
    obtain ⟨c, r, hloc, hm⟩ := h
    cases m with
    | one M => exact (hloc.isWindowMap_one hab hsub hL' hm hχ).isStableValue hL hL'
    | two M => exact (hloc.isWindowMap_two hab hsub hL' hm hχ).isStableValue hL hL'
    | three M => exact (hloc.isWindowMap_three hab hsub hL' hm hχ).isStableValue hL hL'
    | mirrorThree M => exact (hloc.isWindowMap_mirrorThree hab hsub hL' hm hχ).isStableValue hL hL'
  | unmove m =>
    obtain ⟨c, r, hloc, hm⟩ := h
    cases m with
    | one M => exact (hloc.isWindowMap_one_inverse hab hsub hL' hm hχ).isStableValue hL hL'
    | two M => exact (hloc.isWindowMap_two_inverse hab hsub hL' hm hχ).isStableValue hL hL'
    | three M => exact (hloc.isWindowMap_three_inverse hab hsub hL' hm hχ).isStableValue hL hL'
    | mirrorThree M =>
      exact (hloc.isWindowMap_mirrorThree_inverse hab hsub hL' hm hχ).isStableValue hL hL'
  | birth => exact IsCirclePiece.isStableValue_birth hab hsub h.2 hL hL' hχ
  | death => exact IsCirclePiece.isStableValue_death hab hsub h.2 hL hL' hχ
  | saddle _ band => exact IsSaddlePiece.isStableValue_saddle hab hsub h hχ

end Canon.LinkHomology
