/-
Base change of pushforward along a projection.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SndSystemFree
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.SndSystemPullback
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.TwoSidedBar.CechExchange

/-!
# Base change of pushforward along a projection

For every equivariant morphism `φ : Y₁ ⟶ Y` the derived pullback along `φ` of the derived
pushforward along `X × Y ⟶ Y` is the derived pushforward along `X × Y₁ ⟶ Y₁` of the derived
pullback along `id × φ`, naturally and on all complexes.  The functions on the opens of `X` are
free over the base field, so the products are Tor-independent.

## Main definitions

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedPushforwardSndBaseChangeIso`
-/

open CategoryTheory CategoryTheory.Linear

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open _root_.KernelCalculus.CategoryTheory.Linear.RightModule
  _root_.CategoryTheory.Linear.RightModule

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q Q₁ : Type} [Preorder Q]
  [Preorder Q₁] (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) {Y : GradedRingDiagram Q}
  {Y₁ : GradedRingDiagram Q₁} (φ : Map Y₁ Y)

omit [LinearOrder ι] in
theorem exactAt_bar_sndSystem_freeCover (M : (X.prod Y).Modules) (S : Finset ι) {i : ℤ}
    (hi : i ≠ 0) :
    ((bar φ.bimodule).obj (((sndSystem (X := X) (Y := Y) chartPos
      fun hS h => chartPos_mono hS h).obj ((freeCover ℂ (X.prod Y).Site).obj M)).obj S)).ExactAt
        i :=
  exactAt_bar_of_flat φ (fun U => flat_tot_sndObj_freeCover X chartPos
    (fun hS h => chartPos_mono hS h) M S (φ.base U)) hi

/-- **Base change**: derived pullback commutes with derived pushforward along a projection. -/
def derivedPushforwardSndBaseChangeIso :
    derivedPushforwardSnd X Y ⋙ derivedPullback φ ≅
      derivedPullback (Map.idProd X φ) ⋙ derivedPushforwardSnd X Y₁ :=
  cechExchangeIso (AlternatingCech.isUpperFamily_nonemptyFamily ι) φ.bimodule
    (Map.idProd X φ).bimodule (sndPullMap φ chartPos fun hS h => chartPos_mono hS h)
    (fun M S _ _ hi => exactAt_bar_sndSystem_freeCover X φ M S hi)
    (fun _ S _ => isIso_sndPullMap_app φ chartPos (fun hS h => chartPos_mono hS h) _ S)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
