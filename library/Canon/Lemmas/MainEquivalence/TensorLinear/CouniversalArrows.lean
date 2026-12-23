import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ColourActions

/-!
# Maps that keep couniversal arrows

In a square of functors that commutes up to isomorphism, an arrow `b R ⟶ Y` that is couniversal for
the side `b` gives an arrow for the opposite side `A`.  The square keeps couniversal arrows if that
arrow is couniversal, too, whatever the isomorphism.

A map of families of modules keeps them if this holds for the squares which say that the map
commutes with the pullback of modules without labels to modules with labels.  Then its right adjoint
commutes with that pullback.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main definitions

* `SatakeTheory.CoarseFunctor.KeepsCouniversal`: a square of functors keeps couniversal arrows.
* `SatakeTheory.CoarseFunctor.KeepsCouniversalArrows`: a map of families does, for new labels.
-/

universe w

open CategoryTheory SSet Simplicial InfinityCat LanglandsTheory SatakeTheory.ModuleFibre
open InfinityCat.SegalFibration (mapHo)

namespace SatakeTheory.CoarseFunctor

section Categories

variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]

/-- In a square of functors that commutes up to isomorphism, couniversal arrows of the side `b`
**stay couniversal** for the opposite side `A`. -/
def KeepsCouniversal (p : B ⥤ C) (A : C ⥤ E) (b : B ⥤ D) (G : D ⥤ E) : Prop :=
  ∀ (α : p ⋙ A ≅ b ⋙ G) ⦃R : B⦄ ⦃Y : D⦄ (κ : b.obj R ⟶ Y),
    (∀ M, Function.Bijective fun g : M ⟶ R => b.map g ≫ κ) →
      ∀ N, Function.Bijective fun f : N ⟶ p.obj R => A.map f ≫ α.hom.app R ≫ G.map κ

end Categories

variable {E₁ E₂ : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}} {q₂ : E₂ ⟶ nerve PlainOperator.{w}}

/-- A map of families **keeps couniversal arrows** at modules without labels, after pullback to new
labels. -/
def KeepsCouniversalArrows {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁) : Prop :=
  ∀ ⦃m : ℕ⦄ ⦃p₁ : modulesOver q₁ 0 ⟶ modulesOver q₁ (m + 1)⦄
    ⦃p₂ : modulesOver q₂ 0 ⟶ modulesOver q₂ (m + 1)⦄,
    Carries q₁ (x := PlainOperator.moduleObject 0) (y := PlainOperator.moduleObject (m + 1))
      (relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ Fin.elim0) (𝟙 _) p₁ →
    Carries q₂ (x := PlainOperator.moduleObject 0) (y := PlainOperator.moduleObject (m + 1))
      (relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ Fin.elim0) (𝟙 _) p₂ →
      KeepsCouniversal (mapHo p₁) (mapHo (InfinityCat.fibreMap Φ hΦ _))
        (mapHo (InfinityCat.fibreMap Φ hΦ _)) (mapHo p₂)

end SatakeTheory.CoarseFunctor
