import Canon.Lemmas.StatementNotions.Supercohomology.PassageClasses
import Canon.Lemmas.StatementNotions.Supercohomology.ThickAction

/-!
# The classes of shifted thick cells

The classes of the objects of thick cells are respected by the actions of cocycles of degree one.

## Main results

* `StatementNotions.classOf_act`: this statement.
-/

universe u v₁ u₁

open CategoryTheory Opposite HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs
open FurtherProofs.EmergentFermions (FermionLines)
open FurtherProofs.MultifusionClassification (IsInvertible)
open InvertibleClasses (AreSigns power)

section

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {X : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {w : ℂ} (P : KappaPassage X F w)

theorem KappaPassage.isInvertible_kappaPow (p : ZMod 2) (i : ι) :
    IsInvertible (P.kappaPow p i) := by
  have h := P.isInvertible_kappaPow_tensor p (isInvertible_unit i)
  rwa [X.toGrayCat.tensor_unit] at h

theorem KappaPassage.mk_kappaPow (p : ZMod 2) (i : InvertibleClasses X.toGrayCat) :
    InvertibleClasses.mk (P.isInvertible_kappaPow p i) = power (P.cls i) p := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  exacts [congrArg (Quotient.mk _) (Subtype.ext (P.kappaPow_zero i)),
    congrArg (Quotient.mk _) (Subtype.ext (P.kappaPow_one i))]

/-- The classes of shifted cells. -/
theorem EvenCells.classes_act (c : EvenCells X F.line) (hP : AreSigns P.cls) {z : ι → ι → ZMod 2}
    (hz : ∀ a b c, z b c + z a c + z a b = 0) (hz') :
    (c.act P hz).classes = c.classes.shift hP z hz' :=
  ObjectClasses.ext (funext fun a => funext fun b =>
    (congrArg (· ≫ c.classes.cls a b) (P.mk_kappaPow (z a b) a)).trans (hP.power_comm _ _))

end

variable {w : ℂ} {n : SimplexCategoryᵒᵖ} {X : PassageContext w n}

/-- **Shifted thick cells have shifted classes.** -/
theorem classOf_act (z : Shifts n) (c : ThickCell X) :
    (classOf (w := w)).app ((thickAction w).act (X := X) z c) =
      classesAction.act z (classOf.app (X := X) c) :=
  congrArg ULift.up (c.even.classes_act X.passage X.areSigns z.2 (shifts_add z))

end StatementNotions
