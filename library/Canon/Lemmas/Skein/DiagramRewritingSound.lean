/-
The rewriting relation of stated diagrams holds in the stated skein module.
-/
import Canon.Lemmas.Skein.DiagramClasses
import Canon.Lemmas.Skein.DiagramLoop

/-!
# The rewriting relation holds in the stated skein module

Every rule of the rewriting relation of the diamond lemma (`Skein.PositiveDiagram.Step`) is a
defining relation of the stated skein module, read on diagrams.  So the linear map from the free
module on the isotopy classes of diagrams to the stated skein module
(`Skein.PositiveDiagram.toSkein`) takes the same value on two elements one of which is rewritten
to the other, on an element and its descendants, and on equivalent elements.  This is the easy
half of Lê's Lemma 2.9, by which the stated skein module is the quotient of the free module by
the equivalence relation.

## Main statements

* `Skein.PositiveDiagram.Step.toSkein_eq`, `Skein.PositiveDiagram.Step.Rewrites.toSkein_eq`,
  `Skein.PositiveDiagram.Step.Descends.toSkein_eq`, `Skein.PositiveDiagram.Equivalent.toSkein_eq`.
* `Skein.PositiveDiagram.linearCombination_eq_toSkein`: the map to the stated skein module is
  the only linear map that sends the class of a diagram to the class of its tangle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.PositiveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}

/-- **Every rule holds in the stated skein module.**  If `D → x`, then the class of the tangle
of `D` in the stated skein module is the image of `x`. -/
theorem Step.toSkein_eq {D : Class o} {x : Class o →₀ R} (h : Step o R r D x) :
    toSkein R r (Finsupp.single D 1) = toSkein R r x := by
  cases h with
  | crossing h =>
    rw [toSkein_single, one_smul]
    exact toSkein_crossing h
  | loop h =>
    rw [toSkein_single, one_smul, toSkein_single]
    exact StatedSkein.mk_of_isDiagramLoopUnion h
  | arc h =>
    rw [toSkein_single, one_smul]
    exact toSkein_arc h
  | arcSame μ h =>
    rw [toSkein_single, one_smul, map_zero]
    exact mk_eq_zero_of_arcSame μ h
  | exchange h =>
    rw [toSkein_single, one_smul]
    exact toSkein_exchange h

/-- **The rewriting relation holds in the stated skein module.** -/
theorem Step.Rewrites.toSkein_eq {x y : Class o →₀ R} (h : Step.Rewrites o R r x y) :
    toSkein R r x = toSkein R r y := by
  obtain ⟨D, x', hstep, -, rfl⟩ := h
  have h1 : toSkein R r (Finsupp.single D (x D)) = x D • toSkein R r x' := by
    rw [← hstep.toSkein_eq, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [map_add, map_sub, map_smul, h1, sub_add_cancel]

/-- An element of the free module and its descendants have the same image in the stated skein
module. -/
theorem Step.Descends.toSkein_eq {x y : Class o →₀ R} (h : Step.Descends o R r x y) :
    toSkein R r x = toSkein R r y := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.toSkein_eq

/-- **Equivalent elements of the free module have the same image in the stated skein
module.** -/
theorem Equivalent.toSkein_eq {x y : Class o →₀ R} (h : Equivalent o R r x y) :
    toSkein R r x = toSkein R r y := by
  induction h with
  | rel _ _ h => exact h.toSkein_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The map to the stated skein module is the only linear map on the free module that sends the
class of every diagram to the class of its tangle. -/
theorem linearCombination_eq_toSkein {w : Class o → StatedSkein o R r}
    (hw : ∀ D : PositiveDiagram o, w (Class.mk D) = StatedSkein.mk o R r D.1) :
    Finsupp.linearCombination R w = toSkein R r := by
  have e : w = Class.skein R r := funext fun D => Quot.inductionOn D hw
  rw [e]
  rfl

end Skein.PositiveDiagram
