import Canon.Lemmas.Skein.DiagramPictures

/-!
# The skein of a class of diagrams

`Skein.PositiveDiagram.Class.skein` is a map on isotopy classes of positively ordered stated
diagrams with values in the stated skein module.  It is the only map on classes that sends the class
of a diagram to the official class `Skein.StatedSkein.mk` of its tangle.

## Main results

* `Published3.Links.DiagramClasses.skein_mk`: the value at the class of a diagram.
* `Published3.Links.DiagramClasses.eq_skein_iff`: uniqueness.
-/

open Skein
open scoped ContDiff

namespace Published3.Links.DiagramClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}

/-- **Skein of a class of diagrams**: the class of a diagram has the skein of its tangle. -/
theorem skein_mk (D : PositiveDiagram o) :
    (PositiveDiagram.Class.mk D).skein R r = StatedSkein.mk o R r D.1 :=
  rfl

/-- No other map on classes of diagrams has these values. -/
theorem eq_skein_iff {f : PositiveDiagram.Class o → StatedSkein o R r} :
    f = PositiveDiagram.Class.skein R r ↔
      ∀ D : PositiveDiagram o, f (.mk D) = StatedSkein.mk o R r D.1 := by
  refine ⟨fun h D => congrFun h _, fun h => funext ?_⟩
  rintro ⟨D⟩
  exact h D

end Published3.Links.DiagramClasses
