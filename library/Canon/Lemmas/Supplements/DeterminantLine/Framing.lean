/-
The framing of an orientation of a determinant line that is given by a framing.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.InstantonFloer.TransportUnique
import Canon.MonopoleFloer.Orientation.DeterminantLine

/-!
# Framings of orientations

A framing of a linear operator orients its determinant line.  One of the framings that give this
orientation is chosen, and it has the relative sign one to the first.

## Main result

* `Supplements.OperatorOrientation.relSign_framing_ofFraming`
-/

open SingularInstanton (Border relSign)

namespace Supplements.OperatorOrientation

/-- **The framing of the orientation** that a framing gives has the relative sign one to it. -/
theorem relSign_framing_ofFraming {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} (hD : IsLinearMap ℝ fun u : U0 => D u)
    {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {f : Border U T} (hf : f.IsFraming D U0 T0 Q0) :
    relSign D U0 T0 Q0 (ofFraming hf).framing f = 1 := by
  have e : Equivalence fun f g : {f : Border U T // f.IsFraming D U0 T0 Q0} =>
      relSign D U0 T0 Q0 f.1 g.1 = 1 :=
    ⟨fun f => SingularInstanton.relSign_self f.2 U0.zero_mem T0.zero_mem hD.map_zero,
      fun h => (SingularInstanton.relSign_comm hD).trans h, fun {f g k} h h' => by
        rw [← FloerAnalysis.Orientation.relSign_trans hD f.2 g.2 k.2, h, h', one_mul]⟩
  exact (e.quot_mk_eq_iff _ _).1 (ofFraming_framing (ofFraming hf))

end Supplements.OperatorOrientation
