/-
Smoothings without boundary points, in the two forms.
-/
import Canon.Bridge.Proofs.BarNatan.CircleFlip

/-!
# The two definitions of a smoothing agree when there are no boundary points

The objects of Bar-Natan's categories of cobordisms are `BarNatan.Smoothing` and
`Canon.BarNatan.Smoothing`.  Without boundary points both are a finite set of circles, and the map
`BarNatan.otherSmoothing`, which the comparison of the two categories of cobordisms uses on objects,
is a bijection with inverse `BarNatan.circleLoops`.
-/

namespace SharedLemmasB

open BarNatan

/-- Without boundary points the smoothings of the two kinds correspond bijectively, the circles of
one being the closed loops of the other. -/
theorem bijective_otherSmoothing : Function.Bijective otherSmoothing := by
  refine ⟨fun O O' h ↦ ?_, fun S ↦ ⟨circleLoops S, otherSmoothing_circleLoops S⟩⟩
  obtain ⟨p, hp, hn, hc, L, f, d⟩ := O
  obtain ⟨p', hp', hn', hc', L', f', d'⟩ := O'
  obtain rfl : p = p' := Subsingleton.elim _ _
  simp only [otherSmoothing, Canon.BarNatan.Smoothing.ofCircles,
    Canon.BarNatan.Smoothing.mk.injEq] at h
  obtain ⟨rfl, hf, hd, -⟩ := h
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hd
  rfl

end SharedLemmasB
