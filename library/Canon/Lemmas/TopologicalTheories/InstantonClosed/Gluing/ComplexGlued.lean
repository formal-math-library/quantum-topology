/-
Complex framings moved and put side by side.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSign
import Canon.Lemmas.InstantonFloer.ComplexAppend

/-!
# Complex borders side by side

Two complex borders, carried along maps which commute with the complex structures and put side by
side, are a complex border.  So glued complex framings of the pieces of a path are complex.

## Main results

* `FarTopology.InstantonClosed.isComplexFraming_append_transport`: complex borders side by side.
* `FarTopology.InstantonClosed.isPathComplexFraming_gluedBorder`: glued complex framings.
-/

open scoped Manifold ContDiff
open InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- **Complex borders side by side.**  Complex framings carried along maps which commute with the
complex structures, one after the other, are a complex framing where they frame. -/
theorem isComplexFraming_append_transport {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}
    {D₁ D₂ D : U → T} {J : U → U} {JT : T → T} {b c : Border U T}
    (hb : b.IsComplexFraming D₁ J JT U0 T0 Q0) (hc : c.IsComplexFraming D₂ J JT U0 T0 Q0)
    {e f : T → T} {e' f' : U → U} (he : ∀ x, e (JT x) = JT (e x))
    (hf : ∀ x, f (JT x) = JT (f x)) (he' : ∀ u ∈ U0, e' (J u) = J (e' u) ∧ e' u ∈ U0)
    (hf' : ∀ u ∈ U0, f' (J u) = J (f' u) ∧ f' u ∈ U0)
    (h : ((b.transport e e').append (c.transport f f')).IsFraming D U0 T0 Q0) :
    ((b.transport e e').append (c.transport f f')).IsComplexFraming D J JT U0 T0 Q0 := by
  obtain ⟨k, l, ψ, Q, N, rfl, hQ, -⟩ := hb
  obtain ⟨k', l', ψ', Q', N', rfl, hQ', -⟩ := hc
  refine ⟨k + k', l + l', _, _, _, by
    rw [Border.transport_ofComplex he, Border.transport_ofComplex hf, Border.append_ofComplex],
    fun u hu i => ?_, h⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [(he' u hu).1, hQ _ (he' u hu).2]
  · simp [(hf' u hu).1, hQ' _ (hf' u hu).2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame o}

/-- **Glued complex framings.**  Complex framings of two paths glued at two times are a complex
framing of each path whose complex linear operator they frame. -/
theorem isPathComplexFraming_gluedBorder {L₁ L₂ L : ℝ → Pair M → Pair M}
    {b c : Border (PairPath M) (PairPath M)} (hb : IsPathComplexFraming e L₁ b)
    (hc : IsPathComplexFraming e L₂ c) {p : ℝ × ℝ}
    (h : (gluedBorder b c p).IsFraming (pathOperator L fun _ => 1) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)) :
    IsPathComplexFraming e L (gluedBorder b c p) :=
  isComplexFraming_append_transport hb hc (fun _ => rfl) (fun _ => rfl)
    (fun _ hu => ⟨rfl, shift_mem_orientationSubmodule _ hu⟩)
    (fun _ hu => ⟨rfl, shift_mem_orientationSubmodule _ hu⟩) h

end FarTopology.InstantonClosed

end
