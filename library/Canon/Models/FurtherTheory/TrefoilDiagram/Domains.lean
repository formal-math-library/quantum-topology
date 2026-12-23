/-
The domains of the diagram of the trefoil.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Models.FurtherTheory.TrefoilDiagram.Classes

/-!
# The domains of the diagram of the trefoil

A domain takes its values at the three marked points, and one from a crossing to itself is zero.  So
there are no periodic domains, and the diagram is admissible.

## Main results

* `FurtherTheory.TrefoilDiagram.domain_markedPoints`: the values of a domain.
* `FurtherTheory.TrefoilDiagram.isAdmissible_diagram`: the diagram is admissible.
-/

namespace FurtherTheory.TrefoilDiagram

open Set HeegaardFloer FloerAnalysis

variable {i j : Fin 3}
  {φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) (gen i).1 (gen j).1}
  {f : AngleTorus → ℤ}

/-- The values of a domain at the marked points. -/
theorem domain_markedPoints (hf : IsDomain (range ∘ lowerCurve) (range ∘ upperCurve) φ f) :
    f wPoint = (![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] i ∧
      f zPoint = (![0, 0, 1] : Fin 3 → ℤ) j - ![0, 0, 1] i ∧ f outerPoint = 0 := by
  have h : ∀ {q}, q ∈ markedPoints → HasClassMultiplicity SymmetricProductSpace.mk
      (range ∘ lowerCurve) (range ∘ upperCurve) q φ (f q) :=
    fun {q} hq => (hf q (mem_offCurves_of_mem_markedPoints hq) _).2 rfl
  exact ⟨(multiplicity_wPoint_iff φ _).1 (h (Or.inl rfl)),
    (multiplicity_zPoint_iff φ _).1 (h (Or.inr (Or.inl rfl))),
    (multiplicity_outerPoint_iff φ _).1 (h (Or.inr (Or.inr rfl)))⟩

/-- A domain takes its values at the marked points. -/
theorem exists_eq_markedPoint (hf : IsDomain (range ∘ lowerCurve) (range ∘ upperCurve) φ f)
    {q : AngleTorus} (hq : q ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) :
    f q = f wPoint ∨ f q = f zPoint ∨ f q = f outerPoint := by
  rw [offCurves_eq] at hq
  obtain ⟨p, hp, hpq⟩ := meetsEveryRegion q (by simpa using hq)
  have h : f p = f q := hf.eq_of_mem_connectedComponentIn
    (fun k => (diagram.isClosed_circles k).1) (fun k => (diagram.isClosed_circles k).2)
    (by rw [offCurves_eq]; exact hq) (by rw [offCurves_eq]; exact hpq)
  rcases hp with rfl | rfl | rfl
  exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr h.symm)]

/-- A domain from a crossing to itself is zero. -/
theorem domain_eq_zero (hf : IsDomain (range ∘ lowerCurve) (range ∘ upperCurve) φ f) (hij : i = j)
    {q : AngleTorus} (hq : q ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) : f q = 0 := by
  subst hij
  obtain ⟨h1, h2, h3⟩ := domain_markedPoints hf
  simp only [sub_self] at h1 h2
  rcases exists_eq_markedPoint hf hq with h | h | h <;> rw [h] <;> assumption

/-- **The diagram of the trefoil is admissible**: it has no periodic domains. -/
theorem isAdmissible_diagram : diagram.IsAdmissible := fun f hf _ q hq => by
  obtain ⟨φ, c, hφ⟩ := PointedDiagram.exists_isDomain_add_of_isPeriodicDomain
    (D := diagram) rfl (gen 0).2 hf
  have h0 : ∀ q ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve), f q + c = 0 :=
    fun q hq => domain_eq_zero (i := 0) (j := 0) hφ rfl hq
  have hw := h0 wPoint (mem_offCurves_of_mem_markedPoints (Or.inl rfl))
  have hf0 : f wPoint = 0 := hf.2.1 _ ⟨0, rfl⟩
  have := h0 q fun h => hq.2 h
  omega

end FurtherTheory.TrefoilDiagram
