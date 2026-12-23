import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase

/-!
# Étale maps from liftings

A map of animated algebras that is étale on `π₀` and coCartesian for `π₀` is étale.  CoCartesian says
that maps out of the target are known on `π₀`.

## Main results

* `DerivedGeometry.animatedAlgebras.isEtale_of_isCoCartesianEdge`.
-/

universe u

open CategoryTheory InfinityCat Simplicial SSet

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A map that is coCartesian for `π₀` and étale on `π₀` is étale.** -/
theorem isEtale_of_isCoCartesianEdge (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A B : (animatedAlgebras k) _⦋0⦌} {e : Edge A B} (he : IsCoCartesianEdge (piZero k) e.edge)
    (h : (piZeroMap e.edge).Etale) : IsEtale e.edge := by
  have := animatedAlgebras.quasicategory k
  have hp := innerFibration_of_quasicategory_nerve (piZero k)
  obtain ⟨B₁, e₁, i, he₁, hc₁, hi⟩ := exists_etale_edge hT A (nerve.homEquiv (e.map (piZero k)))
    ((homEquiv_map_piZero_iff RingHom.Etale.respectsIso e).2 h)
  obtain ⟨r, hr, ⟨s⟩⟩ := hc₁.exists_comp_eq e i.hom hi
  have hr' : IsCoCartesianEdge (piZero k) r.edge := by
    rw [← s.d₀]
    exact IsCoCartesianEdge.second_of_triangle hp s.simplex (by rw [s.d₂]; exact hc₁)
      (by rw [s.d₁]; exact he)
  have hri : IsIso (nerve.homEquiv (r.map (piZero k))) := by
    rw [show nerve.homEquiv (r.map (piZero k)) = i.hom from hr]
    infer_instance
  exact he₁.comp s (isEtale_of_isInvertibleEdge r ((InfinityCat.isInvertibleEdge_iff_edge _).2
    (hr'.isInvertibleEdge_of_base hp r ((InfinityCat.isInvertibleEdge_iff_edge _).1
      ((isInvertibleEdge_iff_isIso_homEquiv _).2 hri)))))

end DerivedGeometry.animatedAlgebras

end
