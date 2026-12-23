/-
Surfaces of type `(0, 0, 0)` are spheres.
-/
import Canon.Lemmas.Surface.DiscType

/-!
# The surface of type `(0, 0, 0)`

## Main results

* `Surface.IsOfType.nonempty_homeomorph_sphere`: a space of type `(0, 0, 0)` is homeomorphic to
  the unit sphere of `ℝ³`.
-/

open Set Metric Topology

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- A closed surface of genus zero is a sphere: a space of type `(0, 0, 0)` is homeomorphic to
the unit sphere of `ℝ³`, because nothing is removed from the standard surface of genus zero. -/
theorem IsOfType.nonempty_homeomorph_sphere (h : IsOfType S 0 0 0) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  have hset : ((⋃ j : Fin 0, D j '' ball 0 1) ∪
      ((∅ : Finset (standard 0)) : Set (standard 0)))ᶜ = univ := by
    simp
  exact ⟨e.trans ((Homeomorph.setCongr hset).trans
    ((Homeomorph.Set.univ (standard 0)).trans (Homeomorph.setCongr standard_zero_eq_sphere)))⟩

end Surface
