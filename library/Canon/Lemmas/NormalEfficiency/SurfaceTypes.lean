/-
The closed surfaces of non-negative Euler characteristic.
-/
import Canon.Lemmas.Checks.Surface.ClosedSurfaces
import Canon.Lemmas.Surface.EulerPositive
import Canon.Lemmas.Surface.TorusType

/-!
# The closed surfaces of non-negative Euler characteristic

By the classification of closed surfaces a closed connected surface has non-negative Euler
characteristic exactly when it is a sphere, a projective plane, a torus or a Klein bottle.

## Main results

* `ComparisonTheorems.NormalEfficiency.eulerCharacteristic_of_sphere` and its companions for the
  projective plane, the torus and the Klein bottle: the Euler characteristics `2`, `1`, `0`, `0`.
* `ComparisonTheorems.NormalEfficiency.eulerCharacteristic_nonneg_iff`: the classification.
-/

open Metric Surface AlgebraicTopology

namespace ComparisonTheorems.NormalEfficiency

variable {S : Type} [TopologicalSpace S]

/-- A sphere has Euler characteristic two. -/
theorem eulerCharacteristic_of_sphere
    (h : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : eulerCharacteristic S = 2 := by
  obtain ⟨e⟩ := h
  have h := isOfType_of_homeomorph_standard
    (e.trans (Homeomorph.setCongr standard_zero_eq_sphere.symm))
  simpa using h.eulerCharacteristic_eq_of_punctured

/-- A torus has Euler characteristic zero. -/
theorem eulerCharacteristic_of_torus (h : Nonempty (S ≃ₜ Circle × Circle)) :
    eulerCharacteristic S = 0 := by
  obtain ⟨e⟩ := h
  have h := (isOfType_torus.of_homeomorph e.symm).eulerCharacteristic_eq_of_punctured
  simpa using h

/-- A projective plane has Euler characteristic one. -/
theorem eulerCharacteristic_of_isProjectivePlane (h : IsProjectivePlane S) :
    eulerCharacteristic S = 1 := by
  obtain ⟨-, -, _, -⟩ := Checks.ClosedSurfaces.exists_chartedSpace h
  have h := (Checks.ClosedSurfaces.isNonorientableOfGenus_one_of_isProjectivePlane
    h).eulerCharacteristic_eq
  simpa using h

/-- A Klein bottle has Euler characteristic zero. -/
theorem eulerCharacteristic_of_kleinBottle [T2Space S] (h : IsNonorientableOfGenus S 2) :
    eulerCharacteristic S = 0 := by
  simpa using h.eulerCharacteristic_eq

/-- **The closed surfaces of non-negative Euler characteristic** are the spheres, the projective
planes, the tori and the Klein bottles. -/
theorem eulerCharacteristic_nonneg_iff [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph ℂ S, x ∈ e.target) :
    0 ≤ eulerCharacteristic S ↔ Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
      IsProjectivePlane S ∨ Nonempty (S ≃ₜ Circle × Circle) ∨ IsNonorientableOfGenus S 2 := by
  refine ⟨fun hχ => ?_, ?_⟩
  · choose e he using hS
    let _ : ChartedSpace ℂ S :=
      { atlas := Set.range fun x => (e x).symm
        chartAt := fun x => (e x).symm
        mem_chart_source := he
        chart_mem_atlas := fun x => ⟨x, rfl⟩ }
    obtain ⟨b, g, h⟩ := exists_closedType S
    cases b with
    | true =>
      replace h : IsOfType S g 0 0 := by simpa using h
      have hg := h.eulerCharacteristic_eq_of_punctured
      obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
      · exact Or.inl h.nonempty_homeomorph_sphere
      · exact Or.inr (Or.inr (Or.inl (nonempty_homeomorph_of_isOfType h isOfType_torus)))
    | false =>
      replace h : IsNonorientableOfGenus S g := by simpa using h
      have hg := h.eulerCharacteristic_eq
      have hpos : 0 < g := h.1
      obtain rfl | rfl : g = 1 ∨ g = 2 := by omega
      · exact Or.inr (Or.inl
          (Checks.ClosedSurfaces.isProjectivePlane_iff_isNonorientableOfGenus_one.2 h))
      · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · rw [eulerCharacteristic_of_sphere h]; norm_num
    · rw [eulerCharacteristic_of_isProjectivePlane h]; norm_num
    · rw [eulerCharacteristic_of_torus h]
    · rw [eulerCharacteristic_of_kleinBottle h]

end ComparisonTheorems.NormalEfficiency
