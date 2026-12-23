/-
An auxiliary loop along a ray, with two circles about the origin as markers.
-/
import Canon.Lemmas.Reidemeister.InscribedLink
import Canon.Lemmas.Reidemeister.ReadOffPresents
import Canon.Lemmas.Reidemeister.Weighted.Hits
import Canon.Lemmas.Reidemeister.Weighted.Marked

/-!
# Auxiliary curves along a ray

A link in the thickened annulus is enlarged by three closed curves below it: a strand `U` whose
shadow runs along a ray across the annulus and back, and two markers `V` and `W` between `U` and
the link, whose shadows lie inside and outside the annulus.

## Main definitions

* `Reidemeister.rayMarkers`: the markers on the labels `Fin k ⊕ Fin 3`.
* `Reidemeister.rayRegion`: the open sets in which the components are kept.
* `Reidemeister.IsRayLoop`: what is required of the three auxiliary curves.
-/

open scoped ContDiff
open Diagram (vertProj)

namespace Reidemeister

/-- The strand and the two markers among the labels `Fin k ⊕ Fin 3`. -/
def rayMarkers (k : ℕ) : Markers (Fin k ⊕ Fin 3) where
  U := .inr 0
  V := .inr 1
  W := .inr 2
  startSign := false
  endSign := false
  ne := by simp

/-- The open sets for the components: the link over an open annulus, the markers lower, inside
and outside of it, and the strand lowest. -/
def rayRegion (k : ℕ) : Fin k ⊕ Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) :=
  Sum.elim (fun _ => {p | 3 / 4 < ‖vertProj p‖ ∧ ‖vertProj p‖ < 5 / 2 ∧ -1 < p 2})
    ![{p | p 2 < -(9 / 2)},
      {p | ‖vertProj p‖ < 7 / 10 ∧ -4 < p 2 ∧ p 2 < -2},
      {p | 27 / 10 < ‖vertProj p‖ ∧ -4 < p 2 ∧ p 2 < -2}]

/-- The labels of the link. -/
theorem isLink_rayMarkers_iff {k : ℕ} (x : Fin k ⊕ Fin 3) :
    (rayMarkers k).IsLink x ↔ ∃ i, x = .inl i := by
  rcases x with i | i
  · simp [rayMarkers, Markers.IsLink]
  · fin_cases i <;> simp [rayMarkers, Markers.IsLink]

/-- A point lies in the region of one auxiliary curve only. -/
theorem eq_of_mem_rayRegion {k : ℕ} {p : EuclideanSpace ℝ (Fin 3)} {a b : Fin 3}
    (ha : p ∈ rayRegion k (.inr a)) (hb : p ∈ rayRegion k (.inr b)) : a = b := by
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  all_goals obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  all_goals first
    | rfl
    | (simp [rayRegion] at ha hb; linarith [ha.1, hb.1])
    | (simp [rayRegion] at ha hb; linarith [hb.2.1])
    | (simp [rayRegion] at ha hb; linarith [ha.2.1])

/-- The curves `S 0`, `S 1`, `S 2` are a strand and two markers for the ray of direction `α` and
the plane diagram `P`: each marker crosses the strand once with either sign, and between `tV` and
`tW` the strand runs outwards along the ray, from the marker inside to the marker outside. -/
structure IsRayLoop {k : ℕ} (P : Diagram.PlaneDiagram k) (α : ℝ)
    (S : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)) (tV tW : ℝ) : Prop where
  /-- The curves are smooth. -/
  contDiff : ∀ a, ContDiff ℝ ∞ (S a)
  /-- The curves are closed. -/
  periodic : ∀ a, Function.Periodic (S a) (2 * Real.pi)
  /-- The curves have non-vanishing velocity. -/
  deriv_ne_zero : ∀ a t, deriv (S a) t ≠ 0
  /-- Each curve has a simple shadow. -/
  simple : ∀ a s t, vertProj (S a s) = vertProj (S a t) →
    SamePoint (fun _ : Fin 3 => 2 * Real.pi) (a, s) (a, t)
  /-- The curves lie in their regions. -/
  mem : ∀ a t, S a t ∈ rayRegion k (.inr a)
  /-- With the diagram, the shadows are in general position. -/
  generic : IsGeneric (2 * Real.pi)
    (Sum.elim (fun i => P i) fun a t => vertProj (S a t))
  /-- A marker has a crossing with the strand of either sign. -/
  exists_meeting : ∀ a : Fin 3, a ≠ 0 → ∀ b : Bool, ∃ s t,
    vertProj (S a s) = vertProj (S 0 t) ∧ (b = true ↔ 0 < turn S (a, s) (0, t))
  /-- A marker has at most one crossing with the strand of either sign. -/
  meeting_unique : ∀ a : Fin 3, a ≠ 0 → ∀ s t s' t',
    vertProj (S a s) = vertProj (S 0 t) → vertProj (S a s') = vertProj (S 0 t') →
    (0 < turn S (a, s) (0, t) ↔ 0 < turn S (a, s') (0, t')) →
    SamePoint (fun _ : Fin 3 => 2 * Real.pi) (a, s) (a, s') ∧
      SamePoint (fun _ : Fin 3 => 2 * Real.pi) (0, t) (0, t')
  /-- The path runs less than once round the strand. -/
  lt_add : tV < tW ∧ tW < tV + 2 * Real.pi
  /-- The path starts at a negative crossing with the inner marker. -/
  start : ∃ s, vertProj (S 1 s) = vertProj (S 0 tV) ∧ turn S (1, s) (0, tV) < 0
  /-- The path ends at a negative crossing with the outer marker. -/
  stop : ∃ s, vertProj (S 2 s) = vertProj (S 0 tW) ∧ turn S (2, s) (0, tW) < 0
  /-- Between its ends the path meets no marker. -/
  avoid : ∀ t ∈ Set.Ioo tV tW, ∀ a : Fin 3, a ≠ 0 → ∀ s, vertProj (S a s) ≠ vertProj (S 0 t)
  /-- The path is on the ray. -/
  onRay : ∀ t ∈ Set.Icc tV tW, ∃ r > 0, vertProj (S 0 t) = Diagram.AnnularPD.rayPoint α r
  /-- The path moves outwards. -/
  strictMonoOn : StrictMonoOn (fun t => ‖vertProj (S 0 t)‖) (Set.Icc tV tW)
  /-- The path crosses the annulus. -/
  norm_ends : ‖vertProj (S 0 tV)‖ < 1 ∧ 2 < ‖vertProj (S 0 tW)‖

end Reidemeister
