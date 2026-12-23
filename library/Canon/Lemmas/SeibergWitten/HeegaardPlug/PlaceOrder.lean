/-
The order of the places on the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayPlaces

/-!
# The order of the places on the rays

The wide strips of fine fields go along the rays of the handles. Their barriers are on these rays,
and the places of the strip are in the order of the points of the ray.

## Main results

* `SeibergWitten.HeegaardPlug.FineScale.isRaised_strip`: the barriers are on the strips.
* `SeibergWitten.HeegaardPlug.AlignedField.rayPlace_add_le`: the order of the places.
-/

open Set
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)
  {s : FineScale w d}

/-- The barriers of a fine field may begin where the wide strips end. -/
theorem FineScale.isRaised_strip (s : FineScale w d) (h : s.handle.IsRaised H s.left s.right) :
    s.handle.IsRaised H s.strip s.right ∧
      ∫ x in s.left..s.right, H.rate x ≤ ∫ x in s.strip..s.right, H.rate x := by
  have hs := s.hasLongRay
  have hle : s.strip ≤ s.left := by
    rw [strip]
    linarith [hs.add_le, hs.nine_le]
  refine ⟨{ h with
    rate_eq := fun x hx => h.rate_eq x fun h => hx ⟨hle.trans h.1, h.2⟩
    form_eq := fun p hp => h.form_eq p fun h => hp ⟨hle.trans h.1, h.2⟩ }, ?_⟩
  have hc := H.isRayProfile.contDiff_rate.continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable s.strip s.left)
    (hc.intervalIntegrable s.left s.right)]
  refine le_add_of_nonneg_left (intervalIntegral.integral_nonneg hle fun x hx => ?_)
  have h1 := hs.rate_eq_of_le x (by linarith [hx.2, hs.lt, hs.nine_le])
  linarith [h.rate_le x]

variable (h : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
include h hw hd

/-- The places on one ray in the coordinate of the axis. -/
theorem AlignedField.axisPlace_add_eq_rayPlace {r r' : ℝ}
    (hr : r ≤ s.handle.tubeLength - 1 / 2) (hr' : r' ≤ s.handle.tubeLength - 1 / 2) :
    (N.axisPlace fun j => Function.invFun (s.axis o ι a b c T L j).point r' + (r - r')) =
      N.rayPlace s r := by
  ext j
  rw [N.rayPlace_eq_add s h hw hd hr hr' j, rayPlace, axisPlace, axisPlace, div_div_eq_mul_div]
  ring

/-- **The order of the places** on one ray. -/
theorem AlignedField.rayPlace_add_le (hε : ε ∈ Ico 0 (1 / 2)) (hμ : 0 < μ) {r r' x : ℝ}
    (hx : 0 ≤ x) (hrr' : r + x ≤ r') (hr' : r' ≤ s.handle.tubeLength - 1 / 2) (j : Fin g ⊕ Fin g) :
    N.rayPlace s r j + x * μ ≤ N.rayPlace s r' j ∧ N.rayPlace s r' j ≤ N.axisPlace 0 j := by
  have hε' : 0 < 1 - 2 * ε := by linarith [hε.2]
  constructor
  · rw [N.rayPlace_eq_add s h hw hd hr' (by linarith : r ≤ s.handle.tubeLength - 1 / 2) j,
      div_div_eq_mul_div, add_le_add_iff_left, le_div_iff₀ hε']
    nlinarith [hε.1, mul_nonneg hx hμ.le]
  · have h1 := (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) h hw
      hd hr' j).2
    rw [rayPlace, axisPlace, axisPlace]
    gcongr
    exact h1

end SeibergWitten.HeegaardPlug
