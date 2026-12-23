/-
The two arcs of the pushed torus knot are arcs of the Clifford torus off the circles of the
trefoil diagram, pushed into the two solid tori.
-/
import Canon.Lemmas.Manifold3.CosineArc
import Canon.Lemmas.Manifold3.TrefoilDiagram.PushPoint

/-!
# The two pushed arcs of the trefoil diagram

The knot `Manifold3.TrefoilDiagram.knot` crosses the Clifford torus at `t = -2 π / 5` and at
`t = 2 π / 5`.  Between these parameters it is the arc `θ₁ = 2 t`, `θ₂ = 3 t` of the torus, which
misses the lower circle, pushed into the solid torus `|z₁| ≤ |z₂|`; for the rest of the period
it is an arc of the torus that misses the upper circle, pushed into the other solid torus.  The
half disc of the push is swept by the points `Manifold3.TrefoilDiagram.pushPoint t δ` with `δ`
between `0` and the push of the knot.

## Main results

* `Manifold3.TrefoilDiagram.isPushedArc_pushPoint`: an arc of the torus knot `θ₁ = 2 t`,
  `θ₂ = 3 t` pushed off the Clifford torus by a cosine profile is a pushed arc.
* `Manifold3.TrefoilDiagram.isPushedArc_lower_of_forall_notMem`,
  `Manifold3.TrefoilDiagram.isPushedArc_upper_of_forall_notMem`,
  `Manifold3.TrefoilDiagram.isPushedArc_lower`, `Manifold3.TrefoilDiagram.isPushedArc_upper`:
  the two arcs of the knot between its two points on the Clifford torus are pushed arcs, one in
  each solid torus.
-/

open Real Metric Set Topology Knot

namespace Manifold3

namespace TrefoilDiagram

/-- **An arc of the torus knot, pushed by a cosine profile, is a pushed arc.**  Let
`0 < c < π` and `σ = ±1`, and let the handlebody `H` contain the points pushed by angles `δ`
with `0 ≤ σ δ ≤ 1 / 2`, of which exactly the points with `δ = 0` lie in `H'`.  If the arc
`t₀ - c ≤ t ≤ t₀ + c` of the torus knot `θ₁ = 2 t`, `θ₂ = 3 t` misses `C`, then the arc
`t ↦ pushPoint t (σ (cos (t - t₀) - cos c) / 4)` over the same interval is this arc of the
torus with its interior pushed into `H`. -/
theorem isPushedArc_pushPoint {H H' C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {t₀ c σ : ℝ} (hc0 : 0 < c) (hc : c < π) (hσ : σ * σ = 1)
    (hH : ∀ t δ, 0 ≤ σ * δ → σ * δ ≤ 1 / 2 → pushPoint t δ ∈ H)
    (hH' : ∀ t δ, 0 ≤ σ * δ → σ * δ ≤ 1 / 2 → (pushPoint t δ ∈ H' ↔ δ = 0))
    (hC : ∀ x : ℝ, |x| ≤ 1 → pushPoint (t₀ + c * x) 0 ∉ C) :
    IsPushedArc H H' C (pushPoint (t₀ - c) 0) (pushPoint (t₀ + c) 0)
      ((fun t => pushPoint t (σ * (cos (t - t₀) - cos c) / 4)) '' Icc (t₀ - c) (t₀ + c)) :=
  isPushedArc_of_cosine continuous_pushPoint pushPoint_eq hc0 hc hσ hH hH' hC

/-- **The lower arc of the knot is a pushed arc.**  For `|t| ≤ 2 π / 5` the knot is an arc of
the Clifford torus, off every set `C` that misses this arc of the torus, with its interior pushed
into the solid torus `|z₁| ≤ |z₂|`. -/
theorem isPushedArc_lower_of_forall_notMem {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : ∀ t, |t| ≤ 2 * π / 5 → cliffordAngles (2 * t) (3 * t) ∉ C) :
    IsPushedArc
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      C (knot 0 (-(2 * π / 5))) (knot 0 (2 * π / 5))
      (knot 0 '' Icc (-(2 * π / 5)) (2 * π / 5)) := by
  have hπ := pi_gt_three
  have h := isPushedArc_pushPoint
    (H := {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
    (H' := {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
    (C := C) (t₀ := 0) (c := 2 * π / 5) (σ := 1) (by positivity)
    (by linarith) (one_mul 1)
    (fun t δ h0 h1 => pushPoint_mem_lower t (by linarith) (by linarith))
    (fun t δ h0 h1 => by
      constructor
      · intro hm
        by_contra hne
        exact pushPoint_notMem_upper t (lt_of_le_of_ne (by linarith) (Ne.symm hne))
          (by linarith) hm
      · rintro rfl
        exact pushPoint_mem_upper t le_rfl (by norm_num))
    (fun x hx => by
      rw [pushPoint_zero, zero_add]
      refine hC _ ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / 5)]
      nlinarith)
  have e1 : pushPoint (0 - 2 * π / 5) 0 = knot 0 (-(2 * π / 5)) := by
    rw [knot_eq_pushPoint, cos_neg, sub_self, zero_div, zero_sub]
  have e2 : pushPoint (0 + 2 * π / 5) 0 = knot 0 (2 * π / 5) := by
    rw [knot_eq_pushPoint, sub_self, zero_div, zero_add]
  have e3 : (fun t => pushPoint t (1 * (cos (t - 0) - cos (2 * π / 5)) / 4)) = knot 0 := by
    funext t
    rw [knot_eq_pushPoint, sub_zero, one_mul]
  rw [e1, e2, e3, zero_sub, zero_add] at h
  exact h

/-- **The upper arc of the knot is a pushed arc.**  For `2 π / 5 ≤ t ≤ 8 π / 5` the knot is an
arc of the Clifford torus, off every set `C` that misses this arc of the torus, with its interior
pushed into the solid torus `|z₂| ≤ |z₁|`. -/
theorem isPushedArc_upper_of_forall_notMem {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : ∀ t, 2 * π / 5 ≤ t → t ≤ 8 * π / 5 → cliffordAngles (2 * t) (3 * t) ∉ C) :
    IsPushedArc
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      C (knot 0 (2 * π / 5)) (knot 0 (-(2 * π / 5)))
      (knot 0 '' Icc (2 * π / 5) (-(2 * π / 5) + 2 * π)) := by
  have hπ := pi_gt_three
  have h := isPushedArc_pushPoint
    (H := {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
    (H' := {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
    (C := C) (t₀ := π) (c := 3 * π / 5) (σ := -1) (by positivity)
    (by linarith) (by norm_num)
    (fun t δ h0 h1 => pushPoint_mem_upper t (by linarith) (by linarith))
    (fun t δ h0 h1 => by
      constructor
      · intro hm
        by_contra hne
        exact pushPoint_notMem_lower t (lt_of_le_of_ne (by linarith) hne) (by linarith) hm
      · rintro rfl
        exact pushPoint_mem_lower t le_rfl (by norm_num))
    (fun x hx => by
      rw [pushPoint_zero]
      have hx' := abs_le.1 hx
      exact hC _ (by nlinarith) (by nlinarith))
  have hc : cos (3 * π / 5) = -cos (2 * π / 5) := by
    rw [show 3 * π / 5 = π - 2 * π / 5 by ring, cos_pi_sub]
  have e1 : pushPoint (π - 3 * π / 5) 0 = knot 0 (2 * π / 5) := by
    rw [knot_eq_pushPoint, sub_self, zero_div]
    congr 1
    ring
  have e2 : pushPoint (π + 3 * π / 5) 0 = knot 0 (-(2 * π / 5)) := by
    have hper := knot.periodic 0 (-(2 * π / 5))
    rw [← hper, knot_eq_pushPoint]
    have h1 : cos (-(2 * π / 5) + 2 * π) = cos (2 * π / 5) := by
      rw [cos_add_two_pi, cos_neg]
    rw [h1, sub_self, zero_div]
    congr 1
    ring
  have e3 : (fun t => pushPoint t (-1 * (cos (t - π) - cos (3 * π / 5)) / 4)) = knot 0 := by
    funext t
    rw [knot_eq_pushPoint, cos_sub_pi, hc]
    congr 1
    ring
  have e4 : π - 3 * π / 5 = 2 * π / 5 := by ring
  have e5 : π + 3 * π / 5 = -(2 * π / 5) + 2 * π := by ring
  rw [e1, e2, e3, e4, e5] at h
  exact h

/-- **The lower arc of the knot is a pushed arc off the lower circle.**  For `|t| ≤ 2 π / 5` the knot is an arc of
the Clifford torus off the lower circle with its interior pushed into the solid torus
`|z₁| ≤ |z₂|`. -/
theorem isPushedArc_lower :
    IsPushedArc
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      (range lowerCircle) (knot 0 (-(2 * π / 5))) (knot 0 (2 * π / 5))
      (knot 0 '' Icc (-(2 * π / 5)) (2 * π / 5)) :=
  isPushedArc_lower_of_forall_notMem fun _ ht h => by
    obtain ⟨k, hk⟩ := cliffordAngles_mem_range_lowerCircle_iff.1 h
    exact lower_avoid ht k hk

/-- **The upper arc of the knot is a pushed arc off the upper circle.**  For `2 π / 5 ≤ t ≤ 8 π / 5` the knot is an
arc of the Clifford torus off the upper circle with its interior pushed into the solid torus
`|z₂| ≤ |z₁|`. -/
theorem isPushedArc_upper :
    IsPushedArc
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      (range upperCircle) (knot 0 (2 * π / 5)) (knot 0 (-(2 * π / 5)))
      (knot 0 '' Icc (2 * π / 5) (-(2 * π / 5) + 2 * π)) :=
  isPushedArc_upper_of_forall_notMem fun _ ht ht' h => by
    obtain ⟨k, hk⟩ := cliffordAngles_mem_range_upperCircle_iff.1 h
    exact upper_avoid ht ht' k hk

end TrefoilDiagram

end Manifold3
