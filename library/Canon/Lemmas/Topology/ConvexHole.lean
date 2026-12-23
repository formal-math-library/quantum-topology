/-
Convex sets without a ball.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Equiv

/-!
# Convex sets without a ball

## Main results

* `Convex.nonempty_sphereEquiv`: a convex set without a ball is homotopy equivalent to a sphere.
-/

open AffineMap Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {c : E} {r R : ℝ}

/-- A convex set without a ball is homotopy equivalent to each sphere in it about the ball. -/
theorem Convex.nonempty_sphereEquiv (hK : Convex ℝ K) (hr : 0 ≤ r) (hR : r < R)
    (hc : sphere c R ⊆ K) {X : Type*} [TopologicalSpace X] {j : X → E} (hj : IsEmbedding j)
    (hX : range j = {x ∈ K | r < dist x c}) :
    Nonempty (ContinuousMap.HomotopyEquiv X (sphere c R)) := by
  let Y := {x ∈ K | r < dist x c}
  have h0 (x : Y) : 0 < dist x.1 c := hr.trans_lt x.2.2
  have hR0 : 0 < R := hr.trans_lt hR
  have hd (x : Y) {t : ℝ} (ht : 0 ≤ t) : dist (lineMap c x.1 t) c = t * dist x.1 c := by
    rw [dist_lineMap_left, Real.norm_of_nonneg ht, dist_comm c]
  have hp (x : Y) : 0 < R / dist x.1 c := div_pos hR0 (h0 x)
  have hq (x : Y) : R / dist x.1 c * dist x.1 c = R := div_mul_cancel₀ _ (h0 x).ne'
  let f : C(Y, sphere c R) :=
    ⟨fun x => ⟨lineMap c x.1 (R / dist x.1 c), (hd x (hp x).le).trans (hq x)⟩,
      (continuous_const.lineMap continuous_subtype_val
        (continuous_const.div (by fun_prop) fun x => (h0 x).ne')).subtype_mk _⟩
  let i : C(sphere c R, Y) := ⟨fun x => ⟨x.1, hc x.2, hR.trans_eq x.2.symm⟩, by fun_prop⟩
  have hH (p : unitInterval × Y) : lineMap (f p.2).1 p.2.1 p.1.1 ∈ Y := by
    obtain ⟨⟨t, ht⟩, x⟩ := p
    refine ⟨hK.lineMap_mem (hc (f x).2) x.2.1 ht, ?_⟩
    have h := apply_lineMap (lineMap c x.1) (R / dist x.1 c) 1 t
    rw [lineMap_apply_one] at h
    show r < dist (lineMap (lineMap c x.1 _) x.1 t) c
    rw [← h, hd x ((convex_Ici (0 : ℝ)).lineMap_mem (hp x).le (zero_le_one' ℝ) ht),
      lineMap_apply_ring, add_mul, mul_assoc, hq, mul_one, ← lineMap_apply_ring]
    exact (convex_Ioi r).lineMap_mem hR x.2.2 ht
  let H : C(unitInterval × Y, Y) := ⟨fun p => ⟨_, hH p⟩, by fun_prop⟩
  have hfi : f.comp i = .id _ := ContinuousMap.ext fun x => Subtype.ext (by
    show lineMap c x.1 (R / dist x.1 c) = x.1
    rw [show dist x.1 c = R from x.2, div_self hR0.ne', lineMap_apply_one])
  exact ⟨(hj.toHomeomorph.trans (.setCongr hX)).toHomotopyEquiv.trans ⟨f, i, ⟨H, fun _ =>
    Subtype.ext (lineMap_apply_zero _ _), fun _ => Subtype.ext (lineMap_apply_one _ _)⟩,
    hfi ▸ .refl _⟩⟩
