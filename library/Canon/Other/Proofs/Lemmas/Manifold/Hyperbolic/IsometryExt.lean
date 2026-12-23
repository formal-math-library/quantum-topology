import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry

/-!
# Isometries determined on open sets

A point of hyperbolic space is determined by its distances to the points of an open set, so two
isometries that agree on an open set agree.
-/

noncomputable section

open Topology

namespace Canon.UpperHalfSpace3

/-- A point is determined by its distances to the points of an open set. -/
theorem eq_of_dist_eqOn {V : Set UpperHalfSpace3} (hV : IsOpen V) (hne : V.Nonempty)
    {x y : UpperHalfSpace3} (h : ∀ z ∈ V, dist x z = dist y z) : x = y := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ hz
  set δ := min (ε / 2) (z.height / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith [z.height_pos])
  have key : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 ≤ δ ^ 2 → ∀ hc : 0 < z.height + c,
      ((x.base.re - (z.base.re + a)) ^ 2 + (x.base.im - (z.base.im + b)) ^ 2 +
          (x.height - (z.height + c)) ^ 2) * y.height =
        ((y.base.re - (z.base.re + a)) ^ 2 + (y.base.im - (z.base.im + b)) ^ 2 +
          (y.height - (z.height + c)) ^ 2) * x.height := fun a b c habc hc => by
    let w : UpperHalfSpace3 := ⟨⟨z.base.re + a, z.base.im + b⟩, z.height + c, hc⟩
    have hw : w ∈ toEuclidean ⁻¹' W := by
      refine hball (Metric.mem_ball.2 ?_)
      have hd : dist w.toEuclidean z.toEuclidean ^ 2 ≤ δ ^ 2 := by
        rw [sq_dist_toEuclidean]; simpa [w] using habc
      nlinarith [dist_nonneg (x := w.toEuclidean) (y := z.toEuclidean),
        min_le_left (ε / 2) (z.height / 2)]
    have e := sq_dist_mul_eq_of_dist_eq _ _ (h w hw)
    rw [sq_dist_toEuclidean, sq_dist_toEuclidean] at e
    simp [w] at e
    refine mul_right_cancel₀ hc.ne' ?_
    linear_combination e
  have hz' : δ ≤ z.height / 2 := min_le_right _ _
  have e0 := key 0 0 0 (by simp; positivity) (by linarith [z.height_pos])
  have e1 := key 0 0 δ (by simp) (by linarith [z.height_pos])
  have e2 := key 0 0 (-δ) (by simp) (by linarith [z.height_pos])
  have e3 := key δ 0 0 (by simp) (by linarith [z.height_pos])
  have e4 := key 0 δ 0 (by simp) (by linarith [z.height_pos])
  have hh : x.height = y.height := by
    have : δ ^ 2 * (y.height - x.height) = 0 := by linear_combination (e1 + e2 - 2 * e0) / 2
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have hy := y.height_pos.ne'
  rw [hh] at e0 e3 e4
  have e0' := mul_right_cancel₀ hy e0
  have e3' := mul_right_cancel₀ hy e3
  have e4' := mul_right_cancel₀ hy e4
  ext1
  · refine Complex.ext (mul_left_cancel₀ hδ0.ne' ?_) (mul_left_cancel₀ hδ0.ne' ?_)
    · linear_combination (e0' - e3') / 2
    · linear_combination (e0' - e4') / 2
  · exact hh

/-- Two isometries that agree on an open set agree. -/
theorem isometry_eq_of_eqOn {f g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} {V : Set UpperHalfSpace3}
    (hV : IsOpen V) (hne : V.Nonempty) (h : Set.EqOn f g V) : f = g :=
  IsometryEquiv.ext fun p => eq_of_dist_eqOn (f.toHomeomorph.isOpenMap _ hV) (hne.image _) (by
    rintro _ ⟨q, hq, rfl⟩
    show dist (f p) (f q) = dist (g p) (f q)
    rw [f.isometry.dist_eq, h hq, g.isometry.dist_eq])

end Canon.UpperHalfSpace3

end
