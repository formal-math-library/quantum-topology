/-
The jump of the linking integral of a component of a tangle with its push-off, when the depth
of the push-off passes the depth of a crossing of the component with itself.
-/
import Canon.Lemmas.Tangle.BoardDepth
import Canon.Lemmas.Tangle.PushJump
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula

/-!
# The jump of the depth linking integral at a crossing

The linking integral `TangleB.depthLinking T κ h` of a component of a tangle with its push-off by
`h` towards the viewer is locally constant in `h` as long as no point of the component lies at
the depth `h` in front of another one.  This file computes its jump when `h` passes the depth
`d` of one transversal crossing of the component with itself: the integral at a smaller depth
exceeds the integral at a larger depth by `4π` times the sign of the determinant of the
projected velocities of the two branches, the branch in front first.

## Main results

* `TangleB.det3_viewer`: the determinant of two vectors and the direction `(0, -1, 0)` of the
  viewer is the determinant of their projections.
* `TangleB.depthLinking_sub_eq`: the jump.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The determinant of two vectors of space and the vector `(0, -1, 0)` pointing to the viewer
is the determinant of the projections of the two vectors to the plane of the diagram. -/
theorem det3_viewer (A B : ℝ × ℝ × ℝ) :
    GaussLinking.det3 A B (0, -1, 0) = det2 (proj A) (proj B) := by
  simp only [GaussLinking.det3, det2, proj]
  ring

/-- **The jump of the depth linking integral at a crossing.** If between the depths
`h₁ < d < h₂` the component `κ` of a tangle has exactly one pair of points one in front of the
other, of depth `d`, at the parameters `s₀` (front) and `t₀` (back), and its two branches are
transversal in the projection, then the linking integral of the component with its push-off by
`h₁` exceeds that with its push-off by `h₂` by `4π` times the sign of the determinant of the
projected velocities, front first. -/
theorem depthLinking_sub_eq (T : TangleB a c) (κ : Fin a ⊕ Fin c) {d h₁ h₂ s₀ t₀ : ℝ}
    (hh₁ : 0 < h₁) (h₁d : h₁ < d) (hd₂ : d < h₂) (hs₀ : s₀ ∈ familyDomain κ)
    (ht₀ : t₀ ∈ familyDomain κ)
    (hpair : T.comp κ s₀ = T.comp κ t₀ + d • ((0, -1, 0) : ℝ × ℝ × ℝ))
    (honly : ∀ h ∈ Icc h₁ h₂, ∀ s ∈ familyDomain κ, ∀ t ∈ familyDomain κ,
      T.comp κ s = T.comp κ t + h • ((0, -1, 0) : ℝ × ℝ × ℝ) →
        T.comp κ s = T.comp κ s₀ ∧ T.comp κ t = T.comp κ t₀)
    (hD : det2 (proj (deriv (T.comp κ) s₀)) (proj (deriv (T.comp κ) t₀)) ≠ 0) :
    T.depthLinking κ h₁ - T.depthLinking κ h₂ =
      4 * Real.pi * Real.sign (det2 (proj (deriv (T.comp κ) s₀)) (proj (deriv (T.comp κ) t₀))) := by
  cases κ with
  | inl i =>
    exact T.depthLinking_inl_sub_eq i hh₁ h₁d hd₂ hs₀ ht₀ hpair
      (fun h hh s hs t ht hst => by
        obtain ⟨e1, e2⟩ := honly h hh s hs t ht hst
        exact ⟨(T.arc_injective i i s hs s₀ hs₀ e1).2, (T.arc_injective i i t ht t₀ ht₀ e2).2⟩)
      hD
  | inr j =>
    have hC : ContDiff ℝ 2 fun p : ℝ × ℝ => T.circle j p.2 :=
      (contDiff_infty.1 (T.circle_contDiff j) 2).comp contDiff_snd
    have hd1 : deriv (fun t => T.circle j t + (d - 0) • ((0, -1, 0) : ℝ × ℝ × ℝ)) t₀ =
        deriv (T.circle j) t₀ := deriv_add_const _
    have hd2 : deriv (fun _ : ℝ => T.circle j s₀) 0 = 0 := deriv_const _ _
    have hd3 : deriv (fun v : ℝ => T.circle j t₀ + (d - v) • ((0, -1, 0) : ℝ × ℝ × ℝ)) 0 =
        -((0, -1, 0) : ℝ × ℝ × ℝ) := by
      have h1 : HasDerivAt (fun v : ℝ => d - v) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub d
      have h2 := (h1.smul_const ((0, -1, 0) : ℝ × ℝ × ℝ)).const_add (T.circle j t₀)
      rw [h2.deriv, neg_one_smul]
    have hw : (0 : ℝ × ℝ × ℝ) - -((0, -1, 0) : ℝ × ℝ × ℝ) = (0, -1, 0) := by simp
    have key := GaussLinking.gaussLinking_jump (c₁ := fun _ s => T.circle j s)
      (c₂ := fun v t => T.circle j t + (d - v) • ((0, -1, 0) : ℝ × ℝ × ℝ)) (T := 1)
      (a := d - h₂) (b := d - h₁) (s₀ := s₀) (t₀ := t₀) one_pos (by linarith) (by linarith) hC
      (hC.add ((contDiff_const.sub contDiff_fst).smul contDiff_const))
      (fun _ s => T.circle_periodic j s) (fun v t => by rw [T.circle_periodic j t])
      (show T.circle j s₀ = T.circle j t₀ + (d - 0) • ((0, -1, 0) : ℝ × ℝ × ℝ) by
        rw [sub_zero]
        exact hpair)
      (fun v hv s t hst => by
        obtain ⟨e1, e2⟩ := honly (d - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ s (mem_univ s)
          t (mem_univ t) hst
        obtain ⟨-, m, hm⟩ := T.circle_eq_imp e1
        obtain ⟨-, n, hn⟩ := T.circle_eq_imp e2
        refine ⟨?_, ⟨m, by linarith⟩, ⟨n, by linarith⟩⟩
        have e3 : T.circle j t + (d - v) • ((0, -1, 0) : ℝ × ℝ × ℝ) =
            T.circle j t + d • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
          have hp : T.circle j s₀ = T.circle j t₀ + d • ((0, -1, 0) : ℝ × ℝ × ℝ) := hpair
          have e2' : T.circle j t = T.circle j t₀ := e2
          have e1' : T.circle j s = T.circle j s₀ := e1
          rw [← hst, e1', hp, e2']
        have e4 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (add_left_cancel e3)
        simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_neg, mul_one, neg_inj] at e4
        linarith)
      (by
        simp only [hd1, hd2, hd3, hw]
        rwa [det3_viewer])
    simp only [hd1, hd2, hd3, hw, det3_viewer, sub_sub_cancel] at key
    exact key

end TangleB
