/-
A trajectory spliced to a solution of interpolating data, on either side.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue

/-!
# Broken solutions of interpolating data, spliced

A trajectory followed by a solution of interpolating data, and a solution followed by a trajectory,
are spliced so that the solution keeps its time.  The splicing takes place where the data are
constant, so the spliced path solves the time dependent equation up to an error which is
exponentially small in the length.

## Main results

* `FarTopology.InstantonClosed.exists_norm_leftPreglue_defect_le`: trajectory, then solution.
* `FarTopology.InstantonClosed.exists_norm_rightPreglue_defect_le`: solution, then trajectory.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  {α β γ : Form M} {A A' : ℝ → Form M}

/-- **A trajectory spliced to a solution.** The defect in the time dependent equation is
exponentially small in the length. -/
theorem exists_norm_leftPreglue_defect_le (hβ : β ∈ criticalSet P π)
    (hA : InstantonFloer.Closed.IsFlowLine P π α β A) (hA' : H.IsFlowLine β γ A') :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ T, 3 ≤ T → ∀ t a x,
      ‖deriv (fun s => preglue β A A' T (s + T) a x) t -
        (matForm (H.frameVelocity t) (preglue β A A' T (t + T)) +
          starCurvature (H.frame t) (preglue β A A' T (t + T)) +
            H.gradient t (preglue β A A' T (t + T))) a x‖ ≤ C * Real.exp (-δ * T) := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, h₁⟩ := exists_isExpSmall_bounds hA.2.2.2.2
  obtain ⟨C₂, δ₂, hC₂, hδ₂, h₂⟩ := exists_isExpSmall_bounds hA'.2.2.2.1
  obtain ⟨C, δ, hC, hδ, h⟩ := exists_norm_preglueDefect_le_of_decay hβ hA.1 hA.2.1 hA'.1 hA'.2.1
    hC₁ hδ₁ hC₂ hδ₂ h₁ h₂
  refine ⟨C, δ, hδ, fun T hT t a x => ?_⟩
  rw [deriv_comp_add_const (f := fun s => preglue β A A' T s a x)]
  have h0 : 0 ≤ C * Real.exp (-δ * T) := mul_nonneg hC (Real.exp_pos _).le
  rcases lt_or_ge 1 (t + T) with ht | ht
  · have he : (fun s => preglue β A A' T s a x) =ᶠ[𝓝 (t + T)] fun s => A' (s - T) a x :=
      (eventually_gt_nhds ht).mono fun s hs => by simp only [preglue_of_ge β A A' T hs.le]
    rw [he.deriv_eq, deriv_comp_sub_const (f := fun s => A' s a x), add_sub_cancel_right,
      preglue_of_ge β A A' T ht.le, add_sub_cancel_right, hA'.2.2.1 t a x, sub_self, norm_zero]
    exact h0
  rw [flowField_of_neg H (by linarith)]
  rcases lt_or_ge (t + T) (-1) with ht' | ht'
  · have he : (fun s => preglue β A A' T s a x) =ᶠ[𝓝 (t + T)] fun s => A (s + T) a x :=
      (eventually_lt_nhds ht').mono fun s hs => by simp only [preglue_of_le β A A' T hs.le]
    rw [he.deriv_eq, deriv_comp_add_const (f := fun s => A s a x), preglue_of_le β A A' T ht'.le,
      hA.2.2.1 (t + T + T) a x, sub_self, norm_zero]
    exact h0
  · exact h T (by linarith) (t + T) (abs_le.2 ⟨ht', ht⟩) a x

/-- **A solution spliced to a trajectory.** The defect in the time dependent equation is
exponentially small in the length. -/
theorem exists_norm_rightPreglue_defect_le (hβ : β ∈ criticalSet P' π')
    (hA : H.IsFlowLine α β A) (hA' : InstantonFloer.Closed.IsFlowLine P' π' β γ A') :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ T, 3 ≤ T → ∀ t a x,
      ‖deriv (fun s => preglue β A A' T (s - T) a x) t -
        (matForm (H.frameVelocity t) (preglue β A A' T (t - T)) +
          starCurvature (H.frame t) (preglue β A A' T (t - T)) +
            H.gradient t (preglue β A A' T (t - T))) a x‖ ≤ C * Real.exp (-δ * T) := by
  have := P.compactSpace
  obtain ⟨K, hK, hKd⟩ := exists_norm_deriv_le e e'
  obtain ⟨C₁, δ₁, hC₁, hδ₁, h₁⟩ := exists_isExpSmall_bounds hA.2.2.2.2
  obtain ⟨C₂, δ₂, hC₂, hδ₂, h₂⟩ := exists_isExpSmall_bounds hA'.2.2.2.1
  obtain ⟨C, δ, hC, hδ, h⟩ := exists_norm_preglueDefect_le_of_decay hβ hA.1 hA.2.1 hA'.1 hA'.2.1
    (C₁ := (K + 1) * C₁) (by positivity) hδ₁ hC₂ hδ₂ (fun s hs a x => by
      obtain ⟨u, v, w⟩ := h₁ s hs a x
      have hle : C₁ * Real.exp (-δ₁ * |s|) ≤ (K + 1) * C₁ * Real.exp (-δ₁ * |s|) := by
        gcongr
        nlinarith
      exact ⟨u.trans hle, fun c => (hKd _ _ x v c).trans (by
        nlinarith [mul_nonneg hC₁ (Real.exp_pos (-δ₁ * |s|)).le]), w.trans hle⟩) h₂
  refine ⟨C, δ, hδ, fun T hT t a x => ?_⟩
  rw [deriv_comp_sub_const (f := fun s => preglue β A A' T s a x)]
  have h0 : 0 ≤ C * Real.exp (-δ * T) := mul_nonneg hC (Real.exp_pos _).le
  rcases lt_or_ge (t - T) (-1) with ht | ht
  · have he : (fun s => preglue β A A' T s a x) =ᶠ[𝓝 (t - T)] fun s => A (s + T) a x :=
      (eventually_lt_nhds ht).mono fun s hs => by simp only [preglue_of_le β A A' T hs.le]
    rw [he.deriv_eq, deriv_comp_add_const (f := fun s => A s a x), sub_add_cancel,
      preglue_of_le β A A' T ht.le, sub_add_cancel, hA.2.2.1 t a x, sub_self, norm_zero]
    exact h0
  rw [flowField_of_one_lt H (by linarith)]
  rcases lt_or_ge 1 (t - T) with ht' | ht'
  · have he : (fun s => preglue β A A' T s a x) =ᶠ[𝓝 (t - T)] fun s => A' (s - T) a x :=
      (eventually_gt_nhds ht').mono fun s hs => by simp only [preglue_of_ge β A A' T hs.le]
    rw [he.deriv_eq, deriv_comp_sub_const (f := fun s => A' s a x), preglue_of_ge β A A' T ht'.le,
      hA'.2.2.1 (t - T - T) a x, sub_self, norm_zero]
    exact h0
  · exact h T (by linarith) (t - T) (abs_le.2 ⟨ht, ht'⟩) a x

end FarTopology.InstantonClosed

end
