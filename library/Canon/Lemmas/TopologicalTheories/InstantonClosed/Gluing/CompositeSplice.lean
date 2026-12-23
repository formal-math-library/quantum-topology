/-
A solution of interpolating data spliced to a solution of the reversed data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenSplice
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionData

/-!
# Composite solutions, spliced

A solution of interpolating data followed by one of the reversed data is spliced at the time `0`
of the start of the contraction, where the frame and the perturbation are those of the middle
choice.  The spliced path solves the equation there up to an error which is exponentially small
in the length.

## Main results

* `FarTopology.InstantonClosed.exists_norm_compositePreglue_defect_le`: the bound on the defect.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π)

/-- At the time of splicing the equation of the composite is that of the middle perturbation. -/
theorem pathField_contraction_zero_near {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
    {F : ℝ → ℝ → OrientedFrame o} (hFl : ∀ t ≤ 0, F 0 t = H.frame (t + T))
    (hFr : ∀ t, 0 ≤ t → F 0 t = K.frame (t - T)) (hc : c 0 = 0) {t : ℝ} (ht : |t| < T - 1)
    (A : Form M) :
    pathField e (F 0) (contractionGradient H K T c 0) t A = vectorField P' π' A := by
  obtain ⟨hl, hr⟩ := abs_lt.1 ht
  rcases lt_trichotomy t 0 with h | h | h
  · rw [pathField_contraction_zero_of_neg H K hFl hc h, flowField_of_one_lt H (by linarith)]
  · subst h
    rw [pathField_congr (F' := fun s => H.frame (s + T)) (G' := fun s => H.baseGradient (s + T))
      (((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).and
        (eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num))).mono fun s hs => by
          rcases le_total s 0 with hs0 | hs0
          · exact hFl s hs0
          · rw [hFr s hs0, K.frame_left _ (by linarith [hs.1]),
              H.frame_right _ (by linarith [hs.1])])
      (by rw [contractionGradient_zero H K hc]; funext B; simp [concatGradient]),
      ← flowField_of_one_lt H (t := T) (by linarith) A, ← pathField_homotopy]
    have hv : pathVelocity e (fun s => H.frame (s + T)) 0 = pathVelocity e H.frame T := by
      funext x
      rw [pathVelocity, pathVelocity, zero_add]
      congr 2
      funext a b
      rw [deriv_comp_add_const (fun s => e.transition (H.frame s) x a b) T 0, zero_add]
    simp only [pathField, pathGradient, hv, zero_add]
  · rw [pathField_contraction_zero_of_pos H K hFr hc h, flowField_of_neg K (by linarith)]

/-- **A composite solution, spliced.** The defect in the equation at the start of the contraction
is exponentially small in the length, uniformly in the contraction. -/
theorem exists_norm_compositePreglue_defect_le {α β γ : Form M} {A A' : ℝ → Form M}
    (hβ : β ∈ criticalSet P' π') (hA : H.IsFlowLine α β A) (hA' : K.IsFlowLine β γ A') :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ (T : ℝ) (F : ℝ → ℝ → OrientedFrame o) (c : ℝ → ℝ → ℕ → ℝ),
      3 ≤ T → (∀ t ≤ 0, F 0 t = H.frame (t + T)) → (∀ t, 0 ≤ t → F 0 t = K.frame (t - T)) →
      c 0 = 0 → ∀ t a x,
        ‖deriv (fun s => preglue β A A' T s a x) t -
          pathField e (F 0) (contractionGradient H K T c 0) t (preglue β A A' T t) a x‖ ≤
            C * Real.exp (-δ * T) := by
  have := P.compactSpace
  obtain ⟨L, hL, hLd⟩ := exists_norm_deriv_le e e'
  obtain ⟨C₁, δ₁, hC₁, hδ₁, h₁⟩ := exists_isExpSmall_bounds hA.2.2.2.2
  obtain ⟨C₂, δ₂, hC₂, hδ₂, h₂⟩ := exists_isExpSmall_bounds hA'.2.2.2.1
  obtain ⟨C, δ, hC, hδ, h⟩ := exists_norm_preglueDefect_le_of_decay hβ hA.1 hA.2.1 hA'.1 hA'.2.1
    (C₁ := (L + 1) * C₁) (by positivity) hδ₁ hC₂ hδ₂ (fun s hs a x => by
      obtain ⟨u, v, w⟩ := h₁ s hs a x
      have hle : C₁ * Real.exp (-δ₁ * |s|) ≤ (L + 1) * C₁ * Real.exp (-δ₁ * |s|) := by
        gcongr
        nlinarith
      exact ⟨u.trans hle, fun c => (hLd _ _ x v c).trans (by
        nlinarith [mul_nonneg hC₁ (Real.exp_pos (-δ₁ * |s|)).le]), w.trans hle⟩) h₂
  refine ⟨C, δ, hδ, fun T F c hT hFl hFr hc t a x => ?_⟩
  have h0 : 0 ≤ C * Real.exp (-δ * T) := mul_nonneg hC (Real.exp_pos _).le
  rcases lt_or_ge t (-1) with ht | ht
  · have he : (fun s => preglue β A A' T s a x) =ᶠ[𝓝 t] fun s => A (s + T) a x :=
      (eventually_lt_nhds ht).mono fun s hs => by simp only [preglue_of_le β A A' T hs.le]
    rw [he.deriv_eq, deriv_comp_add_const (f := fun s => A s a x),
      preglue_of_le β A A' T ht.le, pathField_contraction_zero_of_neg H K hFl hc (by linarith),
      hA.2.2.1 (t + T) a x, sub_self, norm_zero]
    exact h0
  rcases lt_or_ge 1 t with ht' | ht'
  · have he : (fun s => preglue β A A' T s a x) =ᶠ[𝓝 t] fun s => A' (s - T) a x :=
      (eventually_gt_nhds ht').mono fun s hs => by simp only [preglue_of_ge β A A' T hs.le]
    rw [he.deriv_eq, deriv_comp_sub_const (f := fun s => A' s a x),
      preglue_of_ge β A A' T ht'.le,
      pathField_contraction_zero_of_pos H K hFr hc (by linarith : (0 : ℝ) < t),
      hA'.2.2.1 (t - T) a x, sub_self, norm_zero]
    exact h0
  rw [pathField_contraction_zero_near H K hFl hFr hc
    (abs_lt.2 ⟨by linarith, by linarith⟩ : |t| < T - 1)]
  exact h T (by linarith) t (abs_le.2 ⟨ht, ht'⟩) a x

end FarTopology.InstantonClosed
