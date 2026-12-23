import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar

/-!
# Maps along the curves of a field with constant derivative

Where a field is carried by a map to a constant vector, the map changes linearly along the curves
of the field, as long as the line itself keeps the curve there.

## Main results

* `Canon.hasDerivAt_map_curve`: the derivative of a map along a curve of a field.
* `Canon.map_curve_eq_add_smul`: linear change, by continuation.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {γ : ℝ → M} {G : M → F} {v : F}

/-- The derivative of a map along a curve of a field is the image of the field. -/
theorem hasDerivAt_map_curve (hγ : IsMIntegralCurve γ X) {t : ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) G (γ t))
    (hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G (γ t) (X (γ t)) = v) :
    HasDerivAt (fun s => G (γ s)) v t := by
  let A : ℝ →L[ℝ] F := (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G (γ t)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from X (γ t)))
  have h : HasFDerivAt (fun s => G (γ s)) A t := (hG.hasMFDerivAt.comp t (hγ t)).hasFDerivAt
  refine h.hasDerivAt.congr_deriv ?_
  exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G (γ t)) (one_smul ℝ (X (γ t)))).trans hv

/-- A map carries a curve of a field to a line over an interval, when the field goes to the
velocity of the line on an open set and the curve lies there wherever it is over the line. -/
theorem map_curve_eq_add_smul (hγ : IsMIntegralCurve γ X) (hG : Continuous G) {V : Set M}
    (hV : IsOpen V)
    (hd : ∀ y ∈ V, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) G y ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G y (X y) = v)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hmem : ∀ t ∈ Icc a b, G (γ t) = G (γ t₀) + (t - t₀) • v → γ t ∈ V) :
    ∀ t ∈ Icc a b, G (γ t) = G (γ t₀) + (t - t₀) • v := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  set S : Set (Icc a b) := {t | G (γ t) = G (γ t₀) + ((t : ℝ) - t₀) • v}
  have hcl : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  have hop : IsOpen S := isOpen_iff_mem_nhds.2 fun t ht => by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (hγc.continuousAt.preimage_mem_nhds (hV.mem_nhds (hmem t t.2 ht)))
    refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (t : ℝ) hr)) fun s hs => ?_
    have hder : ∀ u ∈ Metric.ball (t : ℝ) r,
        HasDerivWithinAt (fun u => G (γ u) - (u - t₀) • v) 0 (Metric.ball (t : ℝ) r) u := by
      intro u hu
      obtain ⟨h₁, h₂⟩ := hd _ (hball hu)
      simpa using ((hasDerivAt_map_curve hγ h₁ h₂).fun_sub
        (((hasDerivAt_id' u).sub_const t₀).smul_const v)).hasDerivWithinAt
    have h := (convex_ball (t : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder
      (fun u _ => by simp) (Metric.mem_ball_self hr) hs
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    show G (γ s) = G (γ t₀) + ((s : ℝ) - t₀) • v
    rw [← sub_eq_iff_eq_add, h, sub_eq_iff_eq_add]
    exact ht
  have huniv := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨t₀, ht₀⟩, by simp [S]⟩
  exact fun t ht => (huniv ▸ mem_univ (⟨t, ht⟩ : Icc a b) : (⟨t, ht⟩ : Icc a b) ∈ S)

end Canon
