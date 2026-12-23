/-
Standard solutions rescaled at a point in time.
-/
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Harnack
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.ScalarBounds

/-!
# Rescaled standard solutions

At a time `t` a standard solution seen at the scale `Q` is a flow on `[-Q t, 0]` of complete
metrics of non-negative curvature along which `(s + Q t) R` does not decrease. Where `R` is large
the time that has passed is long at that scale, as `R` is bounded for a definite time.

* `Riemannian.IsStandardSolution.exists_rescaled`: the rescaled flow.
* `Riemannian.IsStandardSolution.exists_pos_scal_le_of_le`: `R` is bounded for a definite time.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

set_option maxSynthPendingDepth 3

namespace Riemannian.IsStandardSolution

open Coord StandardCap

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T : ℝ}

/-- **The rescaled flow.** -/
theorem exists_rescaled (h : IsStandardSolution G T) {t Q : ℝ} (ht0 : 0 < t) (ht : t < T)
    (hQ : 0 < Q) :
    ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : Space 3 => TangentSpace (𝓡 3) x),
      IsRicciFlowOn g (Icc (-(Q * t)) 0) ∧
      (∀ s ∈ Icc (-(Q * t)) 0, IsComplete (g s) ∧
        KappaSolutions.HasNonnegSectionalCurvature (g s) ∧
        ∃ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
            (fun x : Space 3 => TangentSpace (𝓡 3) x),
          (∀ x, g₀.inner x = G (t + s / Q) x) ∧ g s = scaleMetric g₀ Q ∧
          ∀ y, Global.scal (g s) y = scal (G (t + s / Q)) y / Q) ∧
      ∀ y, ∀ s ∈ Icc (-(Q * t)) 0,
        Global.scal (g s) y * (s + Q * t) ≤ Global.scal (g 0) y * (Q * t) := by
  obtain ⟨g, hg, hgG⟩ := h.exists_isRicciFlowOn
  have hmem : ∀ s ∈ Icc (-(Q * t)) 0, t + s / Q ∈ Icc 0 t := fun s hs => by
    constructor
    · have h1 : -t ≤ s / Q := by
        rw [le_div_iff₀ hQ]
        linarith [hs.1]
      linarith
    · linarith [div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le]
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht
  obtain ⟨K, hK⟩ := h.bounded t ht 0
  obtain ⟨Λ, hΛ, hexh⟩ := exists_exhaustion K t
  have hne : -(Q * t) < 0 := neg_neg_of_pos (mul_pos hQ ht0)
  refine ⟨fun s => scaleMetric (g (t + s / Q)) Q, ?_, fun s hs => ?_, fun y s hs => ?_⟩
  · have h1 := ((hg.comp_sub (-t)).rescale (inv_pos.2 hQ)).mono (J := Icc (-(Q * t)) 0)
      (fun s hs => by
        simp only [mem_preimage, sub_neg_eq_add, inv_mul_eq_div, add_comm (s / Q)]
        exact hsub (hmem s hs))
      ordConnected_Icc
      (nontrivial_of_mem_mem_ne (left_mem_Icc.2 hne.le) (right_mem_Icc.2 hne.le) hne.ne)
    simpa only [inv_inv, sub_neg_eq_add, inv_mul_eq_div, add_comm _ t] using h1
  · have hu := hsub (hmem s hs)
    refine ⟨(isComplete_of_inner_eq (hgG _ hu) hΛ (hexh G T h ht hK _ (hmem s hs))).scaleMetric hQ,
      (h.hasNonnegSectionalCurvature hu (hgG _ hu)).scaleMetric hQ, g _, hgG _ hu, rfl, fun y => ?_⟩
    rw [Global.scal_scaleMetric hQ, (global_scal_eq_and_derivSq_eq (hgG _ hu) y).1, inv_mul_eq_div]
  · have hu := hmem s hs
    simp only [zero_div, add_zero, Global.scal_scaleMetric hQ,
      (global_scal_eq_and_derivSq_eq (hgG _ (hsub hu)) y).1,
      (global_scal_eq_and_derivSq_eq (hgG t (hsub ⟨ht0.le, le_rfl⟩)) y).1]
    have h1 := h.mul_scal_le_mul_scal hu.1 hu.2 ht y
    calc Q⁻¹ * scal (G (t + s / Q)) y * (s + Q * t)
        = (t + s / Q) * scal (G (t + s / Q)) y := by
          field_simp
          ring
      _ ≤ t * scal (G t) y := h1
      _ = Q⁻¹ * scal (G t) y * (Q * t) := by field_simp

/-- **For a definite time the curvature is bounded**, by a bound and for a time that are the same
for all standard solutions. -/
theorem exists_pos_scal_le_of_le :
    ∃ B t₀ : ℝ, 0 < B ∧ 0 < t₀ ∧ ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → ∀ t ∈ Ico 0 T, t ≤ t₀ → ∀ y, scal (G t) y ≤ B := by
  obtain ⟨C, hC⟩ := exists_derivSq_capCoord_le (n := 3) 0
  set R₀ := √(81 * max C 1)
  have hR₀ : 0 < R₀ := Real.sqrt_pos.2 (by positivity)
  have hcap : ∀ y : Space 3, scal capCoord y ≤ R₀ := fun y => by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    refine (sq_scal_le_derivSq_zero isMetricOn_capCoord (mem_univ y)).trans ?_
    push_cast
    linarith [hC y, le_max_left C 1]
  refine ⟨2 * R₀, (2 * R₀)⁻¹, by positivity, by positivity, fun G T h t ht htle y => ?_⟩
  have hRt : R₀ * t ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left htle hR₀.le).trans (le_of_eq ?_)
    field_simp
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [h.initial]
    linarith [hcap y]
  obtain ⟨K, hK⟩ := h.bounded t ht.2 0
  have hbd : ∀ s ∈ Icc 0 t, ∀ z, scal (G s) z ≤ √(81 * K) := fun s hs z => by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    refine (sq_scal_le_derivSq_zero (h.isFlowOn.isMetricOn s) (mem_univ z)).trans ?_
    push_cast
    linarith [hK s hs z]
  -- the Laplacian of the exhaustion
  obtain ⟨L₀, hL₀⟩ : ∃ L₀, ∀ s ∈ Icc 0 t, ∀ z, lap (G s) radius z ≤ L₀ := by
    obtain ⟨A, hA⟩ := h.exists_bound_ricComp ht.2 0
    obtain ⟨A₁, hA₁⟩ := h.exists_bound_ricComp ht.2 1
    exact ⟨_, fun s hs z => (le_abs_self _).trans
      (h.exhaustion_bounds h0 ht.2 z (fun r hr => hA r hr z) (fun r hr => hA₁ r hr z) hs).2⟩
  refine ((h.isFlowOn_Icc ht.2).scal_le_div h0
    (fun s hs => h.nonneg s ⟨hs.1, hs.2.trans_lt ht.2⟩) contDiff_radius radius_nonneg
    isCompact_radius_le hL₀ hbd hR₀.le (by linarith) (fun z => h.initial ▸ hcap z)
    (right_mem_Icc.2 h0.le) y).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Riemannian.IsStandardSolution
