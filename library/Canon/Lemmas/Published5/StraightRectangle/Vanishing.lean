/-
Smooth functions that vanish at a marked point of the strip, in the coordinates of this point.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.Settled
import Canon.Lemmas.Published5.StraightRectangle.Ends

/-!
# Functions that vanish at a marked point

## Main results

* `Published5.StraightRectangle.endLimit_exp_mul`: a function that decays at the rate `2 κ` may be
  multiplied by a function growing at the rate `κ`.
* `Published5.StraightRectangle.endLimit_of_eq_zero`: smooth functions that vanish at a marked point
  decay faster there than the square root of the distance.
-/

open scoped ContDiff Real Topology
open Set Filter Complex FloerAnalysis FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs
open FloerAnalysis.Transverse (endMap endMap_apply endMap_mem_strip endMap_endMap
  halfStrip_subset_strip)

noncomputable section

namespace Published5.StraightRectangle

universe u

/-- A function whose derivatives all decay at the rate `κ` keeps bounded derivatives when it is
multiplied by `exp (κ t)`. -/
theorem hasUniformDerivBounds_exp_smul {κ T : ℝ} (n : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → G},
      ContDiffOn ℝ ∞ f (halfStrip T) →
      (∀ j : ℕ, ∃ C : ℝ, ∀ p ∈ halfStrip T,
        ‖iteratedFDerivWithin ℝ j f (halfStrip T) p‖ ≤ C * Real.exp (-κ * p.2)) →
      HasUniformDerivBounds n (fun _ : Unit => fun p => Real.exp (κ * p.2) • f p)
        (halfStrip T) := by
  have hu := uniqueDiffOn_halfStrip T
  have hexp : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.exp (κ * p.2) := by fun_prop
  have h0 : ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → G},
      (∀ j : ℕ, ∃ C : ℝ, ∀ p ∈ halfStrip T,
        ‖iteratedFDerivWithin ℝ j f (halfStrip T) p‖ ≤ C * Real.exp (-κ * p.2)) →
      ∃ C : ℝ, ∀ p ∈ halfStrip T, ‖Real.exp (κ * p.2) • f p‖ ≤ C := fun h => by
    obtain ⟨C, hC⟩ := h 0
    refine ⟨C, fun p hp => ?_⟩
    have h1 := hC p hp
    rw [norm_iteratedFDerivWithin_zero] at h1
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    simp
  induction n with
  | zero =>
    intro G _ _ f hf h
    obtain ⟨C, hC⟩ := h0 h
    refine ⟨fun _ => (hexp.contDiffOn.smul hf).of_le (by simp), fun j hj => ⟨C, fun _ p hp => ?_⟩⟩
    obtain rfl : j = 0 := by simpa using hj
    rw [norm_iteratedFDerivWithin_zero]
    exact hC p hp
  | succ n ih =>
    intro G _ _ f hf h
    obtain ⟨C, hC⟩ := h0 h
    push_cast
    refine HasUniformDerivBounds.of_fderivWithin hu (fun _ p hp => hC p hp)
      (fun _ => (hexp.contDiffOn.smul hf).differentiableOn (by simp)) ?_
    have h1 := (ih hf h).clm_comp (κ • ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) G
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) hu
    have h2 := ih (hf.fderivWithin hu (by simp)) fun j => (h (j + 1)).imp fun C hC p hp =>
      (norm_iteratedFDerivWithin_fderivWithin hu hp).trans_le (hC p hp)
    refine (h1.add h2 hu).congr fun _ p hp => ?_
    have hd : HasFDerivAt (fun p : ℝ × ℝ => Real.exp (κ * p.2))
        ((κ * Real.exp (κ * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul κ).exp).congr_fderiv ?_
      ext <;> simp [mul_comm]
    have h3 : fderivWithin ℝ (fun p => Real.exp (κ * p.2) • f p) (halfStrip T) p = _ :=
      (hd.hasFDerivWithinAt.smul
        ((hf.differentiableOn (by simp)) p hp).hasFDerivWithinAt).fderivWithin (hu p hp)
    refine h3.trans (ContinuousLinearMap.ext fun v => ?_)
    show Real.exp (κ * p.2) • fderivWithin ℝ f (halfStrip T) p v +
      ((κ * Real.exp (κ * p.2)) * v.2) • f p = κ • v.2 • Real.exp (κ * p.2) • f p +
        Real.exp (κ * p.2) • fderivWithin ℝ f (halfStrip T) p v
    module

/-- **Products with a growing exponential.**  A function that tends to zero at the rate `2 κ` may be
multiplied by `exp (κ t)`. -/
theorem endLimit_exp_mul {f : ℝ × ℝ → ℂ} {σ : ℤˣ} {κ C T₀ : ℝ} (hκ : 0 < κ)
    (hf : EndLimit f (fun _ => 0) σ) (hC : ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 →
      ‖f p‖ ≤ C * Real.exp (-(2 * κ) * (((σ : ℤ) : ℝ) * p.2))) :
    EndLimit (fun p => (Real.exp (κ * (((σ : ℤ) : ℝ) * p.2)) : ℂ) * f p) (fun _ => 0) σ := by
  obtain ⟨T, -, -, hT₀, hT0, -, -, hb, -⟩ := hf.exists_bounds_ge T₀
  have hes : ∀ p : ℝ × ℝ, ((σ : ℤ) : ℝ) * (endMap σ p).2 = p.2 := fun p => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply]
  have h0 : ∀ p ∈ halfStrip T, ‖(f ∘ endMap σ) p‖ ≤ C * Real.exp (-(2 * κ) * p.2) := fun p hp => by
    have h1 := hC (endMap σ p) (endMap_mem_strip σ (halfStrip_subset_strip T hp))
      (by rw [hes]; exact hT₀.trans hp.2)
    rwa [hes] at h1
  have hdec : ∀ j : ℕ, ∃ D : ℝ, ∀ p ∈ halfStrip T,
      ‖iteratedFDerivWithin ℝ j (f ∘ endMap σ) (halfStrip T) p‖ ≤ D * Real.exp (-κ * p.2) := by
    intro j
    obtain ⟨D, -, hD⟩ := exists_iteratedFDerivWithin_exp_decay hb (δ := 2 * κ) (by positivity)
      (C := C * Real.exp (-(2 * κ) * T)) (fun p hp => (h0 p hp).trans_eq (by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring)) j
    refine ⟨D * Real.exp (κ * T), fun p hp => (hD p hp).trans_eq ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e : ∀ p, (Real.exp (κ * (((σ : ℤ) : ℝ) * (endMap σ p).2)) : ℂ) * f (endMap σ p) =
      Real.exp (κ * p.2) • (f ∘ endMap σ) p := fun p => by
    rw [hes, real_smul]
    rfl
  refine ⟨contDiffOn_const, T, κ, C, hκ, hasBoundedDerivs_of_uniformBounds
    ⟨fun _ => ?_, fun j _ => ?_⟩, fun p hp => ?_⟩
  · exact contDiffOn_infty.2 fun n => ((hasUniformDerivBounds_exp_smul n hb.1 hdec).1 ()).congr
      fun p _ => e p
  · obtain ⟨D, hD⟩ := (hasUniformDerivBounds_exp_smul j hb.1 hdec).2 j le_rfl
    exact ⟨D, fun _ p hp => (congrArg norm
      (iteratedFDerivWithin_congr (fun p _ => e p) hp j)).trans_le (hD () p hp)⟩
  · rw [sub_zero, e, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (h0 p hp) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring

/-- The distance from the marked point is at most a multiple of `exp (π τ)`. -/
theorem exists_norm_cornerPoint_le : ∃ C T : ℝ, ∀ q : ℝ × ℝ, q.2 ≤ -T →
    ‖cornerPoint q‖ ≤ C * Real.exp (π * q.2) := by
  obtain ⟨Z, M, hZ, hZ0, -, -, heq⟩ := exists_cornerFunctions
  obtain ⟨K, t, ht, hK⟩ := ((hZ.contDiffAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self one_pos))).of_le (m := 1) (by simp)).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨‖equivRealProdCLM.toContinuousLinearMap‖ * K, max 1 (1 - Real.log δ), fun q hq => ?_⟩
  have hq1 : q.2 ≤ -1 := hq.trans (neg_le_neg (le_max_left _ _))
  have hq2 : q.2 ≤ -(1 - Real.log δ) := hq.trans (neg_le_neg (le_max_right _ _))
  have hn : ‖(halfPlanePoint q)⁻¹‖ = Real.exp (π * q.2) := by
    rw [norm_inv, norm_halfPlanePoint, ← Real.exp_neg, neg_neg]
  have hmem : (halfPlanePoint q)⁻¹ ∈ t := hball (by
    rw [mem_ball_zero_iff, hn, ← Real.lt_log_iff_exp_lt hδ]
    nlinarith [Real.pi_gt_three])
  rw [(heq q (by linarith)).1, ← hn, mul_assoc]
  refine (equivRealProdCLM.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have := hK.dist_le_mul _ hmem 0 (mem_of_mem_nhds ht)
  rwa [hZ0, dist_zero_right, dist_zero_right] at this

/-- Smooth functions on the strip in the coordinates of the marked point. -/
theorem endLimit_comp_cornerPoint {G : ℝ × ℝ → ℂ} (hG : ContDiffOn ℝ ∞ G strip) :
    EndLimit (fun q => G (cornerPoint q)) (fun _ => G 0) (-1) := by
  refine (FloerTheory.RectangleSigns.endLimit_comp_within (Φ := G) (T₀ := 1)
    (endLimit_cornerPoint.comp_contDiff contDiff_fst) (fun q hq ht => ?_)
    (endLimit_cornerPoint.comp_contDiff contDiff_snd) isOpen_univ hG fun _ _ => mem_univ _)
  exact (cornerPoint_mem hq (by simp at ht; linarith)).1.1.1

/-- **Functions that vanish at the marked point** decay faster there than the weight. -/
theorem endLimit_of_eq_zero {G : ℝ × ℝ → ℂ} (hG : ContDiffOn ℝ ∞ G strip) (h0 : G 0 = 0) :
    EndLimit (fun q => ((Real.exp (π / 2 * q.2))⁻¹ : ℝ) * G (cornerPoint q)) (fun _ => 0) (-1) := by
  have h1 := (endLimit_comp_cornerPoint hG).congr_limit (m := fun _ => 0) fun _ _ => h0.symm
  obtain ⟨C, T, hC⟩ := exists_norm_cornerPoint_le
  have h0s : (0 : ℝ × ℝ) ∈ strip := ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩
  obtain ⟨K, t, ht', hK⟩ := ((hG 0 h0s).of_le (m := 1) (by simp)).exists_lipschitzOnWith
    ((convex_Icc (0 : ℝ) 1).prod convex_univ)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ht'
  obtain ⟨R, hR⟩ := exists_forall_norm_cornerPoint_lt hδ
  refine (endLimit_exp_mul (κ := π / 2) (C := K * C) (T₀ := max T (max R 1)) (by positivity) h1
    fun q hq ht => ?_).congr (T₀ := 0) fun q _ _ => ?_
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at ht ⊢
    have hqT : q.2 ≤ -T := by linarith [le_max_left T (max R 1)]
    have hqR : q.2 ≤ -R := by linarith [le_max_right T (max R 1), le_max_left R 1]
    have hq1 : q.2 < 0 := by linarith [le_max_right T (max R 1), le_max_right R 1]
    have hmem : cornerPoint q ∈ t := hball ⟨mem_ball_zero_iff.2 (hR q hqR),
      (cornerPoint_mem hq hq1).1.1⟩
    have h2 := hK.dist_le_mul _ hmem 0 (mem_of_mem_nhdsWithin h0s ht')
    rw [h0, dist_zero_right, dist_zero_right] at h2
    refine (h2.trans (mul_le_mul_of_nonneg_left (hC q hqT) K.2)).trans_eq ?_
    rw [mul_assoc]
    congr 3
    ring
  · rw [← Real.exp_neg]
    congr 3
    simp

end Published5.StraightRectangle

end
