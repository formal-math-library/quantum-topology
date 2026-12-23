/-
Necks of holomorphic curves carry little energy and have small image.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.NeckGradient
import Canon.Lemmas.Symplectic.GromovCompactness.NeckPolar
import Canon.Lemmas.Symplectic.GromovCompactness.NeckStrip

/-!
# Necks of curves

On an annulus about a point of the edge or an interior point a curve of little energy has small
gradient against the distance from the centre; then it has little energy and small image, however
long the annulus is.  So nothing is lost between a bubble and the limit at which it sits.

## Main results

* `Symplectic.GromovCompactness.IsCurveSetting.exists_gradient_of_energy`: the gradient.
* `Symplectic.GromovCompactness.IsCurveSetting.exists_neck_of_gradient`: energy and image.
* `Symplectic.GromovCompactness.IsCurveSetting.exists_neck`: the middle of a neck of small energy.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace Symplectic.GromovCompactness

/-- An annulus grows with its outer and shrinks with its inner radius. -/
theorem neckAnnulus_subset {c : ℝ × ℝ} {r r' R R' : ℝ} (hr : r ≤ r') (hR : R' ≤ R) :
    neckAnnulus c r' R' ⊆ neckAnnulus c r R := fun z hz => by
  rw [mem_neckAnnulus] at hz ⊢
  exact ⟨hr.trans hz.1, hz.2.trans hR⟩

/-- An annulus with inner radius above the outer one is empty. -/
theorem neckAnnulus_eq_empty {c : ℝ × ℝ} {r R : ℝ} (h : R < r) : neckAnnulus c r R = ∅ :=
  eq_empty_of_forall_notMem fun z hz => by
    rw [mem_neckAnnulus] at hz
    linarith

/-- Polar coordinates about the two centres in the strip: the constants, the points reached, the
part of the strip they fill, and the two sides. -/
theorem exists_polar_neck {p : ℝ × ℝ} (hp : p = (0, 0) ∨ p = (1 / 2, 0)) :
    ∃ κ θ₀ : ℝ, 0 < κ ∧ κ ≤ 2 * π ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w ≠ p →
        ∃ x, x.1 ∈ Icc (0 : ℝ) 1 ∧ polarMap p κ θ₀ x = w) ∧
      (∀ x : ℝ × ℝ, dist (polarMap p κ θ₀ x) p ≤ 1 / 4 →
        (x.1 ∈ Icc (0 : ℝ) 1 → polarMap p κ θ₀ x ∈ Icc (0 : ℝ) 1 ×ˢ univ) ∧
        (x.1 ∈ Ioo (0 : ℝ) 1 → polarMap p κ θ₀ x ∈ Ioo (0 : ℝ) 1 ×ˢ univ)) ∧
      ((∀ t, polarMap p κ θ₀ (0, t) = polarMap p κ θ₀ (1, t)) ∨
        ∀ t, (polarMap p κ θ₀ (0, t)).1 = 0 ∧ (polarMap p κ θ₀ (1, t)).1 = 0) := by
  rcases hp with rfl | rfl
  · refine ⟨π, -(π / 2), Real.pi_pos, by linarith [Real.pi_pos],
      fun w hw hne => exists_polarMap_eq_right hne hw.1.1, fun x hx => ?_,
      Or.inr fun t => ⟨?_, ?_⟩⟩
    · rw [Prod.dist_eq, max_le_iff, Real.dist_eq, sub_zero, abs_le] at hx
      have hfst : (polarMap (0, 0) π (-(π / 2)) x).1 =
          Real.exp (-π * x.2) * Real.sin (π * x.1) := by
        simp [polarMap, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
      constructor <;> intro hx1 <;> refine ⟨⟨?_, by linarith [hx.1.2]⟩, mem_univ _⟩ <;> rw [hfst]
      · exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le hx1.1) (mul_le_of_le_one_right Real.pi_pos.le hx1.2))
      · exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos hx1.1) (mul_lt_of_lt_one_right Real.pi_pos hx1.2))
    · simp [polarMap]
    · simp [polarMap, show π + -(π / 2) = π / 2 by ring]
  · refine ⟨2 * π, 0, Real.two_pi_pos, le_rfl, fun w _ hne => exists_polarMap_eq_full hne,
      fun x hx => ?_, Or.inl fun t => by simp [polarMap]⟩
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at hx
    constructor <;> intro _ <;>
      refine ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, mem_univ _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The bounds on a neck about one of the two centres in the strip, from a bound on the product
of distance and derivative. -/
theorem IsCurveSetting.exists_neck_strip_of_gradient (h : IsCurveSetting L e Ω J) :
    ∃ ε₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Option ℕ) (D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X) (p : ℝ × ℝ)
      (ρ : ℝ), (p = (0, 0) ∨ p = (1 / 2, 0)) →
      IsHolomorphicOn L (J i) (Icc (0 : ℝ) 1 ×ˢ univ) D v →
      IsStripSolution L (∅ : Set X) (fun _ => J i) D v → 0 < ρ →
      neckAnnulus p ρ (1 / 4) ⊆ D → ∀ ε, 0 ≤ ε → ε ≤ ε₀ →
      (∀ x ∈ neckAnnulus p ρ (1 / 4) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
        dist x p * ‖fderivWithin ℝ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) x‖ ≤ ε) →
      (∀ x ∈ neckAnnulus p (2 * ρ) (1 / 8) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
        ∀ x' ∈ neckAnnulus p (2 * ρ) (1 / 8) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
          ‖e (v x') - e (v x)‖ ≤ C * ε) ∧
      energyOn Ω e (Icc (0 : ℝ) 1 ×ˢ univ) v (neckAnnulus p (2 * ρ) (1 / 8)) ≤
        ENNReal.ofReal (C * ε ^ 2) ∧
      ∀ σ > 0, energyOn Ω e (Icc (0 : ℝ) 1 ×ˢ univ) v
          (neckAnnulus p (2 * ρ * Real.exp (2 * π * σ)) (1 / (8 * Real.exp (2 * π * σ)))) ≤
        ENNReal.ofReal (C * ε ^ 2 / σ) := by
  have : CompactSpace X := ⟨h.compact⟩
  obtain ⟨ε₁, hε₁, C₁, hC₁, hneck⟩ := exists_neck_rect h.target h.family fun _ _ => rfl
  obtain ⟨Cb, hCb, hbd⟩ := h.exists_energy_bounds
  refine ⟨ε₁ / (4 * π), by positivity, max (C₁ * (4 * π)) (Cb * 4 * C₁ * (4 * π) ^ 2),
    le_max_of_le_left (by positivity), fun i D v p ρ hp hol hv hρ hA ε hε0 hε hgrad => ?_⟩
  set C := max (C₁ * (4 * π)) (Cb * 4 * C₁ * (4 * π) ^ 2)
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  rcases le_or_gt (1 / 4 : ℝ) (2 * ρ) with hsmall | hlarge
  · have h1 : neckAnnulus p (2 * ρ) (1 / 8) = ∅ := neckAnnulus_eq_empty (by linarith)
    refine ⟨fun x hx => by rw [h1] at hx; exact hx.1.elim, by rw [h1]; simp [energyOn], fun σ hσ => ?_⟩
    have hΛ : 1 ≤ Real.exp (2 * π * σ) := Real.one_le_exp (by positivity)
    rw [neckAnnulus_eq_empty]
    · simp [energyOn]
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_le_mul hΛ hΛ zero_le_one (by positivity)]
  obtain ⟨κ, θ₀, hκ, hκ', hsurj, hin, hside⟩ := exists_polar_neck hp
  set Φ := polarMap p κ θ₀ with hΦ
  set α := -Real.log (1 / 4) / κ with hα
  set β := -Real.log (2 * ρ) / κ with hβ
  have heα : Real.exp (-κ * α) = 1 / 4 := by
    rw [hα, show -κ * (-Real.log (1 / 4) / κ) = Real.log (1 / 4) by field_simp,
      Real.exp_log (by norm_num)]
  have heβ : Real.exp (-κ * β) = 2 * ρ := by
    rw [hβ, show -κ * (-Real.log (2 * ρ) / κ) = Real.log (2 * ρ) by field_simp,
      Real.exp_log (by positivity)]
  have hαβ : α < β := by
    have h1 : Real.exp (-κ * β) < Real.exp (-κ * α) := by rw [heα, heβ]; exact hlarge
    rw [Real.exp_lt_exp] at h1
    exact lt_of_mul_lt_mul_left (by linarith) hκ.le
  have hdist : ∀ x ∈ timeRect α β, Φ x ∈ neckAnnulus p ρ (1 / 4) := fun x hx => by
    obtain ⟨h1, h2⟩ := dist_polarMap (z₀ := p) (κ := κ) (θ₀ := θ₀) (p := x)
    have h3 : 2 * ρ ≤ Real.exp (-κ * x.2) :=
      heβ ▸ Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hx.2.2 hκ.le])
    have h4 : Real.exp (-κ * x.2) ≤ 1 / 4 :=
      heα ▸ Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hx.2.1 hκ.le])
    exact mem_neckAnnulus.2 ⟨by linarith, h1.trans h4⟩
  have hmem : MapsTo Φ (timeRect α β) (D ∩ S) := fun x hx =>
    ⟨hA (hdist x hx), (hin x (mem_neckAnnulus.1 (hdist x hx)).2).1 hx.1⟩
  have hedge : (∀ t, Φ (0, t) = Φ (1, t)) ∨ ∀ t ∈ Icc α β, v (Φ (0, t)) ∈ L ∧ v (Φ (1, t)) ∈ L :=
    hside.imp id fun hs t ht => by
      have key : ∀ s ∈ Icc (0 : ℝ) 1, (Φ (s, t)).1 = 0 → v (Φ (s, t)) ∈ L := fun s hs0 h0 => by
        rw [← Prod.mk.eta (p := Φ (s, t)), h0]
        refine hv.edge_zero _ ?_
        rw [← h0, Prod.mk.eta]
        exact (hmem ⟨hs0, ht⟩).1
      exact ⟨key 0 (left_mem_Icc.2 zero_le_one) (hs t).1,
        key 1 (right_mem_Icc.2 zero_le_one) (hs t).2⟩
  set F := e ∘ v ∘ Φ with hF
  have hFd : ContDiffOn ℝ ∞ F (timeRect α β) :=
    (hv.contDiffOn_embedding h.target.contMDiff).comp contDiff_polarMap.contDiffOn
      fun x hx => ⟨(hmem hx).2, (hmem hx).1⟩
  have hdiffS : ∀ z ∈ D ∩ S, DifferentiableWithinAt ℝ (e ∘ v) S z := fun z hz =>
    (differentiableWithinAt_inter (hv.isOpen.mem_nhds hz.1)).1
      (((hv.contDiffOn_embedding h.target.contMDiff).differentiableOn (by simp)) z ⟨hz.2, hz.1⟩)
  have hu : UniqueDiffOn ℝ (timeRect α β) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hαβ)
  have hder : ∀ x ∈ timeRect α β, ∀ d, rectDeriv F α β d x =
      fderivWithin ℝ (e ∘ v) S (Φ x) (fderiv ℝ Φ x d) := fun x hx d => by
    have hh : HasFDerivWithinAt F ((fderivWithin ℝ (e ∘ v) S (Φ x)).comp (fderiv ℝ Φ x))
        (timeRect α β) x :=
      (hdiffS _ (hmem hx)).hasFDerivWithinAt.comp x
        (((contDiff_polarMap (n := 1)).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        fun y hy => (hmem hy).2
    rw [rectDeriv, hh.fderivWithin (hu x hx)]
    rfl
  have hgr : ∀ x ∈ timeRect α β, ‖rectDeriv F α β (1, 0) x‖ ≤ 4 * π * ε ∧
      ‖rectDeriv F α β (0, 1) x‖ ≤ 4 * π * ε := fun x hx => by
    obtain ⟨h1, h2⟩ := norm_fderiv_polarMap_le (z₀ := p) (κ := κ) (θ₀ := θ₀) (p := x)
    rw [abs_of_pos hκ] at h1 h2
    have h3 := (dist_polarMap (z₀ := p) (κ := κ) (θ₀ := θ₀) (p := x)).2
    have h4 := hgrad (Φ x) ⟨hdist x hx, (hmem hx).2⟩
    have h5 : ∀ d, ‖fderiv ℝ Φ x d‖ ≤ κ * Real.exp (-κ * x.2) →
        ‖rectDeriv F α β d x‖ ≤ 4 * π * ε := fun d hd => by
      rw [hder x hx]
      calc ‖fderivWithin ℝ (e ∘ v) S (Φ x) (fderiv ℝ Φ x d)‖
          ≤ ‖fderivWithin ℝ (e ∘ v) S (Φ x)‖ * (2 * π * (2 * dist (Φ x) p)) := by
            refine (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (hd.trans ?_) (norm_nonneg _))
            exact mul_le_mul hκ' (by linarith) (Real.exp_pos _).le (by positivity)
        _ = 4 * π * (dist (Φ x) p * ‖fderivWithin ℝ (e ∘ v) S (Φ x)‖) := by ring
        _ ≤ 4 * π * ε := mul_le_mul_of_nonneg_left h4 (by positivity)
    exact ⟨h5 _ h1, h5 _ h2⟩
  obtain ⟨hosc, htot, hmid⟩ := hneck i D v hv p κ θ₀ α β hαβ hmem hedge (4 * π * ε)
    (by rw [le_div_iff₀ (by positivity)] at hε; linarith) hgr
  -- the energy of an annulus in the image of a shorter rectangle
  have hen : ∀ α' β', α ≤ α' → α' ≤ β' → β' ≤ β → ∀ a b, Real.exp (-κ * β') ≤ a →
      2 * b ≤ Real.exp (-κ * α') → ρ ≤ a → b ≤ 1 / 4 →
      energyOn Ω e S v (neckAnnulus p a b) ≤ ENNReal.ofReal
        (Cb * 4 * ∫ t in α'..β', ∫ s in (0 : ℝ)..1, rectGradSq F α β (s, t)) := by
    intro α' β' hα' hαβ' hβ' a b ha hb hρa hb4
    have hsub : neckAnnulus p a b ⊆ D := (neckAnnulus_subset hρa hb4).trans hA
    refine ((hbd i D v hol _ hsub
      (measurableSet_closedBall.diff measurableSet_ball)).2).trans ?_
    rw [mul_assoc, ENNReal.ofReal_mul hCb.le]
    refine mul_le_mul_right (setLIntegral_sq_norm_fderiv_le_rect hκ hκ' hα' hαβ' hβ'
      (f := e ∘ v) (fun x hx => ?_) ?_ ?_) _
    · have hxr : x ∈ timeRect α β := ⟨Ioo_subset_Icc_self hx.1,
        Icc_subset_Icc hα' hβ' (Ioo_subset_Icc_self hx.2)⟩
      exact (hdiffS _ (hmem hxr)).differentiableAt (mem_of_superset
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ((hin x (mem_neckAnnulus.1 (hdist x hxr)).2).2 hx.1))
        (prod_mono Ioo_subset_Icc_self Subset.rfl))
    · have hd : ∀ d, ContinuousOn (rectDeriv F α β d) (timeRect α β) := fun d =>
        (hFd.continuousOn_fderivWithin hu (by simp)).clm_apply continuousOn_const
      exact ((hd _).norm.pow 2).add ((hd _).norm.pow 2)
    · rintro w ⟨hw, hwA⟩
      rw [mem_neckAnnulus] at hwA
      have hne : w ≠ p := fun he => by
        rw [he, dist_self] at hwA
        linarith [Real.exp_pos (-κ * β')]
      obtain ⟨x, hx, hxw⟩ := hsurj w (prod_mono Ioo_subset_Icc_self Subset.rfl hw) hne
      exact ⟨x, exists_polarMap_mem_timeRect hκ hx hxw (ha.trans hwA.1)
        (by linarith), hxw⟩
  refine ⟨fun x hx x' hx' => ?_, ?_, fun σ hσ => ?_⟩
  · have hget : ∀ z ∈ neckAnnulus p (2 * ρ) (1 / 8) ∩ S, ∃ y ∈ timeRect α β, Φ y = z := by
      rintro z ⟨hz, hzS⟩
      rw [mem_neckAnnulus] at hz
      obtain ⟨y, hy, hyz⟩ := hsurj z hzS fun he => by
        rw [he, dist_self] at hz
        linarith
      exact ⟨y, exists_polarMap_mem_timeRect hκ hy hyz (by rw [heβ]; exact hz.1)
        (by rw [heα]; linarith), hyz⟩
    obtain ⟨y, hy, rfl⟩ := hget x hx
    obtain ⟨y', hy', rfl⟩ := hget x' hx'
    refine (hosc y hy y' hy').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε0
  · refine (hen α β le_rfl hαβ.le le_rfl _ _ heβ.le (by rw [heα]; norm_num) (by linarith)
      (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left htot (by positivity)).trans ?_
    rw [show Cb * 4 * (C₁ * (4 * π * ε) ^ 2) = Cb * 4 * C₁ * (4 * π) ^ 2 * ε ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · set Λ := Real.exp (2 * π * σ) with hΛdef
    have hΛ : 1 ≤ Λ := Real.one_le_exp (by positivity)
    have hΛκ : Real.exp (κ * σ) ≤ Λ :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hκ' hσ.le)
    rcases le_or_gt σ ((β - α) / 2) with hσ2 | hσ2
    · have hαe : Real.exp (-κ * (α + σ)) = 1 / 4 / Real.exp (κ * σ) := by
        rw [← heα, ← Real.exp_sub]; ring_nf
      have hβe : Real.exp (-κ * (β - σ)) = 2 * ρ * Real.exp (κ * σ) := by
        rw [← heβ, ← Real.exp_add]; ring_nf
      refine (hen (α + σ) (β - σ) (by linarith) (by linarith) (by linarith) _ _ ?_ ?_ ?_ ?_).trans
        (ENNReal.ofReal_le_ofReal ?_)
      · rw [hβe]
        exact mul_le_mul_of_nonneg_left hΛκ (by positivity)
      · rw [hαe, div_div, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.exp_pos (κ * σ)]
      · nlinarith
      · rw [div_le_iff₀ (by positivity)]
        linarith
      · rw [le_div_iff₀ hσ]
        calc (Cb * 4 * ∫ t in (α + σ)..(β - σ), ∫ s in (0 : ℝ)..1, rectGradSq F α β (s, t)) * σ
            = Cb * 4 *
              (σ * ∫ t in (α + σ)..(β - σ), ∫ s in (0 : ℝ)..1, rectGradSq F α β (s, t)) := by ring
          _ ≤ Cb * 4 * (C₁ * (4 * π * ε) ^ 2) :=
            mul_le_mul_of_nonneg_left (hmid σ ⟨hσ.le, hσ2⟩) (by positivity)
          _ = Cb * 4 * C₁ * (4 * π) ^ 2 * ε ^ 2 := by ring
          _ ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    · rw [neckAnnulus_eq_empty]
      · simp [energyOn]
      · have h1 : 1 / 4 < 2 * ρ * (Λ * Λ) := by
          calc (1 / 4 : ℝ) = Real.exp (-κ * β) * Real.exp (κ * (β - α)) := by
                rw [← heα, ← Real.exp_add]; ring_nf
            _ < Real.exp (-κ * β) * Real.exp (κ * (2 * σ)) := mul_lt_mul_of_pos_left
                (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left (by linarith) hκ)) (Real.exp_pos _)
            _ ≤ 2 * ρ * (Λ * Λ) := by
                rw [heβ, show κ * (2 * σ) = κ * σ + κ * σ by ring, Real.exp_add]
                exact mul_le_mul_of_nonneg_left (mul_le_mul hΛκ hΛκ (Real.exp_pos _).le
                  (by linarith)) (by positivity)
        rw [div_lt_iff₀ (by positivity)]
        linarith

/-- **A neck with small gradient.**  There are `ε₀` and `C` such that, if distance times
derivative is at most `ε ≤ ε₀` on an annulus from `r` to `R` about an admissible centre, then from
`2 r` to `R / 2` the image has diameter at most `C ε` and the energy is at most `C ε ^ 2`; with a
factor `exp (2 π σ)` cut off both ends the energy is at most `C ε ^ 2 / σ`. -/
theorem IsCurveSetting.exists_neck_of_gradient (h : IsCurveSetting L e Ω J) :
    ∃ ε₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Option ℕ) (S D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X) (c : ℝ × ℝ)
      (r R : ℝ), IsCurveSide S → IsHolomorphicOn L (J i) S D v → IsNeckCentre S c R → 0 < r →
      neckAnnulus c r R ⊆ D → ∀ ε, 0 ≤ ε → ε ≤ ε₀ →
      (∀ z ∈ neckAnnulus c r R ∩ S, dist z c * ‖fderivWithin ℝ (e ∘ v) S z‖ ≤ ε) →
      (∀ z ∈ neckAnnulus c (2 * r) (R / 2) ∩ S, ∀ z' ∈ neckAnnulus c (2 * r) (R / 2) ∩ S,
          ‖e (v z') - e (v z)‖ ≤ C * ε) ∧
      energyOn Ω e S v (neckAnnulus c (2 * r) (R / 2)) ≤ ENNReal.ofReal (C * ε ^ 2) ∧
      ∀ σ > 0, energyOn Ω e S v
          (neckAnnulus c (2 * r * Real.exp (2 * π * σ)) (R / (2 * Real.exp (2 * π * σ)))) ≤
        ENNReal.ofReal (C * ε ^ 2 / σ) := by
  obtain ⟨ε₀, hε₀, C, hC, hstrip⟩ := h.exists_neck_strip_of_gradient
  refine ⟨ε₀, hε₀, C, hC, fun i S D v c r R hS hv hc hr hA ε hε0 hε hgrad => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · have h1 : neckAnnulus c (2 * r) (R / 2) = ∅ := neckAnnulus_eq_empty (by linarith)
    refine ⟨fun z hz => by rw [h1] at hz; exact hz.1.elim, by rw [h1]; simp [energyOn], fun σ hσ => ?_⟩
    rw [neckAnnulus_eq_empty]
    · simp [energyOn]
    · exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hR (by positivity)) (by positivity)
  obtain ⟨p, t, D', hp, htp, hv', hv'', hA', hside, hen⟩ :=
    hv.exists_neck_strip (Ω := Ω) (e := e) hS hR hc hA
  set l := 4 * R with hl
  have hl0 : 0 < l := by positivity
  set ρ := r / l with hρ
  have hlρ : l * ρ = r := mul_div_cancel₀ _ hl0.ne'
  have hρ0 : 0 < ρ := div_pos hr hl0
  obtain ⟨h1, h2, h3⟩ := hstrip i D' _ p ρ hp hv' hv'' hρ0 hA' ε hε0 hε fun x hx => by
    have hxA : affineMap t l x ∈ neckAnnulus c r R := by
      have h := mem_image_of_mem (affineMap t l) hx.1
      rwa [affineMap_image_neckAnnulus hl0, htp, hlρ,
        show l * (1 / 4) = R by rw [hl]; ring] at h
    rw [← (hside x hx.1).2 hx.2]
    exact hgrad _ ⟨hxA, (hside x hx.1).1.2 hx.2⟩
  have hget : ∀ z ∈ neckAnnulus c (2 * r) (R / 2) ∩ S,
      ∃ x ∈ neckAnnulus p (2 * ρ) (1 / 8) ∩ Icc (0 : ℝ) 1 ×ˢ univ, affineMap t l x = z := by
    rintro z ⟨hz, hzS⟩
    rw [show 2 * r = l * (2 * ρ) by rw [← hlρ]; ring, show R / 2 = l * (1 / 8) by rw [hl]; ring,
      ← htp, ← affineMap_image_neckAnnulus hl0] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, ⟨hx, (hside x (neckAnnulus_subset (by linarith) (by norm_num) hx)).1.1 hzS⟩, rfl⟩
  refine ⟨fun z hz z' hz' => ?_, ?_, fun σ hσ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hget z hz
    obtain ⟨x', hx', rfl⟩ := hget z' hz'
    exact h1 x hx x' hx'
  · rw [show 2 * r = l * (2 * ρ) by rw [← hlρ]; ring, show R / 2 = l * (1 / 8) by rw [hl]; ring,
      ← hen _ _ (by linarith) (by norm_num)]
    exact h2
  · have hΛ : 1 ≤ Real.exp (2 * π * σ) := Real.one_le_exp (by positivity)
    rw [show 2 * r * Real.exp (2 * π * σ) = l * (2 * ρ * Real.exp (2 * π * σ)) by rw [← hlρ]; ring,
      show R / (2 * Real.exp (2 * π * σ)) = l * (1 / (8 * Real.exp (2 * π * σ))) by
        rw [hl]; field_simp; ring,
      ← hen _ _ (by nlinarith) (by rw [div_le_iff₀ (by positivity)]; linarith)]
    exact h3 σ hσ

/-- **Small energy bounds the gradient.**  For every `η` there is `q` such that a curve with
energy below `q` on an annulus from `r` to `R` has distance times derivative at most `η` from
`2 r` to `R / 2`. -/
theorem IsCurveSetting.exists_gradient_of_energy (h : IsCurveSetting L e Ω J) {η : ℝ}
    (hη : 0 < η) :
    ∃ q > 0, ∀ (i : Option ℕ) (S D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X) (c : ℝ × ℝ) (r R : ℝ),
      IsCurveSide S → IsHolomorphicOn L (J i) S D v → IsNeckCentre S c R → 0 < r →
      neckAnnulus c r R ⊆ D → energyOn Ω e S v (neckAnnulus c r R) < ENNReal.ofReal q →
      ∀ z ∈ neckAnnulus c (2 * r) (R / 2) ∩ S,
        dist z c * ‖fderivWithin ℝ (e ∘ v) S z‖ ≤ η := by
  have : CompactSpace X := ⟨h.compact⟩
  obtain ⟨q, hq, hgrad⟩ := exists_gradient_le_of_small_neck h.target h.family hη
  obtain ⟨Cb, hCb, hbd⟩ := h.exists_energy_bounds
  refine ⟨q / Cb, div_pos hq hCb, fun i S D v c r R hS hv hc hr hA hE z hz => ?_⟩
  have hz' := mem_neckAnnulus.1 hz.1
  have hR : 0 < R := by linarith
  obtain ⟨p, t, D', hp, htp, hv', hv'', hA', hside, hen⟩ :=
    hv.exists_neck_strip (Ω := Ω) (e := e) hS hR hc hA
  set l := 4 * R with hl
  have hl0 : 0 < l := by positivity
  set ρ := r / l with hρ
  have hlρ : l * ρ = r := mul_div_cancel₀ _ hl0.ne'
  obtain ⟨hzA, hzS⟩ := hz
  rw [show 2 * r = l * (2 * ρ) by rw [← hlρ]; ring, show R / 2 = l * (1 / 8) by rw [hl]; ring,
    ← htp, ← affineMap_image_neckAnnulus hl0] at hzA
  obtain ⟨x, hx, rfl⟩ := hzA
  have hρ0 : 0 < ρ := div_pos hr hl0
  have hxbig : x ∈ neckAnnulus p ρ (1 / 4) :=
    neckAnnulus_subset (by linarith) (by norm_num) hx
  have hxS := (hside x hxbig).1.1 hzS
  rw [(hside x hxbig).2 hxS]
  have hx' := mem_neckAnnulus.1 hx
  refine hgrad i D' _ hv'' p ρ (1 / 4) hρ0 (by norm_num) hA' ?_ x hxS hx'.1 (by linarith [hx'.2])
  refine lt_of_le_of_lt (hbd i D' _ hv' _ hA'
    (measurableSet_closedBall.diff measurableSet_ball)).1 ?_
  rw [hen _ _ le_rfl le_rfl, hlρ, show l * (1 / 4) = R by rw [hl]; ring]
  calc ENNReal.ofReal Cb * energyOn Ω e S v (neckAnnulus c r R)
      < ENNReal.ofReal Cb * ENNReal.ofReal (q / Cb) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hCb).ne' ENNReal.ofReal_ne_top hE
    _ = ENNReal.ofReal q := by rw [← ENNReal.ofReal_mul hCb.le, mul_div_cancel₀ _ hCb.ne']

/-- **A neck.**  There is `q` such that for every `η` a factor `Λ` cut off both ends of an
annulus of energy below `q` leaves energy at most `η` and an image of diameter at most `η`. -/
theorem IsCurveSetting.exists_neck (h : IsCurveSetting L e Ω J) :
    ∃ q > 0, ∀ η > 0, ∃ Λ > 1, ∀ (i : Option ℕ) (S D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X) (c : ℝ × ℝ)
      (r R : ℝ), IsCurveSide S → IsHolomorphicOn L (J i) S D v → IsNeckCentre S c R → 0 < r →
      neckAnnulus c r R ⊆ D → energyOn Ω e S v (neckAnnulus c r R) < ENNReal.ofReal q →
      energyOn Ω e S v (neckAnnulus c (Λ * r) (R / Λ)) ≤ ENNReal.ofReal η ∧
      ∀ z ∈ neckAnnulus c (Λ * r) (R / Λ) ∩ S, ∀ z' ∈ neckAnnulus c (Λ * r) (R / Λ) ∩ S,
        ‖e (v z') - e (v z)‖ ≤ η := by
  obtain ⟨ε₀, hε₀, C, hC, hneck⟩ := h.exists_neck_of_gradient
  obtain ⟨q₀, hq₀, hgrad₀⟩ := h.exists_gradient_of_energy hε₀
  refine ⟨q₀, hq₀, fun η hη => ?_⟩
  set ε := min ε₀ (min 1 (η / (C + 1))) with hεdef
  have hε : 0 < ε := lt_min hε₀ (lt_min one_pos (by positivity))
  have hεη : C * ε ≤ η := by
    have := (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _) : ε ≤ _)
    linarith
  have hε2 : C * ε ^ 2 ≤ η := by
    refine le_trans ?_ hεη
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hε.le ((min_le_right _ _).trans (min_le_left _ _))) hC
  obtain ⟨q₁, hq₁, hgrad₁⟩ := h.exists_gradient_of_energy hε
  set σ := (C * ε₀ ^ 2 + 1) / q₁ with hσdef
  have hσ : 0 < σ := by positivity
  set Λ₀ := Real.exp (2 * π * σ) with hΛ₀
  have hΛ1 : 1 ≤ Λ₀ := Real.one_le_exp (by positivity)
  refine ⟨16 * Λ₀, by linarith, fun i S D v c r R hS hv hc hr hA hE => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · have hem : neckAnnulus c (16 * Λ₀ * r) (R / (16 * Λ₀)) = ∅ := neckAnnulus_eq_empty
      (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hR (by positivity)) (by positivity))
    exact ⟨by rw [hem]; simp [energyOn], fun z hz => by rw [hem] at hz; exact hz.1.elim⟩
  have hA₁ : neckAnnulus c (2 * r) (R / 2) ⊆ D :=
    (neckAnnulus_subset (by linarith) (by linarith)).trans hA
  obtain ⟨-, -, hdec⟩ := hneck i S D v c (2 * r) (R / 2) hS hv (hc.mono (by linarith))
    (by linarith) hA₁ ε₀ hε₀.le le_rfl (hgrad₀ i S D v c r R hS hv hc hr hA hE)
  have hsmall : energyOn Ω e S v (neckAnnulus c (4 * Λ₀ * r) (R / (4 * Λ₀))) <
      ENNReal.ofReal q₁ := by
    have h1 := hdec σ hσ
    rw [show 2 * (2 * r) * Λ₀ = 4 * Λ₀ * r by ring,
      show R / 2 / (2 * Λ₀) = R / (4 * Λ₀) by rw [div_div]; ring_nf] at h1
    refine h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hq₁).2 ?_)
    rw [div_lt_iff₀ hσ, hσdef, mul_div_cancel₀ _ hq₁.ne']
    linarith
  have hshrink : ∀ k : ℝ, 1 ≤ k → R / (k * Λ₀) ≤ R ∧ r ≤ k * Λ₀ * r := fun k hk => by
    have h1 : 1 ≤ k * Λ₀ := one_le_mul_of_one_le_of_one_le hk hΛ1
    exact ⟨div_le_self hR.le h1, le_mul_of_one_le_left hr.le h1⟩
  have hgr := hgrad₁ i S D v c (4 * Λ₀ * r) (R / (4 * Λ₀)) hS hv
    (hc.mono (hshrink 4 (by norm_num)).1) (by positivity)
    ((neckAnnulus_subset (hshrink 4 (by norm_num)).2 (hshrink 4 (by norm_num)).1).trans hA) hsmall
  rw [show 2 * (4 * Λ₀ * r) = 8 * Λ₀ * r by ring,
    show R / (4 * Λ₀) / 2 = R / (8 * Λ₀) by rw [div_div]; ring_nf] at hgr
  obtain ⟨hdiam, htot, -⟩ := hneck i S D v c (8 * Λ₀ * r) (R / (8 * Λ₀)) hS hv
    (hc.mono (hshrink 8 (by norm_num)).1) (by positivity)
    ((neckAnnulus_subset (hshrink 8 (by norm_num)).2 (hshrink 8 (by norm_num)).1).trans hA)
    ε hε.le (min_le_left _ _) hgr
  rw [show 2 * (8 * Λ₀ * r) = 16 * Λ₀ * r by ring,
    show R / (8 * Λ₀) / 2 = R / (16 * Λ₀) by rw [div_div]; ring_nf] at hdiam htot
  exact ⟨htot.trans (ENNReal.ofReal_le_ofReal hε2),
    fun z hz z' hz' => (hdiam z hz z' hz').trans hεη⟩

end Symplectic.GromovCompactness
