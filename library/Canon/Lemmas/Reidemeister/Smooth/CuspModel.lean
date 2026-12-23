/-
A kink near a cusp in the coordinates of the model.
-/
import Canon.Lemmas.Diagram.KinkData
import Canon.Lemmas.Reidemeister.Smooth.CuspScale

/-!
# A kink near a cusp in the coordinates of the model

Near a nondegenerate cusp of a smooth family of plane curves, at the times near the time of the
cusp at which the finger has a kink, the arc of the window is the data of a kink in the sense of
`Diagram.IsKinkData` in suitable affine coordinates of the plane: the tip at `-4`, the double
point at `(6, 0)`, the part up to `29` flat, and the whole box of the model within a prescribed
distance of the cusp.

## Main results

* `Reidemeister.Smooth.exists_cusp_model`: a kink near a cusp in the coordinates of the model.
-/

open scoped Topology ContDiff
open Set Filter
open Diagram (planeDet IsKinkData)

namespace Reidemeister.Smooth

/-- **A kink near a cusp in the coordinates of the model.**  Let `c u` be a jointly
smooth family of plane curves such that the velocity of `c e` vanishes at `t₀`, with
`S = planeDet w v₂ ≠ 0` and `B = planeDet v₂ v₃ ≠ 0` (`v₂` the acceleration, `v₃` the third
derivative of `c e` at `t₀`, `w` the time derivative of the velocity).  Then there are
arbitrarily small windows `|s - t₀| < ρ` such that for every `ε > 0` and every inner window
`|s - t₀| < ρ'` there is `δ > 0` for which, at every time `u₁` within `δ` of `e` with
`0 < S * B * (u₁ - e)`, there are affine coordinates `x ↦ L (x - q)` of the plane, preserving
the orientation, whose first coordinate is a positive multiple `lam` of `⟪v₂, ·⟫`, in which the
box `-7 < x < 30`, `|y| < 34` lies within `ε` of the cusp, and in which the arc `c u₁` of the
window, together with any curve `W₁` whose coordinate `planeDet v₂ ·` moves in the direction of
`B`, is the data of a kink in the sense of `Diagram.IsKinkData`, with the sign `τ` opposite to
the sign of `B`. -/
theorem exists_cusp_model {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ContDiff ℝ ∞ (Function.uncurry c)) {e t₀ : ℝ} (h0 : deriv (c e) t₀ = 0)
    (hnd : planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) ≠ 0)
    (hcusp : planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) ≠ 0) :
    ∀ ρ₀ > 0, ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ ε > 0, ∀ ρ', 0 < ρ' → ρ' < ρ → ∃ δ > 0,
      ∀ u₁ : ℝ, |u₁ - e| < δ →
        0 < planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u₁ - e) →
        ∃ (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
          (q : EuclideanSpace ℝ (Fin 2)) (σ a b : ℝ) (τ : ℤ) (lam : ℝ),
          0 < planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) ∧
          (∀ z : EuclideanSpace ℝ (Fin 2), -7 < z 0 → z 0 < 30 → |z 1| < 34 →
            dist (q + L.symm z) (c e t₀) ≤ ε) ∧
          (τ = 1 ∨ τ = -1) ∧
          (τ : ℝ) * planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) < 0 ∧
          0 < lam ∧ (∀ x, (L x) 0 = lam * inner ℝ (iteratedDeriv 2 (c e) t₀) x) ∧
          ∀ W₁ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ ∞ W₁ (Ioo (t₀ - ρ) (t₀ + ρ)) →
            (∀ s ∈ Ioo (t₀ - ρ) (t₀ + ρ),
              0 < planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) *
                planeDet (iteratedDeriv 2 (c e) t₀) (deriv W₁ s)) →
            IsKinkData (fun s => (L (c u₁ s - q)) 0) (fun s => (L (c u₁ s - q)) 1)
              (fun s => (L (W₁ s - q)) 1) (t₀ - ρ) (t₀ + ρ) (t₀ - ρ') (t₀ + ρ') σ a b τ := by
  intro ρ₀ hρ₀
  obtain ⟨ρ, hρ, hρρ₀, hkink⟩ := exists_cusp_kink hc h0 hnd hcusp ρ₀ hρ₀
  refine ⟨ρ, hρ, hρρ₀, fun ε hε ρ' hρ' hρ'ρ => ?_⟩
  set v₂ := iteratedDeriv 2 (c e) t₀ with hv₂
  set B := planeDet v₂ (iteratedDeriv 3 (c e) t₀) with hB
  have hv₂0 : v₂ ≠ 0 := by
    intro h
    apply hcusp
    rw [hB, h]
    simp [planeDet]
  have hN : 0 < ‖v₂‖ := norm_pos_iff.2 hv₂0
  have hcc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2 := hc
  set μ := 136 / (ε * ‖v₂‖) with hμ
  have hμ0 : 0 < μ := by positivity
  -- the bounds of the two coordinates
  have hξle : ∀ x : EuclideanSpace ℝ (Fin 2), |inner ℝ v₂ x| ≤ ‖v₂‖ * ‖x‖ :=
    abs_real_inner_le_norm v₂
  have hηle : ∀ x : EuclideanSpace ℝ (Fin 2), |planeDet v₂ x| ≤ ‖v₂‖ * ‖x‖ := by
    intro x
    have h1 := Diagram.inner_sq_add_planeDet_sq v₂ x
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (inner ℝ v₂ x)]
  -- a window in which the curves stay near the cusp
  have hev : ∀ᶠ p in 𝓝 ((e, t₀) : ℝ × ℝ), dist (c p.1 p.2) (c e t₀) < ε / 272 := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => dist (c p.1 p.2) (c e t₀)) (e, t₀) :=
      (hcc.continuous.dist continuous_const).continuousAt
    refine h1.eventually (gt_mem_nhds ?_)
    simpa using hε
  obtain ⟨r₁, hr₁, hbox⟩ := exists_forall_abs_lt_of_eventually hev
  obtain ⟨δ, hδ, hk⟩ := hkink (33 / 10) (min ρ' r₁) (lt_min hρ' hr₁)
  refine ⟨min δ r₁, lt_min hδ hr₁, fun u₁ hu₁ hside => ?_⟩
  obtain ⟨σ, a, b, ha, haσ, hσb, hb, hσr, har, hbr, hl, hr, htip, hcab, hdet, huniq, hℓ,
    hsub⟩ := hk u₁ (hu₁.trans_le (min_le_left _ _)) hside
  have hu₁r : |u₁ - e| < r₁ := hu₁.trans_le (min_le_right _ _)
  have hnear : ∀ s, |s - t₀| < min ρ' r₁ → dist (c u₁ s) (c e t₀) < ε / 272 := fun s hs =>
    hbox u₁ s hu₁r (hs.trans_le (min_le_right _ _))
  rw [inner_sub_right] at hℓ
  have hsub' : ∀ s ∈ Ioo (t₀ - ρ) (t₀ + ρ),
      inner ℝ v₂ (c u₁ s) - inner ℝ v₂ (c u₁ σ) ≤
        33 / 10 * (inner ℝ v₂ (c u₁ a) - inner ℝ v₂ (c u₁ σ)) → |s - t₀| < min ρ' r₁ := by
    intro s hs h
    refine hsub s hs ?_
    rw [inner_sub_right, inner_sub_right]
    exact h
  -- the sign
  obtain ⟨τ, hτ, hτB⟩ : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ (τ : ℝ) * B < 0 := by
    rcases lt_or_gt_of_ne hcusp with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  have hsign : ∀ P : ℝ, (B * P < 0 ↔ 0 < (τ : ℝ) * P) := by
    intro P
    have h2 : (τ : ℝ) * B * (B * P) = B ^ 2 * ((τ : ℝ) * P) := by ring
    have hB2 : 0 < B ^ 2 := by positivity
    constructor
    · intro h
      have h1 := mul_pos_of_neg_of_neg hτB h
      rw [h2] at h1
      exact pos_of_mul_pos_right h1 hB2.le
    · intro h
      by_contra hcon
      have h1 := mul_nonpos_of_nonpos_of_nonneg hτB.le (not_lt.1 hcon)
      rw [h2] at h1
      have h3 := mul_pos hB2 h
      linarith
  -- the distances of the points of the small window
  have hdist2 : ∀ s s', |s - t₀| < min ρ' r₁ → |s' - t₀| < min ρ' r₁ →
      ‖c u₁ s - c u₁ s'‖ ≤ ε / 136 := by
    intro s s' hs hs'
    rw [← dist_eq_norm]
    have := dist_triangle_right (c u₁ s) (c u₁ s') (c e t₀)
    linarith [hnear s hs, hnear s' hs']
  have hℓle : inner ℝ v₂ (c u₁ a) - inner ℝ v₂ (c u₁ σ) ≤ ‖v₂‖ * (ε / 136) := by
    rw [← inner_sub_right]
    exact (le_abs_self _).trans
      ((hξle _).trans (mul_le_mul_of_nonneg_left (hdist2 a σ har hσr) hN.le))
  have hρ'abs : ∀ x : ℝ, |x| = ρ' → ¬ |x| < min ρ' r₁ := fun x hx h =>
    absurd (h.trans_le (min_le_left _ _)) (by rw [hx]; exact lt_irrefl _)
  -- the coordinates of the model
  obtain ⟨L, q, hLdet, hLx, hLz, hdata⟩ := Diagram.exists_isKinkData_of_finger (γ := c u₁)
    (v := v₂) (α := t₀ - ρ) (β := t₀ + ρ) (α' := t₀ - ρ') (β' := t₀ + ρ') (σ := σ) (a := a)
    (b := b) (μ := μ) (τ := τ) hv₂0 (hcc.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    ⟨by linarith, by linarith [(abs_lt.1 hσr).1, min_le_left ρ' r₁]⟩
    ⟨by linarith [(abs_lt.1 hσr).2, min_le_left ρ' r₁], by linarith⟩ hl hr
    ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ (haσ.trans hσb) hcab huniq
    (fun h => by rw [h, zero_mul] at hdet; exact lt_irrefl _ hdet) hτ ((hsign _).1 htip) hμ0
    (by
      by_contra hcon
      refine hρ'abs (t₀ - ρ' - t₀) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hρ']) ?_
      exact hsub' _ ⟨by linarith, by linarith⟩ (not_le.1 hcon).le)
    (by
      by_contra hcon
      refine hρ'abs (t₀ + ρ' - t₀) (by rw [add_sub_cancel_left, abs_of_pos hρ']) ?_
      exact hsub' _ ⟨by linarith, by linarith⟩ (not_le.1 hcon).le)
    (by
      intro s hs h
      have h1 := hdist2 s a (hsub' s hs h) har
      rw [← Reidemeister.planeDet_sub_right]
      have h2 := (hηle (c u₁ s - c u₁ a)).trans (mul_le_mul_of_nonneg_left h1 hN.le)
      have h3 : μ * (‖v₂‖ * (ε / 136)) = 1 := by
        rw [hμ]
        field_simp
      calc μ * |planeDet v₂ (c u₁ s - c u₁ a)| ≤ μ * (‖v₂‖ * (ε / 136)) :=
            mul_le_mul_of_nonneg_left h2 hμ0.le
        _ = 1 := h3)
  set ℓ := inner ℝ v₂ (c u₁ a) - inner ℝ v₂ (c u₁ σ) with hℓdef
  refine ⟨L, q, σ, a, b, τ, 10 / ℓ, hLdet, fun z hz0 hz0' hz1 => ?_, hτ, hτB, by positivity,
    fun x => by rw [hLx]; simp, fun W₁ hW₁ hpos => hdata W₁ hW₁ fun s hs => ?_⟩
  · -- the box lies near the cusp
    obtain ⟨h1, h2⟩ := hLz z
    set d := q + L.symm z - c e t₀ with hd
    have hξd : inner ℝ v₂ d = inner ℝ v₂ (c u₁ σ - c e t₀) + (z 0 + 4) * ℓ / 10 := by
      rw [hd, inner_sub_right, h1, inner_sub_right]
      ring
    have hηd : planeDet v₂ d = planeDet v₂ (c u₁ a - c e t₀) + z 1 / μ := by
      rw [hd, Reidemeister.planeDet_sub_right, h2, Reidemeister.planeDet_sub_right]
      ring
    have hσn : ‖c u₁ σ - c e t₀‖ ≤ ε / 272 := by
      rw [← dist_eq_norm]
      exact (hnear σ hσr).le
    have han : ‖c u₁ a - c e t₀‖ ≤ ε / 272 := by
      rw [← dist_eq_norm]
      exact (hnear a har).le
    have h3 : |inner ℝ v₂ d| ≤ ‖v₂‖ * ε / 20 := by
      rw [hξd]
      have h4 := (hξle (c u₁ σ - c e t₀)).trans (mul_le_mul_of_nonneg_left hσn hN.le)
      have h5 : |(z 0 + 4) * ℓ / 10| ≤ 34 * ℓ / 10 := by
        rw [abs_div, abs_mul, abs_of_pos hℓ, abs_of_pos (show (0 : ℝ) < 10 by norm_num)]
        have : |z 0 + 4| ≤ 34 := abs_le.2 ⟨by linarith, by linarith⟩
        have := mul_le_mul_of_nonneg_right this hℓ.le
        linarith
      have h6 := abs_add_le (inner ℝ v₂ (c u₁ σ - c e t₀)) ((z 0 + 4) * ℓ / 10)
      linarith only [h4, h5, h6, hℓle, mul_pos hN hε]
    have h4 : |planeDet v₂ d| ≤ ‖v₂‖ * ε / 2 := by
      rw [hηd]
      have h5 := (hηle (c u₁ a - c e t₀)).trans (mul_le_mul_of_nonneg_left han hN.le)
      have h6 : |z 1 / μ| ≤ ‖v₂‖ * ε / 4 := by
        rw [abs_div, abs_of_pos hμ0, hμ, div_le_iff₀ (by positivity)]
        have h7 : ‖v₂‖ * ε / 4 * (136 / (ε * ‖v₂‖)) = 34 := by
          field_simp
          norm_num
        rw [h7]
        exact hz1.le
      have h7 := abs_add_le (planeDet v₂ (c u₁ a - c e t₀)) (z 1 / μ)
      linarith only [h5, h6, h7, mul_pos hN hε]
    have h5 := Diagram.inner_sq_add_planeDet_sq v₂ d
    have h6 : inner ℝ v₂ d ^ 2 ≤ (‖v₂‖ * ε / 20) ^ 2 :=
      sq_le_sq' (by linarith [(abs_le.1 h3).1]) (abs_le.1 h3).2
    have h7 : planeDet v₂ d ^ 2 ≤ (‖v₂‖ * ε / 2) ^ 2 :=
      sq_le_sq' (by linarith [(abs_le.1 h4).1]) (abs_le.1 h4).2
    have h8 : ‖d‖ ^ 2 ≤ ε ^ 2 := by
      have h9 : 0 < ‖v₂‖ ^ 2 := by positivity
      have h10 : ‖v₂‖ ^ 2 * ‖d‖ ^ 2 ≤ ‖v₂‖ ^ 2 * ε ^ 2 := by
        have h11 : 0 ≤ ‖v₂‖ ^ 2 * ε ^ 2 := by positivity
        linarith only [h5, h6, h7, h11]
      exact le_of_mul_le_mul_left h10 h9
    rw [dist_eq_norm]
    exact le_of_sq_le_sq h8 hε.le
  · have h0 : B * -(planeDet v₂ (deriv W₁ s)) < 0 := by
      rw [mul_neg]
      exact neg_neg_of_pos (hpos s hs)
    have h1 := (hsign _).1 h0
    rw [mul_neg] at h1
    exact neg_pos.1 h1

end Reidemeister.Smooth
