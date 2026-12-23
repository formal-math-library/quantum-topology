/-
The height of the strips behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideForm

/-!
# The height of the strips behind the pages

Behind the pages the circles are squeezed until they fit to the neck of a handle. If the handle is
small, the neck is far away, the height decreases exponentially before it, and is small in it. The
quarter turn depends smoothly on the point.

## Main results

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_neckHeight_eq`: the height behind the pages.
* `SeibergWitten.HeegaardPlug.IsSqueeze.eventually_contDiffOn_stripTurn`: the quarter turn.
-/

open Complex Filter Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Height

variable {S : ℝ → ℝ} {μ D : ℝ}

/-- The height is smooth. -/
theorem contDiff_neckHeight (hS : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (neckHeight S μ D) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (D - t) / μ := (contDiff_const.sub contDiff_id).div_const μ
  exact contDiff_const.mul ((hS.comp h1).pow 2)

/-- The height is positive. -/
theorem neckHeight_pos (hS : ∀ t, 0 < S t) (hμ : μ ≠ 0) (t : ℝ) : 0 < neckHeight S μ D t :=
  mul_pos (by positivity) (pow_pos (hS _) 2)

end Height

variable {w δ d : ℝ}

/-- From the end of the neck on the stretch is exponential. -/
theorem Handle.stretch_eq_exp (H : Handle w d) {t : ℝ} (ht : d + 1 ≤ t) :
    H.stretch t = H.stretch (d + 1) * Real.exp (t - (d + 1)) := by
  have h0 := H.contDiff_stretch.differentiable (by simp)
  have h1 : ∀ x ∈ Icc (d + 1) t,
      H.stretch x * Real.exp (-x) = H.stretch (d + 1) * Real.exp (-(d + 1)) := by
    refine constant_of_has_deriv_right_zero
      (h0.continuous.mul (Real.continuous_exp.comp continuous_neg)).continuousOn fun x hx => ?_
    have h2 := ((h0 x).hasDerivAt.mul ((hasDerivAt_neg x).exp)).hasDerivWithinAt (s := Ici x)
    rw [H.deriv_stretch x hx.1, mul_neg_one, mul_neg, add_neg_cancel] at h2
    exact h2
  have h2 := h1 t ⟨ht, le_rfl⟩
  rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, mul_comm (Real.exp t), ← mul_assoc, ← h2,
    mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The stretch is bounded up to any time. -/
theorem Handle.exists_stretch_le (H : Handle w d) (R : ℝ) :
    ∃ M : ℝ, ∀ t ≤ R, H.stretch t ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := d) (b := R)).bddAbove_image
    H.contDiff_stretch.continuous.continuousOn
  refine ⟨max 1 M, fun t ht => ?_⟩
  rcases le_total t d with h | h
  · exact (H.stretch_eq_one t h).trans_le (le_max_left _ _)
  · exact (hM (mem_image_of_mem _ ⟨h, ht⟩)).trans (le_max_right _ _)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S} {ν : ℂ × ℝ → ℂ}

/-- **The height behind the pages** decreases exponentially until the neck, which is far away, if
the handle is small. -/
theorem IsSqueeze.exists_neckHeight_eq (hν : IsSqueeze w δ P ν) (hδ : 0 < δ) (H : Handle w d) :
    ∃ k : ℝ, 0 < k ∧ (∀ z t, |z.im| < δ → 1 ≤ t → ν (z, t) = k * Real.exp (-2 * t) * I) ∧
      ∀ R ε : ℝ, 0 < ε → ∀ᶠ μ in 𝓝[>] 0, ∀ D, IsNeck H μ D ν →
        let h := neckHeight H.stretch μ D
        R * μ < D ∧ (∀ t ≤ D - μ * (d + 1), h t = k * Real.exp (-2 * t / μ)) ∧
          ∀ t ≥ D - μ * (d + 1), h t ≤ ε := by
  obtain ⟨k, hk, hkν⟩ := hν.exists_eq_exp
  refine ⟨k, hk, hkν, fun R ε hε => ?_⟩
  obtain ⟨M, hM⟩ := H.exists_stretch_le (max (R - 1) (d + 1))
  have hlim : Tendsto (fun μ : ℝ => μ ^ 2 * M ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun μ : ℝ => μ ^ 2 * M ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2 * M ^ 2)) :=
      ((continuous_id.pow 2).mul continuous_const).tendsto 0
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hm : 0 < min ε (k * Real.exp (-2)) := lt_min hε (by positivity)
  filter_upwards [hlim.eventually (gt_mem_nhds hm), self_mem_nhdsWithin] with μ h1 hμ D hN
  replace hμ : 0 < μ := hμ
  have hle (t : ℝ) (ht : (D - t) / μ ≤ max (R - 1) (d + 1)) :
      neckHeight H.stretch μ D t < min ε (k * Real.exp (-2)) := by
    refine lt_of_le_of_lt ?_ h1
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (H.stretch_pos _).le (hM _ ht) 2) (by positivity)
  have hμt : μ ∈ Icc μ (D - μ * (d + 1)) := ⟨le_rfl, by linarith [hN.le]⟩
  have h2 : neckHeight H.stretch μ D μ = k * Real.exp (-2) := by
    have h3 := hN.turn_eq μ hμt
    rw [div_self hμ.ne', hkν 0 1 (by simpa using hδ) le_rfl] at h3
    have h4 := mul_right_cancel₀ I_ne_zero h3
    rw [mul_one] at h4
    exact_mod_cast h4.symm
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_⟩
  · by_contra h3
    refine (h2 ▸ (hle μ ?_).trans_le (min_le_right _ _)).false
    refine le_trans ?_ (le_max_left _ _)
    rw [sub_div, div_self hμ.ne']
    exact sub_le_sub_right ((div_le_iff₀ hμ).2 (not_lt.1 h3)) 1
  · have h3 (t : ℝ) (ht : t ≤ D - μ * (d + 1)) : neckHeight H.stretch μ D t =
        μ ^ 2 * H.stretch (d + 1) ^ 2 * Real.exp (2 * (D / μ - (d + 1))) *
          Real.exp (-2 * t / μ) := by
      have h4 : d + 1 ≤ (D - t) / μ := (le_div_iff₀ hμ).2 (by linarith)
      rw [neckHeight, H.stretch_eq_exp h4, mul_pow, ← Real.exp_nat_mul, mul_assoc _ (Real.exp _),
        ← Real.exp_add, ← mul_assoc]
      congr 2
      push_cast
      ring
    have h4 := h3 μ hμt.2
    rw [h2, mul_div_assoc, div_self hμ.ne', mul_one] at h4
    rw [h3 t ht, ← mul_right_cancel₀ (Real.exp_pos _).ne' h4]
  · refine ((hle t ?_).trans_le (min_le_left _ _)).le
    refine le_trans ?_ (le_max_right _ _)
    rw [div_le_iff₀ hμ]
    linarith [show D - μ * (d + 1) ≤ t from ht]

/-- **The quarter turn behind the pages** is smooth and positive, if the handle is small. Before the
neck it is given by the squeezing. -/
theorem IsSqueeze.eventually_contDiffOn_stripTurn (hν : IsSqueeze w δ P ν) (hδ : 0 < δ)
    (H : Handle w d) : ∀ᶠ μ in 𝓝[>] 0, ∀ D, IsNeck H μ D ν →
      let ν' := stripTurn μ ν (neckHeight H.stretch μ D)
      ContDiffOn ℝ ∞ ν' ({z | |z.im| < δ} ×ˢ univ) ∧ ∀ p : ℂ × ℝ, |p.1.im| < δ →
        0 < (ν' p).im ∧ (p.2 ≤ D - μ * (d + 1) → ν' p = ν (p.1, p.2 / μ)) := by
  obtain ⟨k, hk, hkν, h⟩ := hν.exists_neckHeight_eq hδ H
  filter_upwards [h (d + 2) 1 one_pos, self_mem_nhdsWithin] with μ h1 hμ D hN
  replace hμ : 0 < μ := hμ
  obtain ⟨h2, h3, -⟩ := h1 D hN
  have h4 (p : ℂ × ℝ) (hp : |p.1.im| < δ) (ht : p.2 ≤ D - μ * (d + 1)) :
      stripTurn μ ν (neckHeight H.stretch μ D) p = ν (p.1, p.2 / μ) := by
    rw [stripTurn]
    split_ifs with h5
    · rfl
    · rw [h3 _ ht, hkν _ _ hp ((one_le_div hμ).2 (not_lt.1 h5)), mul_div_assoc]
      push_cast
      rfl
  have hδo : IsOpen ({z : ℂ | |z.im| < δ} ×ˢ (univ : Set ℝ)) :=
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod isOpen_univ
  refine ⟨fun p hp => ContDiffAt.contDiffWithinAt ?_, fun p hp => ⟨?_, h4 p hp⟩⟩
  · rcases lt_or_ge p.2 (D - μ * (d + 1)) with h5 | h5
    · have h6 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ν (p.1, p.2 / μ)) p :=
        (hν.contDiffOn.contDiffAt (x := (p.1, p.2 / μ)) (hδo.mem_nhds ⟨hp.1, mem_univ _⟩)).comp p
          (contDiffAt_fst.prodMk (contDiffAt_snd.div_const μ))
      refine h6.congr_of_eventuallyEq ?_
      filter_upwards [hδo.mem_nhds hp, (isOpen_lt continuous_snd continuous_const).mem_nhds h5]
        with q hq hq'
      exact h4 q hq.1 (le_of_lt hq')
    · have h6 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (neckHeight H.stretch μ D p.2 : ℂ) * I) p :=
        ((ofRealCLM.contDiff.comp ((contDiff_neckHeight H.contDiff_stretch).comp
          contDiff_snd)).mul contDiff_const).contDiffAt
      refine h6.congr_of_eventuallyEq ?_
      have h7 : μ < p.2 := by linarith
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h7] with q hq
      exact if_neg (not_lt.2 (le_of_lt hq))
  · rw [stripTurn]
    split_ifs with h5
    · exact hν.im_pos _ _ hp
    · simpa using neckHeight_pos H.stretch_pos hμ.ne' p.2

end SeibergWitten.HeegaardPlug
