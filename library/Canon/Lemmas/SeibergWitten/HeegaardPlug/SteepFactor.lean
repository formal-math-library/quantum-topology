/-
The factor of a barrier behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Barrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeForm

/-!
# The factor of a barrier

On the lines behind the pages a barrier is the square of the distance from the curve, up to a
factor. This factor grows so fast that the one-forms relative to a moving curve, with this factor,
have positive derivatives.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.isNeck`: the handles lie at the ends of the lines.
* `SeibergWitten.HeegaardPlug.exists_isSteepAt`: the growth of the factor.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- The handles of an aligned field lie at the ends of the lines behind the pages. -/
theorem AlignedField.isNeck {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M}
    {d ε δ μ B : ℝ} {H : Handle w d} (N : AlignedField F A H P ν ε δ μ B) (hδ : 0 < δ)
    (j : Fin g ⊕ Fin g) : IsNeck H μ (N.delay j) (ν j) := by
  refine ⟨(N.lt_delay j).le, fun t ht => ?_⟩
  rw [N.turn_eq j 0 t (by simpa using hδ) ht]
  simp [neckHeight]

/-- Behind the pages the turn about the lines is the height of the strips, up to a factor. -/
private theorem IsSqueeze.exists_le_mul_turn {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {P : ℂ → S} {ν : ℂ × ℝ → ℂ}
    (hν : IsSqueeze w δ₀ P ν) : ∃ R, ∀ d, ∀ H : Handle w d, ∀ᶠ μ in 𝓝[>] 0, ∀ D,
      IsNeck H μ D ν → let h := neckHeight H.stretch μ D
        ∀ t > 0, 0 < (stripTurn μ ν h (0, t)).im ∧ h t ≤ R * (stripTurn μ ν h (0, t)).im ∧
          (stripTurn μ ν h (0, t)).im ≤ R * h t ∧ μ * h t ≤ 1 := by
  have h0 : |(0 : ℂ).im| < δ₀ := by simpa using hδ₀
  obtain ⟨k, hk, hkν⟩ := hν.exists_eq_exp
  let q (s : ℝ) := (ν (0, s)).im / (k * Real.exp (-2 * s))
  have hq (s : ℝ) : 0 < q s := div_pos (hν.im_pos 0 s h0) (by positivity)
  have hq' : Continuous q := by
    have h1 : Continuous fun s : ℝ => ν (0, s) := by
      refine continuousOn_univ.1 (hν.contDiffOn.continuousOn.comp (by fun_prop) fun s _ => ?_)
      exact ⟨h0, mem_univ _⟩
    exact (continuous_im.comp h1).div (by fun_prop) fun s => by positivity
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun s => q s + (q s)⁻¹) (hq'.add (hq'.inv₀ fun s => (hq s).ne')).continuousOn
  refine ⟨max 2 R, fun d H => ?_⟩
  obtain ⟨k', hk', hkν', h1⟩ := hν.exists_neckHeight_eq hδ₀ H
  have h2 : k' = k := by
    have h2 := (hkν 0 1 h0 le_rfl).symm.trans (hkν' 0 1 h0 le_rfl)
    simpa using h2.symm
  subst h2
  filter_upwards [h1 (d + 2) 1 one_pos, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show 0 < min 1 k'⁻¹ by positivity))]
    with μ h1 hμ hμk D hN h t ht
  replace hμ : 0 < μ := hμ
  obtain ⟨h2, h3, h4⟩ := h1 D hN
  have h5 : 0 < h t := neckHeight_pos H.stretch_pos hμ.ne' t
  suffices h6 : ∃ q, 0 < q ∧ q + q⁻¹ ≤ max 2 R ∧ (stripTurn μ ν h (0, t)).im = q * h t by
    obtain ⟨q, hq, hqR, h6⟩ := h6
    have h7 := inv_pos.2 hq
    refine ⟨h6 ▸ mul_pos hq h5, ?_, ?_, ?_⟩
    · rw [h6, ← mul_assoc]
      refine le_mul_of_one_le_left h5.le ?_
      rw [← inv_mul_cancel₀ hq.ne']
      gcongr
      linarith
    · rw [h6]
      gcongr
      linarith
    · rcases le_total t (D - μ * (d + 1)) with h8 | h8
      · have h9 : h t ≤ k' := by
          rw [show h t = _ from h3 t h8]
          refine mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.2 ?_)
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le
        calc μ * h t ≤ k'⁻¹ * k' := by
              gcongr
              exact (hμk.trans_le (min_le_right _ _)).le
          _ = 1 := inv_mul_cancel₀ hk.ne'
      · exact mul_le_one₀ (hμk.trans_le (min_le_left _ _)).le h5.le (h4 t h8)
  rcases lt_or_ge t μ with h6 | h6
  · refine ⟨q (t / μ), hq _, ?_, ?_⟩
    · exact ((le_abs_self _).trans (hR _ ⟨by positivity, (div_le_one hμ).2 h6.le⟩)).trans
        (le_max_right _ _)
    · rw [stripTurn, if_pos h6, show h t = _ from h3 t (by linarith), mul_div_assoc]
      exact (div_mul_cancel₀ _ (by positivity)).symm
  · refine ⟨1, one_pos, by norm_num, ?_⟩
    rw [stripTurn, if_neg (not_lt.2 h6), im_ofReal_mul, I_im, one_mul, mul_one]

/-- **The factor of a barrier** grows as fast as the one-forms relative to a moving curve need. -/
theorem exists_isSteepAt {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hν : ∀ j, IsSqueeze w δ₀ (P j) (ν j)) :
    ∃ C₀ C₂ : ℝ, 0 < C₂ ∧ ∀ d, ∀ H : Handle w d, ∀ k > 0, ∀ C₁ > 0, ∃ ℓ₁ > 0,
      ∀ᶠ μ in 𝓝[>] 0, ∀ (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L) (A : Set M)
        (ε δ B : ℝ), 0 < δ → ∀ (N : AlignedField F A H P ν ε δ μ B) (r δ₁ ℓ κ : ℝ)
        (φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M) (e : ℝ → ℝ)
        (m : Fin g ⊕ Fin g → ℝ → ℝ) (h : M → ℝ)
        (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      N.IsBarrier r δ₁ ℓ φ κ (k * μ) (C₂ * C₁) e m h β →
        ∀ η j, ∀ t ∈ Ioo (-min ℓ ℓ₁) (N.delay j - μ),
          (∀ z : ℂ, |z.im| ≤ η * collarHeight μ (N.height j) t →
            (z, t) ∈ lineDomain δ μ (-ℓ) (N.delay j - μ)) →
          IsSteepAt C₀ C₁ η μ (N.turn j) (N.height j) (fun t => m j t / (2 * (k * μ))) t := by
  choose R₀ hR₀ using fun j => (hν j).exists_le_mul_turn hδ₀
  obtain ⟨R, hR, hRR⟩ : ∃ R > 0, ∀ j, R₀ j ≤ R := by
    obtain ⟨R, hR⟩ := Finite.exists_le R₀
    exact ⟨max 1 R, by positivity, fun j => (hR j).trans (le_max_right _ _)⟩
  refine ⟨R / 2, 2 * R, by positivity, fun d H k hk C₁ hC₁ => ?_⟩
  obtain ⟨r₀, hr₀, hr⟩ : ∃ r > 0, r ^ 2 * (k * C₁) ≤ 2 := by
    refine ⟨√(k * C₁)⁻¹, by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
    norm_num
  refine ⟨r₀ / 2, by positivity, ?_⟩
  filter_upwards [eventually_all.2 fun j => hR₀ j d H, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show 0 < r₀ / 8 by positivity))]
    with μ hν' hμ hμr thin F A ε δ B hδ N r δ₁ ℓ κ φ e m h β hb η j t ht hη
  replace hμ : 0 < μ := hμ
  have hK : 0 < k * μ := mul_pos hk hμ
  have h1 : deriv (fun t => m j t / (2 * (k * μ))) t = deriv (m j) t / (2 * (k * μ)) :=
    deriv_div_const _
  have h2 : 0 < t → (0, t) ∈ lineDomain δ μ 0 (N.delay j - μ) := fun h2 => ⟨⟨h2, ht.2⟩, by
    simpa using by positivity⟩
  have h3 (h3 : 0 < t) : 0 < (N.turn j (0, t)).im ∧ N.height j t ≤ R * (N.turn j (0, t)).im ∧
      (N.turn j (0, t)).im ≤ R * N.height j t ∧ μ * N.height j t ≤ 1 := by
    obtain ⟨h5, h6, h7, h8⟩ := hν' j _ (N.isNeck hδ j) t h3
    refine ⟨h5, h6.trans (mul_le_mul_of_nonneg_right (hRR j) h5.le), h7.trans ?_, h8⟩
    exact mul_le_mul_of_nonneg_right (hRR j) (neckHeight_pos H.stretch_pos hμ.ne' t).le
  have h4 (h4 : 0 < t) : C₁ ≤ μ * N.height j t * (deriv (m j) t / (2 * (k * μ))) := by
    obtain ⟨h5, -, h7, -⟩ := h3 h4
    have h9 := hb.le_turn_mul j _ (h2 h4)
    have h10 : 0 < deriv (m j) t :=
      pos_of_mul_pos_right ((by positivity : 0 < 2 * R * C₁ * (k * μ)).trans_le h9) (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hR
    calc R * (C₁ * (2 * (k * μ))) = 2 * R * C₁ * (k * μ) := by ring
      _ ≤ μ * (R * N.height j t) * deriv (m j) t := h9.trans (by gcongr)
      _ = R * (μ * N.height j t * deriv (m j) t) := by ring
  have h5 : C₁ ≤ deriv (m j) t / (2 * (k * μ)) := by
    rcases lt_or_ge 0 t with h5 | h5
    · obtain ⟨-, -, -, h8⟩ := h3 h5
      have h6 := h4 h5
      have h7 : 0 < μ * N.height j t := mul_pos hμ (neckHeight_pos H.stretch_pos hμ.ne' t)
      exact h6.trans (mul_le_of_le_one_left (pos_of_mul_pos_right (hC₁.trans_le h6) h7.le).le h8)
    · have h6 : 0 < 4 * μ - t := by linarith
      have h7 : HasDerivAt (fun t => 4 * μ / (4 * μ - t)) (4 * μ / (4 * μ - t) ^ 2) t :=
        (((hasDerivAt_id t).const_sub _).fun_inv h6.ne' |>.const_mul (4 * μ)).congr_deriv
          (by simp [div_eq_mul_inv])
      have h8 := ((hb.contDiff_factor j).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
        (s := Iic 0)
      rw [(uniqueDiffOn_Iic 0 t h5).eq_deriv _ h8 (h7.hasDerivWithinAt.congr (hb.factor_eq j)
        (hb.factor_eq j t h5)), div_div, le_div_iff₀ (by positivity)]
      have h9 : (4 * μ - t) ^ 2 ≤ r₀ ^ 2 := by
        gcongr
        linarith [ht.1, min_le_right ℓ (r₀ / 2)]
      calc C₁ * ((4 * μ - t) ^ 2 * (2 * (k * μ))) = (4 * μ - t) ^ 2 * (k * C₁) * (2 * μ) := by ring
        _ ≤ 2 * (2 * μ) := by
            gcongr
            exact (mul_le_mul_of_nonneg_right h9 (by positivity)).trans hr
        _ = 4 * μ := by ring
  have h6 : 0 < deriv (m j) t := (div_pos_iff_of_pos_right (by positivity)).1 (hC₁.trans_le h5)
  refine ⟨((hb.contDiff_factor j).differentiable (by simp) t).div_const _, h1 ▸ h5, fun z hz => ?_,
    fun h7 => h1 ▸ h4 h7, fun h7 => ?_⟩
  · have h7 := hb.turn_mul_le j _ (hη z hz)
    rw [h1, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ k * μ * deriv (m j) t * (2 * (k * μ)) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos h6 (pow_pos hK 2)]
  · obtain ⟨-, h8, -, -⟩ := h3 h7
    have h9 := hb.sq_mul_turn_mul_le j _ (h2 h7)
    rw [h1, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    calc μ ^ 2 * N.height j t * deriv (m j) t * 2 ≤
          μ ^ 2 * (R * (N.turn j (0, t)).im) * deriv (m j) t * 2 := by gcongr
      _ = R * (μ ^ 2 * (N.turn j (0, t)).im * deriv (m j) t) * 2 := by ring
      _ ≤ R * (k * μ) * 2 := by gcongr
      _ = R * (2 * (k * μ)) := by ring

end SeibergWitten.HeegaardPlug
