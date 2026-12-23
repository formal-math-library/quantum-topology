/-
The explicit field of a holomorphic section and the solutions in a tube near the sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.FarTube
import Canon.Lemmas.SeibergWitten.VortexEnd.HolomorphicError
import Canon.Lemmas.SeibergWitten.VortexEnd.SectionSize
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetComparison
import Canon.Lemmas.SeibergWitten.VortexEnd.SimpleRoot
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeDifference

/-!
# The explicit field near the sheets

In a flat tube let a normal section be given by polynomials, and holomorphic. Where all roots but
one are far away, its explicit field is close to the field of the solution with the same zeros.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_norm_sub_tubeForm_le_of_simple`.
-/

open Complex Filter InnerProductSpace Laplacian Manifold MonopoleFloer Polynomial
open FurtherProofs.MonopoleKnot hiding pathDeriv
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Points of a tube in terms of the flat coordinates. -/
theorem exists_flatPoint_eq {ς ν ρ r d s : ℝ} {p : ℝ × ℂ} {b w : ℂ} (hς : ς = 1 ∨ ς = -1)
    (hρ : 0 < ρ) (hd : 0 < d) (hp : ‖p.2‖ < r)
    (h : ρ ^ 2 * ‖b - ς * (flatPoint ν ρ s p).1‖ ^ 2 + ‖w - (flatPoint ν ρ s p).2‖ ^ 2 ≤
      (d / (1 + |ν| * r) * ρ) ^ 2) :
    ∃ (s' : ℝ) (p' : ℝ × ℂ), flatPoint ν ρ s' p' = (ς * b, w) ∧ |s' - s| ≤ d ∧ ‖p' - p‖ ≤ d := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hp
  set δ := d / (1 + |ν| * r) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδd : δ * (1 + |ν| * r) = d := div_mul_cancel₀ _ (by positivity)
  have hδ1 : δ ≤ d := div_le_self hd.le (le_add_of_nonneg_right (by positivity))
  set c := flatPoint ν ρ s p with hc
  have h1 : ‖b - ς * c.1‖ ≤ δ := by
    have h2 := (le_add_of_nonneg_right (sq_nonneg _)).trans h
    rw [← mul_pow, mul_comm δ] at h2
    exact le_of_mul_le_mul_left ((sq_le_sq₀ (by positivity) (by positivity)).1 h2) hρ
  have h2 : ‖w - c.2‖ ≤ δ * ρ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ((le_add_of_nonneg_left (by positivity)).trans h)
  have h3 : ‖ς * b - c.1‖ ≤ δ := by
    refine le_trans (le_of_eq ?_) h1
    rcases hς with rfl | rfl
    · simp
    · rw [← norm_neg]
      congr 1
      push_cast
      ring
  have hρ0 := ofReal_ne_zero.2 hρ.ne'
  refine ⟨(ς * b).re, ((ς * b).im, exp (ν * (ς * b).im * I) * w / ρ), ?_, ?_, ?_⟩
  · refine Prod.ext rfl ?_
    change ρ * exp (-(ν * (ς * b).im * I)) * (exp (ν * (ς * b).im * I) * w / ρ) = w
    rw [exp_neg]
    field_simp
  · exact ((abs_re_le_norm (ς * b - c.1)).trans h3).trans hδ1
  · have h4 : |(ς * b).im - p.1| ≤ δ := (abs_im_le_norm (ς * b - c.1)).trans h3
    refine max_le (h4.trans hδ1) ?_
    change ‖exp (ν * (ς * b).im * I) * w / ρ - p.2‖ ≤ d
    have h5 : exp (ν * (ς * b).im * I) * w / ρ - p.2 = exp (ν * (ς * b).im * I) * ((w - c.2) / ρ) +
        (exp (I * (ν * ((ς * b).im - p.1) : ℝ)) - 1) * p.2 := by
      have h6 : exp (I * (ν * ((ς * b).im - p.1) : ℝ)) =
          exp (ν * (ς * b).im * I) * exp (-(ν * p.1 * I)) := by
        rw [← exp_add]
        push_cast
        ring_nf
      rw [h6, hc, flatPoint]
      field_simp
      ring
    have h6 : ‖exp (ν * (ς * b).im * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
    have h7 : ‖exp (ν * (ς * b).im * I) * ((w - c.2) / ρ)‖ ≤ δ := by
      rw [norm_mul, h6, one_mul, norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]
      exact h2
    have h8 : ‖(exp (I * (ν * ((ς * b).im - p.1) : ℝ)) - 1) * p.2‖ ≤ |ν| * δ * r := by
      rw [norm_mul]
      refine mul_le_mul (Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_) hp.le (norm_nonneg _)
        (by positivity)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left h4 (abs_nonneg ν)
    rw [h5]
    refine (norm_add_le_of_le h7 h8).trans_eq ?_
    rw [← hδd]
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}
  {κ ν ς S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {f : ℂ → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hκ : 0 < κ)
  (hf : IsProfile κ f) (hς : ς = 1 ∨ ς = -1) (ha : IsSheets T.period (ς * ν * T.period) S a)

include hn hn1 hv hv1 hT hν hκ hf hς ha

/-- **The explicit field of a holomorphic section** is close to the solution in a tube, where all
roots but one are far away. -/
theorem IsSheets.exists_norm_sub_tubeForm_le_of_simple [CompactSpace Y] : ∃ S₀ : ℝ, S ≤ S₀ ∧
    ∀ {k c d : ℝ} {Ω : Set (ℝ × Y)} {σ σ₀ P B : ℝ → Y → ℍ[ℝ]} {R : Set (ℝ × ℝ × ℂ)}
      {θ h : ℝ → Y → ℝ}, 0 < c → 0 < d → IsNormalSection he u (fun _ => v) Ω σ P B →
      IsTubeSection he u T ν ς k a R σ₀ θ h →
      ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (g : ℂ → ℂ → ℝ), ρ₀ ≤ ρ →
        IsNearPotential κ ρ T.period (ς * ν * T.period) S 1 (sheetPolynomial ρ a) g →
        IsEndVortex κ ρ S (sheetPolynomial ρ a) g → ∀ s p,
        (∀ s' p', |s' - s| ≤ d → ‖p' - p‖ ≤ d → S₀ < ς * s' ∧ S + d ≤ ς * s' ∧ ‖p'.2‖ < T.radius ∧
          (s', p') ∈ R ∧ (s', T p') ∈ Ω ∧ σ₀ s' (T p') = σ s' (T p') ∧
          pathDirac he u P σ s' (T p') = 0 ∧ B s' (T p') = 0 ∧
          ∃ i, c ≤ ∏ j ∈ Finset.univ.erase i,
            ‖exp (-(ν * p'.1 * I)) * p'.2 - a j ⟨ς * s', ς * p'.1⟩‖) →
        ‖vortexForm he u (fun _ => v) f ρ P σ s (T p) - (tubeForm ν k ρ (fun b => g (ς * b)) s p -
            2 * pathGradient e θ s (T p))‖ ≤ C / ρ ∧
          ‖vortexSpinor κ f ρ σ B s (T p) - spinorSMul (direction he u (T p))
            (exp (θ s (T p) * I)) (tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b))
              (fun b => g (ς * b)) s p)‖ ≤ C / ρ := by
  obtain ⟨S₀, hS₀, H1⟩ := ha.exists_abs_sub_le T.period_pos hκ
  refine ⟨S₀, hS₀, fun {k c d Ω σ σ₀ P B R θ h} hc hd hσ hσ₀ => ?_⟩
  obtain ⟨K, hK, hKa⟩ := ha.exists_norm_le_of_le T.period_pos hd
  obtain ⟨H, hH⟩ := hσ₀.exists_le []
  obtain ⟨c₀, hc₀, hh⟩ := hσ₀.exists_pos
  obtain ⟨M, hM⟩ := exists_abs_sub_potential_le hf hκ m (|H| + (T.radius + K)) hc hc₀
  obtain ⟨C₂, hC₂⟩ := exists_abs_laplacian_le hn hn1 hv hv1 hT hν hf hκ hσ hσ₀.contMDiff_phase
    hσ₀.contMDiff_factor fun t y => hc₀.trans_le (hh t y)
  obtain ⟨c₁, C₁, hc₁, H2⟩ := H1 (max M 1)
  have hr := T.radius_pos
  set δ := d / 2 / (1 + |ν| * T.radius) with hδ
  have hδ0 : 0 < δ := by positivity
  have hς1 : (ς * ς : ℂ) = 1 := by rcases hς with rfl | rfl <;> simp
  set D := |C₁| * (|C₂| + 2 / (c₁ * δ) ^ 2)
  have hD : 0 ≤ D := by positivity
  refine ⟨8 * D + 2 * √(2 * κ) * Real.exp 1 * D, max (2 / δ) (D + 1),
    fun ρ g hρ hg hgv s p hq => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  have hρ3 : 1 ≤ ρ := (le_add_of_nonneg_left hD).trans hρ2
  have hρ0 : 0 < ρ := one_pos.trans_le hρ3
  -- the function of the explicit field
  set c := flatPoint ν ρ s p with hc
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ℂ → ℂ → ℝ, g₁ = fun b w =>
    let y := T (b.im, exp (ν * b.im * I) * w / ρ)
    (1 - m) * Real.log ρ + Real.log (h b.re y) + f (ρ * ‖σ b.re y‖ : ℝ) := ⟨_, rfl⟩
  have hpr : ‖p.2‖ < T.radius := (hq s p (by simpa using hd.le) (by simpa using hd.le)).2.2.1
  have hx {s' : ℝ} {p' : ℝ × ℂ} (hs' : |s' - s| ≤ d / 2) (hp' : ‖p' - p‖ ≤ d / 2) :
      ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s', p'), (x.1, T x.2) ∈ Ω ∧
        let c := flatPoint ν ρ x.1 x.2
        DifferentiableAt ℂ (fun c : ℂ × ℂ => (sheetPolynomial ρ a (ς * c.1)).eval c.2) c ∧
        σ x.1 (T x.2) = spinorSMul (direction he u (T x.2)) (exp (θ x.1 (T x.2) * I))
          ((h x.1 (T x.2) / ρ ^ m) • orbitSpinor (exp (k * x.2.1 * I) *
            (sheetPolynomial ρ a (ς * c.1)).eval c.2)) ∧
        pathDirac he u P σ x.1 (T x.2) = 0 ∧ B x.1 (T x.2) = 0 := by
    have h1 : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s', p'), |x.1 - s| < d ∧ ‖x.2 - p‖ < d :=
      (((continuous_fst.sub continuous_const).abs.tendsto (s', p')).eventually_lt_const
        (hs'.trans_lt (half_lt_self hd))).and
          (((continuous_snd.sub continuous_const).norm.tendsto (s', p')).eventually_lt_const
            (hp'.trans_lt (half_lt_self hd)))
    filter_upwards [h1] with x hx
    obtain ⟨-, h2, -, h3, h4, h5, h6, h7, -⟩ := hq x.1 x.2 hx.1.le hx.2.le
    refine ⟨h4, ?_, ?_, h6, h7⟩
    · exact (ha.differentiableAt_prod (ς := ς) (s := x.1) (by linarith)
        Finset.univ).congr_of_eventuallyEq
          (.of_forall fun c => by simp [sheetPolynomial, eval_prod])
    · have h8 : ς * (flatPoint ν ρ x.1 x.2).1 = ⟨ς * x.1, ς * x.2.1⟩ := by
        refine Complex.ext ?_ ?_ <;> simp [flatPoint]
      have h9 := eval_sheetPolynomial_mul a ρ ⟨ς * x.1, ς * x.2.1⟩
        (exp (-(ν * x.2.1 * I)) * x.2.2)
      rw [← mul_assoc] at h9
      rw [← h5, hσ₀.eq_smul x.1 x.2 h3, h8, flatPoint, h9, smul_orbitSpinor, smul_orbitSpinor]
      congr 2
      have := ofReal_ne_zero.2 hρ0.ne'
      push_cast
      field_simp
  have hball : ∀ b w : ℂ, ρ ^ 2 * ‖b - ς * c.1‖ ^ 2 + ‖w - c.2‖ ^ 2 ≤ (δ * ρ) ^ 2 →
      S₀ < b.re ∧ ∀ j, ContDiffAt ℝ 2 (fun p : ℂ × ℂ =>
        (![fun b w => g₁ (ς * b) w, g] : Fin 2 → ℂ → ℂ → ℝ) j p.1 p.2) (b, w) ∧
          |(![fun b w => g₁ (ς * b) w, g] : Fin 2 → ℂ → ℂ → ℝ) j b w -
            potential κ (sheetPolynomial ρ a b) w| ≤ max M 1 ∧
          |Δ (fun c => (![fun b w => g₁ (ς * b) w, g] : Fin 2 → ℂ → ℂ → ℝ) j c w) b +
            ρ ^ 2 * Δ ((![fun b w => g₁ (ς * b) w, g] : Fin 2 → ℂ → ℂ → ℝ) j b) w -
            κ * ρ ^ 2 * (‖endSection (sheetPolynomial ρ a)
              ((![fun b w => g₁ (ς * b) w, g] : Fin 2 → ℂ → ℂ → ℝ) j) b w‖ ^ 2 - 1)| ≤
                ρ ^ 2 * (|C₂| / ρ ^ 2) := by
    intro b w hbw
    obtain ⟨s', p', hflat, hs', hp'⟩ := exists_flatPoint_eq hς hρ0 (half_pos hd) hpr hbw
    obtain ⟨h1, h2, h3, h4, -, h5, -, -, i, hi⟩ := hq s' p' (hs'.trans (half_le_self hd.le))
      (hp'.trans (half_le_self hd.le))
    obtain ⟨h6, h7⟩ := hC₂ ρ k s' p' m (fun b => sheetPolynomial ρ a (ς * b)) g₁ hρ0
      (fun b => monic_prod_X_sub_C _ _) h3 (hx hs' hp') hg₁
    have e1 : b = ⟨ς * s', ς * p'.1⟩ := by
      have e2 : (⟨s', p'.1⟩ : ℂ) = ς * b := congrArg Prod.fst hflat
      rw [← one_mul b, ← hς1, mul_assoc, ← e2]
      refine Complex.ext ?_ ?_ <;> simp
    have hb : S₀ < b.re := by rw [e1]; exact h1
    have hbS : S < b.re := hS₀.trans_lt hb
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hρ0.ne')]
    refine ⟨hb, Fin.forall_fin_two.2 ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
    · rw [hflat] at h6
      exact h6.comp (b, w) (f := fun c : ℂ × ℂ => (ς * c.1, c.2))
        ((contDiffAt_const.mul contDiffAt_fst).prodMk contDiffAt_snd)
    · refine le_trans (le_of_eq ?_) ((hM ρ (h s' (T p')) (fun j => a j b)
        (exp (-(ν * p'.1 * I)) * p'.2) i hρ3 (hh _ _) ?_ (fun j => ?_) (by rwa [e1])).trans
          (le_max_left M 1))
      · have e2 : w = ρ * (exp (-(ν * p'.1 * I)) * p'.2) :=
          (congrArg Prod.snd hflat).symm.trans (mul_assoc _ _ _)
        have e3 : exp (ν * p'.1 * I) * (ρ * exp (-(ν * p'.1 * I)) * p'.2) / ρ = p'.2 := by
          have := ofReal_ne_zero.2 hρ0.ne'
          rw [exp_neg]
          field_simp
        have e4 : g₁ (ς * b) w = g₁ (flatPoint ν ρ s' p').1 (flatPoint ν ρ s' p').2 := by rw [hflat]
        have e5 := hσ₀.norm_eq hT h3 h4
        rw [h5, ← e1] at e5
        change |g₁ (ς * b) w - _| = _
        rw [e4, ← e2, hg₁]
        simp only [flatPoint, e3, e5]
        rfl
      · exact ((le_abs_self _).trans ((hH s' (T p')).2.trans (le_abs_self H))).trans
          (le_add_of_nonneg_right (by positivity))
      · have e2 : ‖exp (-(ν * p'.1 * I)) * p'.2‖ ≤ T.radius := by
          rw [norm_mul, ← neg_mul, ← ofReal_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
          exact h3.le
        exact (norm_sub_le_of_le e2 (hKa j b (by rw [e1]; exact h2)).1).trans
          (le_add_of_nonneg_left (abs_nonneg H))
    · rw [hflat] at h6 h7
      have h8 : ContDiffAt ℝ 2 (fun c => g₁ c w) (ς • b) := by
        rw [real_smul]
        exact h6.comp (ς * b : ℂ) (f := fun c => (c, w)) (contDiffAt_id.prodMk contDiffAt_const)
      have h9 := h8.laplacian_comp_smul
      have h10 : ς ^ 2 = 1 := by rcases hς with rfl | rfl <;> norm_num
      simp only [real_smul, h10, one_smul] at h9
      refine le_trans (le_of_eq ?_) (h7.trans (le_abs_self C₂))
      change |Δ (fun c => g₁ (ς * c) w) b + _ - κ * ρ ^ 2 *
        (‖(sheetPolynomial ρ a b).eval w * Real.exp (g₁ (ς * b) w)‖ ^ 2 - 1)| = _
      rw [h9, endSection, ← mul_assoc, hς1, one_mul]
      rfl
    · exact (contDiffOn_infty.1 hg.contDiffOn 2).contDiffAt
        ((isOpen_lt continuous_const (continuous_re.comp continuous_fst)).mem_nhds hbS)
    · exact (hg.abs_sub_le hρ0.ne' hbS w).trans (le_max_right M 1)
    · change |Δ (fun c => g c w) b + ρ ^ 2 * Δ (g b) w - _| ≤ _
      rw [hgv b w hbS]
      simp
  have hδρ : 2 ≤ δ * ρ := by rwa [div_le_iff₀' hδ0] at hρ1
  obtain ⟨h1, h2, h3⟩ := H2 ρ (δ * ρ) (|C₂| / ρ ^ 2) ![fun b w => g₁ (ς * b) w, g] (ς * c.1) c.2 hρ3
    (one_lt_two.trans_le hδρ) hball
  obtain ⟨h0, h4⟩ := hball (ς * c.1) c.2 (by simp; positivity)
  have hC₁ : C₁ * (|C₂| / ρ ^ 2 + Real.exp (-(c₁ * (δ * ρ)))) ≤ D / ρ ^ 2 := by
    have h5 : Real.exp (-(c₁ * (δ * ρ))) ≤ 2 / (c₁ * δ) ^ 2 / ρ ^ 2 := by
      have h6 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ c₁ * (δ * ρ))
      have h7 : 0 < c₁ * (δ * ρ) := by positivity
      have h8 : (c₁ * (δ * ρ)) ^ 2 = (c₁ * δ) ^ 2 * ρ ^ 2 := by ring
      rw [Real.exp_neg, div_div, ← one_div_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc _ ≤ |C₁| * (|C₂| / ρ ^ 2 + 2 / (c₁ * δ) ^ 2 / ρ ^ 2) :=
          mul_le_mul (le_abs_self C₁) (by linarith) (by positivity) (abs_nonneg C₁)
      _ = D / ρ ^ 2 := by ring
  have hςc : ς * (ς * c.1) = c.1 := by rw [← mul_assoc, hς1, one_mul]
  obtain ⟨h5, h6⟩ := vortexForm_eq_tubeForm hn hT hν hf hρ0 hσ.contMDiff_form hσ₀.contMDiff_phase
    hσ₀.contMDiff_factor (fun t y => hc₀.trans_le (hh t y))
    (R := fun b => sheetPolynomial ρ a (ς * b)) (fun b => monic_prod_X_sub_C _ _) hpr
    ((hx (s' := s) (p' := p) (by simpa using (half_pos hd).le)
      (by simpa using (half_pos hd).le)).mono fun x hx => hx.2) hg₁
  constructor
  · let L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
      (ς • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by
      rw [one_mul]
      refine max_le ?_ (norm_snd_le c)
      show ‖ς • c.1‖ ≤ ‖c‖
      rw [norm_smul]
      obtain rfl | rfl := hς <;> simpa using norm_fst_le c
    have h7 : DifferentiableAt ℝ (fun c : ℂ × ℂ => g₁ (ς * c.1) c.2) (L c) :=
      (h4 0).1.differentiableAt two_ne_zero
    have h8 : DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) (L c) :=
      (h4 1).1.differentiableAt two_ne_zero
    have h9 : (fun c : ℂ × ℂ => g₁ (ς * c.1) c.2) ∘ L = fun c => g₁ c.1 c.2 := funext fun c => by
      show g₁ (ς * (ς * c.1)) c.2 = _
      rw [← mul_assoc, hς1, one_mul]
    have h10 := norm_tubeForm_sub_le_add (k := k) hρ0.le hc.symm (g := g₁)
      (g' := fun b => g (ς * b)) (h9 ▸ h7.comp c L.differentiableAt)
      (h8.comp c L.differentiableAt)
    have h11 : ‖fderiv ℝ (fun c : ℂ × ℂ => g₁ c.1 c.2 - g (ς * c.1) c.2) c‖ ≤ ρ * (D / ρ ^ 2) := by
      have h12 := ((h7.fun_sub h8).hasFDerivAt.comp c L.hasFDerivAt).fderiv
      have h13 : (fun c : ℂ × ℂ => g₁ (ς * c.1) c.2 - g c.1 c.2) ∘ L =
          fun c => g₁ c.1 c.2 - g (ς * c.1) c.2 :=
        funext fun c => congrArg (· - g (ς * c.1) c.2) (congrFun h9 c)
      rw [h13] at h12
      rw [h12]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hL).trans (h2.trans ?_))
      rw [mul_comm C₁, mul_assoc]
      exact mul_le_mul_of_nonneg_left hC₁ hρ0.le
    have h12 : ‖fderiv ℝ (fun w => g₁ c.1 w - g (ς * c.1) w) c.2‖ ≤ D / ρ ^ 2 := by
      refine le_trans (le_of_eq ?_) (h3.trans hC₁)
      congr 2
      funext w
      show _ = g₁ (ς * (ς * c.1)) w - _
      rw [hςc]
      rfl
    rw [h5, sub_sub_sub_cancel_right]
    refine h10.trans ((mul_le_mul_of_nonneg_left (add_le_add h11
      (mul_le_mul_of_nonneg_left h12 hρ0.le)) zero_le_four).trans ?_)
    rw [le_div_iff₀ hρ0]
    have h13 : 0 ≤ 2 * √(2 * κ) * Real.exp 1 * D := by positivity
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right h13)
    field_simp
    ring
  · have h7 : |g₁ c.1 c.2 - g (ς * c.1) c.2| ≤ D / ρ ^ 2 := by
      refine le_trans (le_of_eq ?_) (h1.trans hC₁)
      show _ = |g₁ (ς * (ς * c.1)) c.2 - _|
      rw [hςc]
      rfl
    have h8 : |g₁ c.1 c.2 - g (ς * c.1) c.2| ≤ 1 := h7.trans (div_le_one_of_le₀
      (((le_add_of_nonneg_right zero_le_one).trans hρ2).trans (le_self_pow₀ hρ3 two_ne_zero))
        (by positivity))
    have h9 := norm_tubeSpinor_sub_le (κ := κ) (k := k) hρ0.le
      (P := fun b => sheetPolynomial ρ a (ς * b)) hc.symm (g := g₁) (g' := fun b => g (ς * b)) h8
    have h10 : ‖endSection (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) c.1 c.2‖ ≤
        Real.exp 1 := by
      have h11 := (potential_spec hκ (monic_prod_X_sub_C (fun i => ρ * a i (ς * c.1))
        Finset.univ)).2.norm_le_one c.2
      have h12 := (le_abs_self _).trans (hg.abs_sub_le hρ0.ne' (hS₀.trans_lt h0) c.2)
      change ‖(sheetPolynomial ρ a (ς * c.1)).eval c.2 *
        Real.exp (potential κ (sheetPolynomial ρ a (ς * c.1)) c.2)‖ ≤ 1 at h11
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h11
      rw [endSection, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h13 : Real.exp (g (ς * c.1) c.2) ≤
          Real.exp (potential κ (sheetPolynomial ρ a (ς * c.1)) c.2) * Real.exp 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      refine (mul_le_mul_of_nonneg_left h13 (norm_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (Real.exp_pos 1).le h11
    rw [h6, spinorSMul, spinorSMul, ← sub_mul]
    change ‖spinorSMul (direction he u (T p)) (exp (θ s (T p) * I)) (_ - _)‖ ≤ _
    rw [norm_spinorSMul (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 (T p))
      (norm_exp_ofReal_mul_I _)]
    refine h9.trans ((mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h10
      zero_le_two) h7 (abs_nonneg _) (by positivity)) (by positivity)).trans ?_)
    rw [le_div_iff₀ hρ0]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by positivity : 0 ≤ 8 * D))
    field_simp

end SeibergWitten.VortexEnd
