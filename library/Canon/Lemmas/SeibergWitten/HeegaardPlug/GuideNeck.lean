/-
The field of a guide behind the front.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckAngle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckCutForm

/-!
# The field of a guide behind the front

Behind the front the lines are turned so that they follow a curve from the edge of a disc to a
handle. We show that the new field is near the lines, and near a multiple of the size of the handle
before the neck.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_stripNorm_le_of_le`
-/

open Complex Filter Set Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w δ σ κ ℓ : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S}
  {ν : ℂ × ℝ → ℂ}

/-- The derivatives of the edge are bounded. -/
theorem IsEdge.abs_iteratedDeriv_le {C : ℕ → ℝ} {f : ℝ × ℝ → ℂ} (hf : IsEdge σ κ ℓ C ν f)
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (k : ℕ) (s : ℝ) :
    |iteratedDeriv k (fun s => (f (s, 0)).re) s| ≤ |C k| := by
  rcases k with _ | k
  · rw [iteratedDeriv_zero]
    exact (abs_re_le_norm _).trans ((hf.norm_le s 0 (by simp [hℓ])).trans (le_abs_self _))
  · rw [iteratedDeriv_eq_iterate]
    refine (hf.abs_deriv_le hℓ s k).trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.exp_nonneg _)).trans (mul_le_of_le_one_right (abs_nonneg _) ?_))
    rw [Real.exp_le_one_iff]
    nlinarith [abs_nonneg s]

/-- **The field of a guide behind the front** is near the lines, also in the neck. -/
theorem IsSqueeze.exists_stripNorm_le_of_le (hν : IsSqueeze w δ P ν) (hw : 0 < w) (hδ : 0 < δ)
    (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ K : ℝ, ∀ η ∈ Ioc 0 1, ∀ᶠ μ in 𝓝[>] 0, ∀ D f,
      IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
      let h := neckHeight H.stretch μ D
      let E := edgeGuide w σ μ d D ν h f
      let φ := E.cutForm fun t => η * h t / 2
      ContDiffOn ℝ ∞ φ (univ ×ˢ (guideStrip η D h ∩ {p | μ < p.2})) ∧
      (∀ s, ∀ p ∈ guideStrip η D h, μ < p.2 →
        stripNorm (h p.2) (curlField φ (s, p) - (0, 1)) ≤ 1 / 16 ∧
          (p.2 ≤ D - μ * d → stripNorm (h p.2) (curlField φ (s, p) - (0, 1)) ≤ K * μ)) ∧
      (∀ s, ∀ p ∈ guideStrip (η / 2) D h, μ < p.2 → ∀ (x : ℝ) (u : ℂ × ℝ),
        stripNorm (h p.2) (fderiv ℝ (curlField φ) (s, p) (x, u)) ≤
          K * |x| + (if p.2 ≤ D - μ * d then K else K / μ) * stripNorm (h p.2) u) ∧
      ∀ s, ∀ t ∈ Ioo μ D, 0 < (E.vector (s, t)).2 ∧
        E.pairing (s, t) ((fderiv ℝ E.curve (s, t) (0, 1)).im * I, 1) ≠ 0 ∧
        (curlField φ (s, E.curve (s, t), t)).1.im = 0 ∧
        fderiv ℝ (curlField φ) (s, E.curve (s, t), t) (0, 1, 0) = 0 := by
  obtain ⟨B, hB1, hB, -⟩ := exists_jetLE_neckFade
  set c := ∑ k ∈ Finset.range 5, |C k|
  have hc : 0 ≤ c := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨d₀, hd₀, h0⟩ := hν.exists_neck_bounds hδ hσ hc (B := 16 * (2 + 16 * B)) (by positivity)
  refine ⟨d₀, fun d hd H => ?_⟩
  obtain ⟨K, hK1, h1⟩ := h0 d hd H
  refine ⟨(2 + 16 * B) * K + (5 + K) * (1 + 2 * π / |w|) * (2 + K), fun η hη => ?_⟩
  filter_upwards [h1, self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos,
    eventually_le_of_continuous (g := fun μ => K * (1 + w) * μ) (ε := η / 4) (by fun_prop)
      (by simpa using hη.1)] with μ h2 hμ hμ1 hμη D f hf hD
  intro h E φ
  have hμ0 : 0 < μ := hμ
  have hθ := hf.contDiff_re hℓ
  set θ : ℝ → ℝ := fun s => (f (s, 0)).re
  have h3 := h2 D hD θ hθ fun k hk s => (hf.abs_iteratedDeriv_le hκ hℓ k s).trans
    (Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  have hS := H.contDiff_stretch
  have hS0 := H.stretch_pos
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set β := neckAngle H.stretch μ d θ
  set X : ℝ × ℝ → ℝ := fun y => neckFade d y.2 * θ y.1
  set Y : ℝ × ℝ → ℝ := fun y => σ * deriv θ y.1 * (μ ^ 3 * neckArea H.stretch d y.2)
  have h4 (x : ℝ × ℂ × ℝ) (hx : x.2.2 ∈ Ioo μ D) :
      φ x = neckFactor η h x • neckForm w μ D H.stretch β X Y x := by
    rw [← form_edgeGuide hf hℓ hσ2 hμ0 hS hS0 (fun s t ht => (h3 s t ht).1) hx]
    rfl
  have h5 (x : ℝ × ℂ × ℝ) (hx : x.2.2 ∈ Ioo μ D) :
      φ =ᶠ[𝓝 x] fun x => neckFactor η h x • neckForm w μ D H.stretch β X Y x := by
    have h6 : Continuous fun x : ℝ × ℂ × ℝ => x.2.2 := by fun_prop
    filter_upwards [h6.continuousAt.eventually (Ioo_mem_nhds hx.1 hx.2)] with y hy
    exact h4 y hy
  have hh (t : ℝ) : h t = (μ * H.stretch ((D - t) / μ)) ^ 2 := by rw [mul_pow]; rfl
  have hhc : Continuous h := by
    have := hS.continuous
    unfold h neckHeight
    fun_prop
  have hU : IsOpen {x : ℝ × ℂ × ℝ | x.2.2 ∈ Ioo μ D ∧ |x.2.1.im| < η / 2 * h x.2.2} := by
    have h6 : IsOpen {x : ℝ × ℂ × ℝ | |x.2.1.im| < η / 2 * h x.2.2} :=
      isOpen_lt (continuous_im.comp (by fun_prop)).abs
        (continuous_const.mul (hhc.comp (by fun_prop)))
    exact (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : ℝ × ℂ × ℝ => x.2.2)).inter h6
  have h6 (x : ℝ × ℂ × ℝ) (hx : x.2.2 ∈ Ioo μ D ∧ |x.2.1.im| < η / 2 * h x.2.2) :
      curlField φ x = neckField w μ D H.stretch β X Y x := by
    have h7 : φ =ᶠ[𝓝 x] neckForm w μ D H.stretch β X Y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have h8 : neckFactor η h y = 1 := by
        refine Real.smoothTransition.one_of_one_le ?_
        have h9 : 0 < η * h y.2.2 / 2 := by linarith [abs_nonneg y.2.1.im, hy.2]
        have h10 : |y.2.1.im / (η * h y.2.2 / 2)| ≤ 1 := by
          rw [abs_div, abs_of_pos h9, div_le_one h9]
          linarith [hy.2]
        have h11 := sq_le_sq' (abs_le.1 h10).1 (abs_le.1 h10).2
        linarith
      rw [h4 y hy.1, h8, one_smul]
    have h8 := h3 x.1 x.2.2 hx.1
    obtain ⟨b, -, hb, -⟩ := h8.2.2.2.2
    rw [← curlField_neckForm hw.ne' hμ0.ne' hS (hS0 _).ne' hb.1 h8.2.2.1.1 h8.2.2.2.1.1]
    simp only [curlField, h7.fderiv_eq]
    rfl
  have h7 (x : ℝ × ℂ × ℝ) (hx : x.2.2 ∈ Ioo μ D ∧ |x.2.1.im| < η / 2 * h x.2.2) :
      fderiv ℝ (curlField φ) x = fderiv ℝ (neckField w μ D H.stretch β X Y) x := by
    refine EventuallyEq.fderiv_eq ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    exact h6 y hy
  have h8 (y : ℝ × ℝ) {m : ℝ} (hY : |Y y| ≤ K * μ * m ^ 2) :
      |Y y| * (1 + |w|) ≤ η / 4 * m ^ 2 := by
    rw [abs_of_pos hw]
    calc _ ≤ K * μ * m ^ 2 * (1 + w) := by gcongr
      _ = K * (1 + w) * μ * m ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h9 (a m : ℝ) (h : a * (1 + |w|) ≤ η / 4 * m ^ 2) (ha : 0 ≤ a) : a ≤ η / 4 * m ^ 2 :=
    le_trans (le_mul_of_one_le_right ha (by linarith [abs_nonneg w])) h
  have hη4 (m : ℝ) : η / 4 * m ^ 2 ≤ m ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg m) (by linarith [hη.2])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨s, z, t⟩ ⟨-, hx, hx1⟩
    have hx2 : t ∈ Ioo μ D := ⟨hx1, hx.1.2⟩
    obtain ⟨-, -, g1, g2, b, -, g3, -⟩ := h3 s t hx2
    exact (((contDiffAt_neckFactor hμ0.ne' hη.1.ne' hS (hS0 _).ne').smul
      (contDiffAt_neckForm hμ0.ne' hS (hS0 _).ne' g3.1 g1.1 g2.1)).congr_of_eventuallyEq
        (h5 _ hx2)).contDiffWithinAt
  · rintro s ⟨z, t⟩ hp hpt
    have ht : t ∈ Ioo μ D := ⟨hpt, hp.1.2⟩
    obtain ⟨-, -, g1, g2, b, hb, g3, g4, g5⟩ := h3 s t ht
    have e1 : curlField φ (s, z, t) = curlField (fun x => neckFactor η h x •
        neckForm w μ D H.stretch β X Y x) (s, z, t) := by
      simp only [curlField, (h5 (s, z, t) ht).fderiv_eq]
    have e2 : |z.im| ≤ η * (μ * H.stretch ((D - t) / μ)) ^ 2 := by
      rw [← hh]
      exact hp.2.le
    have e3 := stripNorm_curlField_neckForm_le (s := s) (z := z) hB hw.ne' hμ0 hη hS (hS0 _) g3 hb
      g1.1 g2.1 ((h8 _ g2.2).trans (by gcongr; linarith [hη.1])) e2
    simp only
    rw [e1, hh]
    refine ⟨e3.trans (by linarith), fun h10 => e3.trans ?_⟩
    rw [if_pos h10] at g5
    calc _ ≤ (2 + 16 * B) * (K * μ) := by gcongr
      _ = (2 + 16 * B) * K * μ := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  · rintro s ⟨z, t⟩ hp hpt x u
    have ht : t ∈ Ioo μ D := ⟨hpt, hp.1.2⟩
    obtain ⟨-, g0, g1, g2, b, hb, g3, -, g4'⟩ := h3 s t ht
    have g4 : b + b ^ 2 * H.stretch ((D - t) / μ) ≤ if t ≤ D - μ * d then K * μ else 2 := by
      refine le_trans ?_ g4'
      gcongr
      exact le_add_of_nonneg_right (abs_nonneg _)
    have e1 : |Y (s, (D - t) / μ)| ≤ (μ * H.stretch ((D - t) / μ)) ^ 2 :=
      (h9 _ _ (h8 _ g2.2) (abs_nonneg _)).trans (hη4 _)
    have e2 : |z.im| ≤ (μ * H.stretch ((D - t) / μ)) ^ 2 := by
      rw [← hh]
      refine hp.2.le.trans (mul_le_of_le_one_left ?_ (by linarith [hη.2]))
      rw [hh]
      positivity
    have e3 : K * μ ≤ 1 := by nlinarith [hη.2, mul_pos (mul_pos (by linarith : 0 < K) hw) hμ0]
    have hb0 := g3.nonneg
    have hS1 := hS0 ((D - t) / μ)
    set c₅ := (5 + K) * (1 + 2 * π / |w|)
    have hc₅ : 0 ≤ c₅ := by positivity
    simp only
    rw [hh, h7 _ ⟨ht, hp.2⟩]
    refine (stripNorm_fderiv_neckField_le hw.ne' hμ0 hS hS1 (by linarith) g0 g3 hb g1
      (g2.mono (mul_le_of_le_one_left (sq_nonneg _) e3)) e2 x u).trans ?_
    have e4 : 0 ≤ stripNorm ((μ * H.stretch ((D - t) / μ)) ^ 2) u := by
      unfold stripNorm
      positivity
    generalize stripNorm ((μ * H.stretch ((D - t) / μ)) ^ 2) u = n at *
    have e5 : 0 ≤ |x| + n / μ := by positivity
    split_ifs at g4 ⊢ with h10
    · calc _ ≤ c₅ * (K * μ) * (|x| + n / μ) := by gcongr
        _ = c₅ * K * (μ * |x|) + c₅ * K * n := by field_simp
        _ ≤ c₅ * K * (1 * |x|) + c₅ * K * n := by
          gcongr
          exact hμ1.2
        _ ≤ _ := by
          have : 0 ≤ ((2 + 16 * B) * K + c₅ * 2) * (|x| + n) := by positivity
          linarith
    · calc _ ≤ c₅ * 2 * (|x| + n / μ) := by gcongr
        _ ≤ ((2 + 16 * B) * K + c₅ * (2 + K)) * (|x| + n / μ) := by
          gcongr
          have : 0 ≤ (2 + 16 * B) * K + c₅ * K := by positivity
          linarith
        _ = _ := by ring
  · intro s t ht
    obtain ⟨g, -, g1, g2, b, -, g3, -⟩ := h3 s t ht
    have e1 := vector_edgeGuide w hf hℓ hσ2 hμ0 ht hS (hS0 _) g
    have e2 : E.curve (s, t) = ⟨X (s, (D - t) / μ), Y (s, (D - t) / μ)⟩ :=
      edgeCurve_eq hμ0 ht.1.le ht.2.le
    have e3 : |Y (s, (D - t) / μ)| < η / 2 * h t := by
      rw [hh]
      refine (h9 _ _ (h8 _ g2.2) (abs_nonneg _)).trans_lt ?_
      have := mul_pos hη.1 (pow_pos (mul_pos hμ0 (hS0 ((D - t) / μ))) 2)
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]
      exact Real.cos_arctan_pos _
    · rw [Guide.pairing_eq (neckHeight_pos hS0 hμ0.ne' t) (if_neg ht.1.not_gt)
        (by rw [e1, ofReal_im]), e1]
      exact (Real.cos_arctan_pos _).ne'
    · rw [e2, h6 _ ⟨ht, e3⟩, neckField]
      simp
    · rw [e2, h7 _ ⟨ht, e3⟩, show ((0 : ℝ), (1 : ℂ), (0 : ℝ)) = (0, ((1 : ℂ), (0 : ℝ))) from rfl,
        fderiv_neckField hμ0.ne' hS (hS0 _).ne' g3.1 g1.1 g2.1]
      simp [Prod.mk_zero_zero]
      rfl

end SeibergWitten.HeegaardPlug
