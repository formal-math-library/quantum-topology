/-
The linearised equation of a holomorphic curve along an edge of a page.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneEdge
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartSolution

/-!
# Strips along an edge

In coordinates near an edge of a page the linearised equation of a holomorphic curve has a wall
behind the edge, which ends behind a barrier. It can be solved there, up to an error from cutting
off the solutions in the page. The errors are near finitely many functions, which depend on the
equation in the page only.

## Main result

* `SeibergWitten.VortexSurface.exists_isNearlySolvable_of_edge`
-/

open Complex SeibergWitten.DiscSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Strips along an edge**: the equation can be solved up to finitely many values in the page, and
a small error. The set of the values depends only on the equation in the page. -/
theorem exists_isNearlySolvable_of_edge {K : ℝ} (hK : 0 < K) : ∃ c₀ > 0, ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε > 0, ∃ a : ℝ, ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → ℓ ≤ 1 → κ * ℓ ≤ c₀ → ∀ {τ K₁ : ℝ} {J : Set ℝ}
      {S₀ : ℂ → ℂ →L[ℝ] ℂ} {β : ℝ → ℝ}, |τ| = 1 → 1 ≤ K₁ → IsOpen J →
      ContDiffOn ℝ ∞ S₀ {z | z.im ∈ J ∧ z.re ∈ Ioo (ℓ / 16) ℓ} → ContDiff ℝ ∞ β →
      HasCompactSupport β → (∀ x, β x ∈ Icc 0 1 ∧ |deriv β x| ≤ ε) → tsupport β ⊆ J →
      ∃ (b : ℂ → ℂ →L[ℝ] ℂ) (T : Set (ℂ → ℂ)), ContDiff ℝ ∞ b ∧
        tsupport b ⊆ {z | z.im ∈ tsupport β ∧ z.re ∈ Icc (ℓ / 4) (ℓ / 2)} ∧ T.Finite ∧
        (∀ f ∈ T, IsPlaneTest {z | z.im ∈ J ∧ z.re ∈ Ioo (ℓ / 16) ℓ} f) ∧ ∃ r₀ > 0,
        ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
          {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
          {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
          {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
          {r t x₀ x₁ : ℝ} {p : ℂ} {S : Set ℝ} {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ}
          {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {Z Z' : Set (ℝ × Y)}, 0 < r → r ≤ r₀ →
          |t| ≤ ℓ / 16 → IsWallOperator K κ ℓ r τ p (-p) univ S m c A A' Q →
          IsBarrier a r univ S m x₀ x₁ →
          (∀ z, z.im ∈ J → z.re ∈ Ioo (ℓ / 8) (7 / 8 * ℓ) → Q z = S₀ (z + t)) →
          IsRetraction e σ d foot R → IsCurveChart he u v σ P B d foot K₁
            {z | z.im ∈ J ∧ z.re ∈ Ioo (x₁ - 2 * r) (7 / 8 * ℓ)} F k k' A A' Q →
          (∀ z : ℂ, z.im ∈ J → |z.im| ≤ 2 * |(F z).1| + 1) →
          (∀ p ∈ Z, σ p.1 p.2 = 0 → ∃ z, β z.im = 1 ∧ z.re ∈ Icc x₀ (ℓ / 8) ∧ F z = p) →
          (∀ z : ℂ, z.im ∈ J → z.re ∈ Icc (x₁ - r) (5 / 8 * ℓ) → F z ∈ Z') →
            IsNearlySolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z')
              (C * K₁) (C * K₁ ^ 2 * ε) {s | IsTestField univ s ∧
                IsConormal he u v σ s ∧
                (∀ t' y, σ t' y = 0 → (t', y) ∉ F '' {z | z + t ∈ tsupport b} → s t' y = 0) ∧
                  ∃ f ∈ T, ∀ z : ℂ, z.im ∈ J → z.re ∈ Ioo (x₁ - 2 * r) (7 / 8 * ℓ) →
                    s (F z).1 (F z).2 = k' z (b (z + t) (f (z + t)))} := by
  obtain ⟨c₀, hc₀, C, hC, h1⟩ := exists_isPlaneSolvable_of_edge hK
  refine ⟨c₀, hc₀, C, hC, fun ε hε => ?_⟩
  obtain ⟨a, h1⟩ := h1 ε hε
  refine ⟨a, fun κ ℓ hκ hℓ hℓ1 hκℓ τ K₁ J S₀ β hτ hK₁ hJ hS₀ hβ hβc hβ1 hβJ => ?_⟩
  obtain ⟨b, T, hb, hbs, hT, hTJ, r₀, hr₀, h1⟩ := h1 κ ℓ hκ hℓ hℓ1 hκℓ hτ hJ hS₀ hβ hβc hβ1 hβJ
  have hK₀ : 0 < K₁ := zero_lt_one.trans_le hK₁
  have hb' : tsupport (fun z => √K₁ • b z) = tsupport b :=
    congrArg closure (Function.support_const_smul_of_ne_zero _ b (Real.sqrt_pos.2 hK₀).ne')
  refine ⟨fun z => √K₁ • b z, T, hb.const_smul _, by rwa [hb'], hT, fun f hf => (hTJ f hf).mono
    fun z hz => ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩, r₀, hr₀, ?_⟩
  intro e he u v σ P B d foot R r t x₀ x₁ p S m c A A' Q F k k' Z Z' hr hrr ht hW hbar hQ hd hF hFim
    hZ hZ'
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  obtain ⟨hA1, hA2, hA3, -⟩ := hW.contDiffOn
  have hx₁ : x₁ ≤ 0 := hbar.le.trans hbar.nonpos
  have hβJ' {z : ℂ} (hz : β z.im = 1) : z.im ∈ tsupport β := subset_tsupport _ (by
    show β z.im ≠ 0
    rw [hz]
    exact one_ne_zero)
  have hshift {E : Type} [NormedAddCommGroup E] (f : ℂ → E) {z : ℂ}
      (hz : z ∈ tsupport fun z => f (z + t)) : z + t ∈ tsupport f :=
    tsupport_comp_subset_preimage f (continuous_add_const (t : ℂ)) hz
  have hbf (f : ℂ → ℂ) : Function.support (fun z => b (z + t) (f (z + t))) ⊆
      (Function.support fun z => f (z + t)) ∩ Function.support fun z => b (z + t) :=
    fun z hz => ⟨fun h => hz (by simp [h]), fun h => hz (by simp [h])⟩
  refine (hF.isNearlySolvable hd hK₁ (h1 hr hrr ht hW hbar hQ) isOpen_univ hA1.continuousOn
    hA2.continuousOn hA3.continuousOn
    ((isClosed_singleton.preimage (hβ.continuous.comp continuous_im)).inter
      (isClosed_Icc.preimage continuous_re)) (fun z hz => ⟨hβJ' hz.1, ?_, ?_⟩)
    (fun z hz => ⟨hβJ hz.1, ?_, ?_⟩) (subset_univ _) ?_ (fun p hp h0 => ?_) (fun s => ?_)
    fun z hz => hZ' z (hβJ hz.1) hz.2).mono (by positivity) (mul_comm K₁ C).le (by positivity) ?_ ?_
  · linarith [hz.2.1, hbar.le]
  · linarith [hz.2.2]
  · linarith [hz.2.1]
  · linarith [hz.2.2]
  · rintro h ⟨f, hf, hh⟩
    have h2 : IsPlaneTest univ fun z => f (z + t) :=
      ⟨(hTJ f hf).contDiff.comp (contDiff_id.add contDiff_const),
        (hTJ f hf).hasCompactSupport.comp_homeomorph (Homeomorph.addRight (t : ℂ)), subset_univ _⟩
    have h3 := h2.clm_apply (hb.comp (contDiff_id.add (contDiff_const (c := (t : ℂ)))))
    rw [funext hh]
    refine ⟨h3.contDiff, h3.hasCompactSupport, fun z hz => ?_⟩
    obtain ⟨h4, h5, h6⟩ := (hTJ f hf).tsupport_subset
      (hshift f (closure_mono ((hbf f).trans inter_subset_left) hz))
    simp only [add_im, ofReal_im, add_zero, add_re, ofReal_re] at h4 h5 h6
    exact ⟨h4, by linarith, by linarith⟩
  · obtain ⟨z, h1, h2, h3⟩ := hZ p hp h0
    exact ⟨z, ⟨h1, h2⟩, h3⟩
  · refine ⟨|x₀| + ℓ + (2 * s + 1), fun z hz h1 => (norm_le_abs_re_add_abs_im z).trans
      (add_le_add ?_ ((hFim z (hβJ (hβJ' hz.1))).trans (by linarith)))⟩
    have h2 := hz.2.1
    have h3 := hz.2.2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le x₀, abs_nonneg x₀]
  · nlinarith [mul_nonneg (mul_nonneg hC hε.le) (mul_nonneg hK₀.le (sub_nonneg.2 hK₁))]
  · rintro s ⟨hs, hsc, h, ⟨f, hf, hh⟩, hs0, hsf⟩
    refine ⟨hs, hsc, fun t' y h0 hn => hs0 t' y h0 fun ⟨z, hz, hzt⟩ => hn ⟨z, ?_, hzt⟩, f, hf,
      fun z h1 h2 => ?_⟩
    · rw [funext hh] at hz
      exact hb' ▸ hshift b (closure_mono ((hbf f).trans inter_subset_right) hz)
    · rw [hsf z ⟨h1, h2⟩, hh]
      rfl

end SeibergWitten.VortexSurface
