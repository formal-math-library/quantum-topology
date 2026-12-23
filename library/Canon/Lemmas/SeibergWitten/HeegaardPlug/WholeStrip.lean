/-
The field of a guide on the whole strip, before the neck.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideFront
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideNeck

/-!
# The field of a guide on the whole strip

Before the neck the field that follows a curve from an edge to a handle is near the lines, up to a
multiple of the size of the handle.  This also holds where its one-form is cut off.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_stripNorm_field_le`: the field on the whole strip.
-/

open Complex Filter Manifold Set Topology

namespace SeibergWitten.HeegaardPlug

/-- **The field that follows the curve** is near the lines on the whole strip, before the neck. -/
theorem IsSqueeze.exists_stripNorm_field_le {w δ σ κ ℓ : ℝ} {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] {P : ℂ → S} {ν : ℂ × ℝ → ℂ} (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) (hw : 0 < w)
    (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∃ K : ℝ, ∀ᶠ μ in 𝓝[>] 0, ∀ D f,
      IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
        let h := neckHeight H.stretch μ D
        ∀ s z t, t ≤ D - μ * d → |z.im| ≤ η * collarHeight μ h t →
          stripNorm (collarHeight μ h t)
            ((edgeGuide w σ μ d D ν h f).field η μ h (s, z, t) - (0, 1)) ≤ K * μ := by
  obtain ⟨d₀, hle⟩ := hν.exists_stripNorm_le_of_le hw hδ hσ hκ hℓ C
  refine ⟨max d₀ 3, fun d hd H => ?_⟩
  obtain ⟨K₁, hle⟩ := hle d ((le_max_left _ _).trans hd) H
  have hd2 : 2 < d := by linarith [le_max_right d₀ 3]
  obtain ⟨_, η₁, hη₁, hge⟩ := hν.exists_stripNorm_le_of_ge hw hδ hP hσ hκ hℓ C hd2 H
  refine ⟨min η₁ 1, lt_min hη₁ one_pos, fun η hη => ?_⟩
  obtain ⟨K₂, hge⟩ := hge η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  refine ⟨max 0 (max K₁ K₂), ?_⟩
  filter_upwards [hle η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩, hge, self_mem_nhdsWithin]
    with μ hle hge hμ D f hf hN
  replace hμ : 0 < μ := hμ
  have hη0 : 0 < η := hη.1
  intro h s z t htD hz
  have h0 (a : ℝ) : stripNorm a ((0, 1) - (0, 1)) ≤ max 0 (max K₁ K₂) * μ := by
    simpa [stripNorm] using mul_nonneg (le_max_left 0 (max K₁ K₂)) hμ.le
  rw [Guide.field]
  split_ifs with ht
  · exact h0 _
  replace ht : μ / 16 < t := not_le.1 ht
  rw [collarHeight_eq hμ ht.le] at hz ⊢
  rcases hz.lt_or_eq with hz | hz
  · have h1 : (z, t) ∈ guideStrip η D h := ⟨⟨by linarith, show t < D by nlinarith⟩, hz⟩
    rcases lt_or_ge μ t with h2 | h2
    · exact (((hle D f hf hN).2.1 s _ h1 h2).2 htD).trans
        (mul_le_mul_of_nonneg_right (by simp) hμ.le)
    · exact ((hge D f hf hN).2.1 s _ h1 h2).trans (mul_le_mul_of_nonneg_right (by simp) hμ.le)
  -- at the boundary of the strip the one-form is zero
  have h1 : Continuous h := (contDiff_neckHeight H.contDiff_stretch).continuous
  have h2 : 0 < h t := neckHeight_pos H.stretch_pos hμ.ne' t
  have h3 : 2 - (z.im / (η * h t / 2)) ^ 2 < 0 := by
    rw [← sq_abs, abs_div, hz, abs_of_pos (by positivity)]
    field_simp
    norm_num
  have h4 : ContinuousAt (fun x : ℝ × ℂ × ℝ => 2 - (x.2.1.im / (η * h x.2.2 / 2)) ^ 2) (s, z, t) :=
    continuousAt_const.sub ((ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).pow 2)
  have h5 : (edgeGuide w σ μ d D ν h f).cutForm (fun t => η * h t / 2) =ᶠ[𝓝 (s, z, t)] 0 := by
    filter_upwards [h4.eventually (gt_mem_nhds h3)] with x hx
    rw [Guide.cutForm, Real.smoothTransition.zero_of_nonpos hx.le, zero_smul, Pi.zero_apply]
  have h6 : curlField ((edgeGuide w σ μ d D ν h f).cutForm fun t => η * h t / 2) (s, z, t) =
      (0, 1) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [curlField, h5.fderiv_eq]
  rw [h6]
  exact h0 _

end SeibergWitten.HeegaardPlug
