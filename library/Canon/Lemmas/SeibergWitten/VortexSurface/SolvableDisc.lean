/-
The linearised equation of a holomorphic curve on small discs.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneDisc
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartSolution

/-!
# Solutions on small discs of a holomorphic curve

On small discs of a holomorphic curve the linearised equation has solutions that are small. They are
cut off near the edge of the disc, so the equation can be solved up to finitely many values.

## Main result

* `SeibergWitten.VortexSurface.exists_isNearlySolvable_of_disc`
-/

open Metric SeibergWitten.DiscSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Small discs**: near a point of a curve the equation can be solved up to finitely many values.
The set of the values depends only on the equation in the coordinates. -/
theorem exists_isNearlySolvable_of_disc {W : Set ℂ} (hW : IsOpen W) {A A' Q : ℂ → ℂ →L[ℝ] ℂ}
    (hA : ContDiffOn ℝ ∞ A W) (hA' : ContDiffOn ℝ ∞ A' W) (hQ : ContDiffOn ℝ ∞ Q W)
    (hAA' : IsPlaneElliptic A A' W) {z₀ : ℂ} (hz₀ : z₀ ∈ W) {K : ℝ} (hK : 1 ≤ K) :
    ∃ ρ > 0, ∃ b : ℂ → ℂ →L[ℝ] ℂ, closedBall z₀ (2 * ρ) ⊆ W ∧ ContDiff ℝ ∞ b ∧
      tsupport b ⊆ {z | ρ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 / 2 * ρ} ∧ ∀ ε > 0, ∃ T : Set (ℂ → ℂ),
      T.Finite ∧ (∀ f ∈ T, IsPlaneTest (ball z₀ (2 * ρ)) f) ∧
      ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}
        {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
        {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {Z Z' : Set (ℝ × Y)}, IsRetraction e σ d foot R →
        IsCurveChart he u v σ P B d foot K (ball z₀ (2 * ρ)) F k k' A A' Q →
        (∀ p ∈ Z, σ p.1 p.2 = 0 → ∃ z, ‖z - z₀‖ ≤ ρ ∧ F z = p) →
        (∀ z, ‖z - z₀‖ ≤ 3 / 2 * ρ → F z ∈ Z') →
          IsNearlySolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z')
            (2 * K) (16 * K ^ 2 * ε) {s | IsTestField univ s ∧ IsConormal he u v σ s ∧
              (∀ t y, σ t y = 0 → (t, y) ∉ F '' tsupport b → s t y = 0) ∧
                ∃ f ∈ T, ∀ z, ‖z - z₀‖ < 2 * ρ → s (F z).1 (F z).2 = k' z (b z (f z))} := by
  have hK0 : 0 < K := one_pos.trans_le hK
  obtain ⟨ρ, hρ, b, hρW, hb, hbρ, h⟩ := exists_isPlaneSolvable_of_disc hW hA hA' hQ hAA' hz₀
  have hb' : tsupport (fun z => √K • b z) = tsupport b :=
    congrArg closure (Function.support_const_smul_of_ne_zero _ b (Real.sqrt_pos.2 hK0).ne')
  refine ⟨ρ, hρ, fun z => √K • b z, hρW, hb.const_smul _, by rwa [hb'], fun ε hε => ?_⟩
  obtain ⟨T, hT, hTρ, h⟩ := h ε hε
  refine ⟨T, hT, hTρ, ?_⟩
  intro e he u v σ P B d foot R F k k' Z Z' hd hF hZ hZ'
  have hbf {f g : ℂ → ℂ} (hg : ∀ z, g z = b z (f z)) : tsupport g ⊆ tsupport b :=
    closure_mono fun z hz hz' => hz ((hg z).trans (by rw [hz', zero_apply]))
  have h32 : closedBall z₀ (3 / 2 * ρ) ⊆ ball z₀ (2 * ρ) := closedBall_subset_ball (by linarith)
  have h2 : closedBall z₀ (3 / 2 * ρ) ⊆ W := (closedBall_subset_closedBall (by linarith)).trans hρW
  refine (hF.isNearlySolvable hd hK h hW hA.continuousOn hA'.continuousOn hQ.continuousOn
    isClosed_closedBall (closedBall_subset_closedBall (by linarith)) h32 h2 ?_ (Z := Z) (Z' := Z')
    (fun p hp h0 => ?_) (fun _ => ⟨‖z₀‖ + ρ, fun z hz _ => norm_le_of_mem_closedBall hz⟩)
    fun z hz => hZ' z (mem_closedBall_iff_norm.1 hz)).mono (by positivity) (mul_comm K 2).le
      (by positivity) ?_ ?_
  · rintro g ⟨f, hf, hg⟩
    exact (funext hg : g = _) ▸ (hTρ f hf).clm_apply hb
  · obtain ⟨z, hz, hzp⟩ := hZ p hp h0
    exact ⟨z, mem_closedBall_iff_norm.2 hz, hzp⟩
  · nlinarith [mul_nonneg hK0.le hε.le]
  · rintro s ⟨hs, hsc, g, ⟨f, hf, hg⟩, hs0, hsg⟩
    refine ⟨hs, hsc, fun t y h0 hn => hs0 t y h0 fun h => hn (hb' ▸ image_mono (hbf hg) h), f, hf,
      fun z hz => ?_⟩
    rw [hsg z (mem_ball_iff_norm.2 hz), hg]
    rfl

end SeibergWitten.VortexSurface
