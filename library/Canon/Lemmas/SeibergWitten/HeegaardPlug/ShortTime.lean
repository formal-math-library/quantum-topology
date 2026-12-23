/-
The time along the surface of a holomorphic disc near the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceParts

/-!
# The surface of a disc near the short orbit

The surface of a holomorphic disc approaches the short orbit of the plug where the disc meets the
basepoint. There the distance from the orbit decreases exponentially with the time.

## Main result

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_norm_winding_eq`: the size of the complex time.
-/

open Complex HeegaardFloer Manifold Metric Set SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The surface of a disc near the short orbit** is late, and the later the nearer. -/
theorem IsDiscPlan.exists_norm_winding_eq {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
    {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
    {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
    {X : Fin g ⊕ Fin g → ℂ → ℂ} (hD : IsPlugDiagram a b c T)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) : ∃ R : ℝ, ∀ {A : Set M} {H' : Handle w d}
      {μ B η : ℝ} {N : AlignedField F A H' P ν ε δ μ B} {G : ℝ → ExactField o}
      {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {Y : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ},
      N.IsGuided K κ ℓ η q G ξ Y → 0 < μ → μ ≤ ε → H'.radius 0 < B →
      (∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖) → ∀ p ∈ N.surface q ξ,
        ‖F.winding p.2‖ < 1 / 2 →
          ∃ y ∈ Icc (-R) R, ‖F.winding p.2‖ = Real.exp (2 * Real.pi / T * (y - p.1)) := by
  obtain ⟨R, hR⟩ := h.exists_notMem_closedBall hD
  refine ⟨R, fun {A H' μ B η N G ξ Y} hG hμ hμε hB hH p hp hw => ?_⟩
  obtain (⟨ζ, hζ, s, hs, hsc, rfl⟩ | ⟨j, t, ht, h1⟩) | ⟨j, r, hr, h1⟩ := hp
  · have hε := h.mem_Ioc
    have hk : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2]
    have h2 : (s, 2 - ζ.re) ∈ F.page.source :=
      PlugField.mem_page_source_of_mem_Ioo hsc ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩
    have h3 : ‖F.winding (discMap F.height F.page (ζ, s)).2‖ =
        Real.exp (2 * Real.pi / T * F.height s) :=
      (congrArg norm (F.winding_page _ h2)).trans (norm_exp_time _ _)
    refine ⟨ζ.im, abs_le.1 ?_, h3.trans (by simp [discMap])⟩
    -- late and early points are off the disc about the basepoint
    by_contra! h4
    have h5 := hR ((ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ)) ?_ ?_ s hs
    · rw [h3, F.height_eq_zero s h5] at hw
      norm_num at hw
    · rw [verticalStrip, mem_preimage, div_ofReal_re, sub_re, ofReal_re, mem_Ioo, lt_div_iff₀ hk,
        div_lt_iff₀ hk]
      constructor <;> linarith [hζ.1, hζ.2]
    · rw [div_ofReal_im, sub_im, ofReal_im, sub_zero, abs_div, abs_of_pos hk, lt_div_iff₀ hk]
      nlinarith [abs_nonneg ζ.im]
  · rw [← h1, N.norm_winding_line hμ (hG.curve_mem j hμ _ ht).2] at hw
    norm_num at hw
  · refine absurd hw (hH j _ ?_).not_gt
    have h2 := hr.2.trans_lt hB
    exact h1 ▸ (N.handle j).map_source (N.axis_mem_source j (abs_lt.2 ⟨by linarith [hr.1], h2⟩))

end SeibergWitten.HeegaardPlug
