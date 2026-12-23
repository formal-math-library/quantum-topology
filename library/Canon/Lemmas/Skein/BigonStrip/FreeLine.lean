/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonRules.BoxChart
import Canon.Lemmas.Skein.Fibred.BallPosition

/-!
# Free vertical lines of the thickened strip

Finitely many smooth arcs of the thickened strip `([0, 1] × ℝ) × ℝ` of the bigon leave vertical
lines free: the shadows of the arcs on the strip form a null set, so every neighbourhood of a
point of the strip has a point over which no arc passes.

## Main results

* `Skein.Bigon.exists_free_line`: a free vertical line as close to a given one as we like.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Bigon

open GaussLinking

/-- **A free vertical line.**  Finitely many arcs of the thickened strip, smooth on `[0, 1]`,
leave a vertical line free, as close to the vertical line over `(x₀, y₀)` as we like: their
shadows on the strip form a null set. -/
theorem exists_free_line {ι : Type*} [Finite ι] {γ : ι → ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (γ j) (Icc 0 1))
    (x₀ y₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : ℝ, |x - x₀| < ε ∧ |y - y₀| < ε ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ¬ (((γ j s).1.1 : ℝ) = x ∧ (γ j s).1.2 = y) := by
  -- the shadow of a point of the thickened strip
  obtain ⟨π, hπ⟩ : ∃ π : (Icc (0 : ℝ) 1 × ℝ) × ℝ → EuclideanSpace ℝ (Fin 2),
      π = fun p => Reidemeister.shadowL (ofCoords3 (thickCoord p)) := ⟨_, rfl⟩
  have hπs : ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ π := by
    rw [hπ]
    exact Reidemeister.shadowL.contDiff.contMDiff.comp contMDiff_ofCoords3_thickCoord
  have hπ0 : ∀ p, π p 0 = (p.1.1 : ℝ) := fun p => by
    rw [hπ]
    simp [ofCoords3_apply, thickCoord]
  have hπ1 : ∀ p, π p 1 = p.1.2 := fun p => by
    rw [hπ]
    simp [ofCoords3_apply, thickCoord]
  have hdiff : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun s => π (γ j s)) s := by
    intro j s hs
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (γ j) s :=
      (hγ j).contMDiffAt (Icc_mem_nhds hs.1 hs.2)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (π ∘ γ j) s :=
      hπs.contMDiffAt.comp s h1
    exact (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt (by simp)
  have hnull : MeasureTheory.volume
      (⋃ j, ((fun s => π (γ j s)) '' Ioo 0 1 ∪ {π (γ j 0), π (γ j 1)})) = 0 :=
    MeasureTheory.measure_iUnion_null fun j => MeasureTheory.measure_union_null
      (Fibred.volume_image_planeCurve_eq_zero (hdiff j)) ((Set.toFinite _).measure_zero _)
  obtain ⟨z, hz, hzS⟩ : ∃ z ∈ Metric.ball (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) ε,
      z ∉ ⋃ j, ((fun s => π (γ j s)) '' Ioo 0 1 ∪ {π (γ j 0), π (γ j 1)}) := by
    by_contra hcon
    push Not at hcon
    exact (Metric.measure_ball_pos MeasureTheory.volume _ hε).ne'
      (MeasureTheory.measure_mono_null hcon hnull)
  have hnorm : ‖z - !₂[x₀, y₀]‖ < ε := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.1 hz
  refine ⟨z 0, z 1, ?_, ?_, fun j s hs hxy => hzS (mem_iUnion.2 ⟨j, ?_⟩)⟩
  · have h1 := PiLp.norm_apply_le (z - !₂[x₀, y₀]) (0 : Fin 2)
    rw [Real.norm_eq_abs] at h1
    simpa using h1.trans_lt hnorm
  · have h1 := PiLp.norm_apply_le (z - !₂[x₀, y₀]) (1 : Fin 2)
    rw [Real.norm_eq_abs] at h1
    simpa using h1.trans_lt hnorm
  · have heq : π (γ j s) = z := by
      ext k
      fin_cases k
      · exact (hπ0 _).trans hxy.1
      · exact (hπ1 _).trans hxy.2
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · subst h0
      exact Or.inr (Or.inl heq.symm)
    · rcases eq_or_lt_of_le hs.2 with h1 | h1
      · subst h1
        exact Or.inr (Or.inr heq.symm)
      · exact Or.inl ⟨s, ⟨h0, h1⟩, heq⟩

end Skein.Bigon
