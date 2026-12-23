import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A chart glued from two reparametrised charts

Two reparametrised charts that agree on the overlap of two half spaces and take points of a compact
set that are apart to different points form one chart about the compact set.

## Main results

* `Canon.Sutured.exists_gluedChart`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A chart after an injective immersion of an open set is a chart. -/
private theorem exists_reparametrised {G : ℂ × ℝ → ℂ × ℝ} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hinj : InjOn G U) (hd : ∀ x ∈ U, Bijective (fderiv ℝ G x))
    (f : OpenPartialHomeomorph (ℂ × ℝ) N) (hf : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f f.source)
    (hf' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ f.symm f.target) (hGf : MapsTo G U f.source) :
    InjOn (f ∘ G) U ∧ ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (f ∘ G) U ∧
      ∀ x ∈ U, ∃ L : N → ℂ × ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ L (f (G x)) ∧
        ∀ᶠ y in 𝓝 x, L (f (G y)) = y := by
  obtain ⟨g, hgs, hgt, hge, hgs'⟩ := exists_smoothChart_of_injOn hU hG hinj hd
  refine ⟨fun a ha b hb h => hinj ha hb (f.injOn (hGf ha) (hGf hb) h),
    hf.comp hG.contMDiffOn hGf, fun x hx => ⟨g.symm ∘ f.symm, ?_, ?_⟩⟩
  · have h1 : f.symm (f (G x)) = G x := f.left_inv (hGf hx)
    have h2 : G x ∈ g.target := hgt ▸ mem_image_of_mem G hx
    refine (((hgs'.contDiffAt (g.open_target.mem_nhds h2)).contMDiffAt).comp_of_eq
      (hf'.contMDiffAt (f.open_target.mem_nhds (f.map_source (hGf hx)))) h1)
  · filter_upwards [hU.mem_nhds hx] with y hy
    show g.symm (f.symm (f (G y))) = y
    rw [f.left_inv (hGf hy), ← hge y, g.left_inv (hgs ▸ hy)]

/-- Two reparametrised charts, one left of `re z = a`, one right of `re z = b < a`, that agree
between and keep apart what lies beyond on either side in a compact set, glue to a chart. -/
theorem exists_gluedChart {a b : ℝ} (hab : b < a) {U K : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f₁ f₂ : OpenPartialHomeomorph (ℂ × ℝ) N}
    (hf₁ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f₁ f₁.source)
    (hf₁' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ f₁.symm f₁.target)
    (hf₂ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f₂ f₂.source)
    (hf₂' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ f₂.symm f₂.target) {G₁ G₂ : ℂ × ℝ → ℂ × ℝ}
    (h₁ : ContDiffOn ℝ ∞ G₁ (U ∩ {p | p.1.re < a})) (h₁i : InjOn G₁ (U ∩ {p | p.1.re < a}))
    (h₁d : ∀ p ∈ U ∩ {p | p.1.re < a}, Bijective (fderiv ℝ G₁ p))
    (h₁m : MapsTo G₁ (U ∩ {p | p.1.re < a}) f₁.source)
    (h₂ : ContDiffOn ℝ ∞ G₂ (U ∩ {p | b < p.1.re})) (h₂i : InjOn G₂ (U ∩ {p | b < p.1.re}))
    (h₂d : ∀ p ∈ U ∩ {p | b < p.1.re}, Bijective (fderiv ℝ G₂ p))
    (h₂m : MapsTo G₂ (U ∩ {p | b < p.1.re}) f₂.source)
    (hagree : ∀ p ∈ U, b < p.1.re → p.1.re < a → f₁ (G₁ p) = f₂ (G₂ p))
    (hapart : ∀ p ∈ K, ∀ q ∈ K, p.1.re ≤ b → a ≤ q.1.re → f₁ (G₁ p) ≠ f₂ (G₂ q)) :
    ∃ f : OpenPartialHomeomorph (ℂ × ℝ) N, K ⊆ f.source ∧ f.source ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f f.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ f.symm f.target ∧
      (∀ p ∈ U, p.1.re < a → f p = f₁ (G₁ p)) ∧ ∀ p ∈ U, b < p.1.re → f p = f₂ (G₂ p) := by
  have hre : Continuous fun p : ℂ × ℝ => p.1.re := Complex.continuous_re.comp continuous_fst
  have hU₁ : IsOpen (U ∩ {p | p.1.re < a}) := hU.inter (isOpen_lt hre continuous_const)
  have hU₂ : IsOpen (U ∩ {p | b < p.1.re}) := hU.inter (isOpen_lt continuous_const hre)
  obtain ⟨i₁, s₁, l₁⟩ := exists_reparametrised hU₁ h₁ h₁i h₁d f₁ hf₁ hf₁' h₁m
  obtain ⟨i₂, s₂, l₂⟩ := exists_reparametrised hU₂ h₂ h₂i h₂d f₂ hf₂ hf₂' h₂m
  classical
  set F : ℂ × ℝ → N := fun p => if p.1.re < a then f₁ (G₁ p) else f₂ (G₂ p)
  have hF₁ : ∀ p, p.1.re < a → F p = f₁ (G₁ p) := fun p h => if_pos h
  have hF₂ : ∀ p ∈ U, b < p.1.re → F p = f₂ (G₂ p) := fun p hp h => by
    by_cases h' : p.1.re < a
    · rw [hF₁ p h', hagree p hp h h']
    · exact if_neg h'
  have hne : ∀ p ∈ U, p.1.re < a ∨ b < p.1.re := fun p _ =>
    (lt_or_ge p.1.re a).imp id fun h => hab.trans_le h
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ F U := fun p hp => by
    rcases hne p hp with h | h
    · refine ((s₁.contMDiffAt (hU₁.mem_nhds ⟨hp, h⟩)).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
      filter_upwards [hU₁.mem_nhds ⟨hp, h⟩] with q hq using hF₁ q hq.2
    · refine ((s₂.contMDiffAt (hU₂.mem_nhds ⟨hp, h⟩)).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
      filter_upwards [hU₂.mem_nhds ⟨hp, h⟩] with q hq using hF₂ q hq.1 hq.2
  have hinj : InjOn F K := fun p hp q hq h => by
    by_cases h₁' : p.1.re < a ∧ q.1.re < a
    · rw [hF₁ p h₁'.1, hF₁ q h₁'.2] at h
      exact i₁ ⟨hKU hp, h₁'.1⟩ ⟨hKU hq, h₁'.2⟩ h
    by_cases h₂' : b < p.1.re ∧ b < q.1.re
    · rw [hF₂ p (hKU hp) h₂'.1, hF₂ q (hKU hq) h₂'.2] at h
      exact i₂ ⟨hKU hp, h₂'.1⟩ ⟨hKU hq, h₂'.2⟩ h
    rw [not_and_or, not_lt, not_lt] at h₁' h₂'
    rcases h₂' with hb | hb
    · have hb' : p.1.re < a := hb.trans_lt hab
      rcases h₁' with ha | ha
      · exact absurd hb' ha.not_gt
      · rw [hF₁ p hb', hF₂ q (hKU hq) (hab.trans_le ha)] at h
        exact absurd h (hapart p hp q hq hb ha)
    · have hb' : q.1.re < a := hb.trans_lt hab
      rcases h₁' with ha | ha
      · rw [hF₁ q hb', hF₂ p (hKU hp) (hab.trans_le ha)] at h
        exact absurd h.symm (hapart q hq p hp hb ha)
      · exact absurd hb' ha.not_gt
  obtain ⟨f, hKf, hfU, hff, hfs, hfs'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓡 3) (by simp [Complex.finrank_real_complex]) hK hU hKU hsm hinj
    fun p hp => by
      rcases hne p (hKU hp) with h | h
      · obtain ⟨L, hL, hLev⟩ := l₁ p ⟨hKU hp, h⟩
        refine ⟨L, by rwa [hF₁ p h], ?_⟩
        filter_upwards [hLev, hU₁.mem_nhds ⟨hKU hp, h⟩] with q hq hq'
        rwa [hF₁ q hq'.2]
      · obtain ⟨L, hL, hLev⟩ := l₂ p ⟨hKU hp, h⟩
        refine ⟨L, by rwa [hF₂ p (hKU hp) h], ?_⟩
        filter_upwards [hLev, hU₂.mem_nhds ⟨hKU hp, h⟩] with q hq hq'
        rwa [hF₂ q hq'.1 hq'.2]
  exact ⟨f, hKf, hfU, hfs, hfs', fun p _ h => by rw [hff]; exact hF₁ p h,
    fun p hp h => by rw [hff]; exact hF₂ p hp h⟩

end Canon.Sutured

end
