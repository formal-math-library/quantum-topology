/-
The weighted Sobolev spaces of a cobordism in the norm with covariant derivatives.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CovariantNorm.Spaces

/-!
# The Sobolev spaces of a cobordism in the source's norm

Let `c` be a connection of a cobordism with limits on the two ends.  The weighted spaces
`exp (-ε t) L²₅` and `exp (-ε t) L²₄`, whose norms are taken in the charts, are the completions of
the smooth forms with compact support in the norms `∑ ∫ |∇^l (exp (ε t) a)|² dvol` over the
cobordism off its singular surface, with the covariant derivatives of `c` and of the metric.

## Main results

* `FarTopology.Excision.CobordismData.exists_smooth_time`: smooth functions with the time of the
  ends.
* `FarTopology.Excision.CobordismData.tendsToIn_zero_iff_covDeriv`: the spaces `L²_k`.
* `FarTopology.Excision.CobordismData.mem_variations_iff_covDeriv`
* `FarTopology.Excision.CobordismData.mem_values_iff_covDeriv`
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory InstantonWeb

noncomputable section

namespace FarTopology.Excision

open CovariantNorm

section Time

variable {M M' W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S : Set W} {A : BifoldAtlas 4 (𝓡 4) W S}
  {g : BifoldMetric A} {K : Set M} {K' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M K}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' K'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
  {collar : ℝ × M → W} {collar' : ℝ × M' → W}
  (e : CylindricalEnd g g₃ collar (Iio (-1))) (e' : CylindricalEnd g g₃' collar' (Ioi 1))
  (hE : CobordismData.IsEndPair collar collar')
include e e' hE

open Classical in
/-- The time of two ends extends to a smooth function. -/
theorem CovariantNorm.exists_time :
    ∃ τ : W → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun z => τ (A.chart i z)) (A.domain i)) ∧
      (∀ t ≤ -2, ∀ y, τ (collar (t, y)) = t) ∧ ∀ t ≥ 2, ∀ y, τ (collar' (t, y)) = t := by
  let θ (t : ℝ) : ℝ := t * Real.smoothTransition (t ^ 2 - 3)
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const))
  have hθ0 {t : ℝ} (h : |t| < 3 / 2) : θ t = 0 := by
    have h1 : t ^ 2 < (3 / 2) ^ 2 := sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2
    simp only [θ, Real.smoothTransition.zero_of_nonpos (show t ^ 2 - 3 ≤ 0 by linarith), mul_zero]
  have hθ2 {t : ℝ} (h : 2 ≤ |t|) : θ t = t := by
    have h1 : (2 : ℝ) ^ 2 ≤ t ^ 2 := sq_le_sq.2 (by rwa [abs_two])
    simp only [θ, Real.smoothTransition.one_of_one_le (show 1 ≤ t ^ 2 - 3 by linarith), mul_one]
  let τ (x : W) : ℝ := if h : ∃ p ∈ Iio (-1 : ℝ) ×ˢ univ, collar p = x then θ h.choose.1 else
    if h : ∃ p ∈ Ioi (1 : ℝ) ×ˢ univ, collar' p = x then θ h.choose.1 else 0
  have hl : ∀ t ∈ Iio (-1 : ℝ), ∀ y, τ (collar (t, y)) = θ t := fun t ht y => by
    have h : ∃ p ∈ Iio (-1 : ℝ) ×ˢ univ, collar p = collar (t, y) := ⟨_, ⟨ht, trivial⟩, rfl⟩
    simp only [τ, dif_pos h]
    rw [e.injOn h.choose_spec.1 ⟨ht, trivial⟩ h.choose_spec.2]
  have hr : ∀ t ∈ Ioi (1 : ℝ), ∀ y, τ (collar' (t, y)) = θ t := fun t ht y => by
    have h : ∃ p ∈ Ioi (1 : ℝ) ×ˢ univ, collar' p = collar' (t, y) := ⟨_, ⟨ht, trivial⟩, rfl⟩
    have h1 : ¬ ∃ p ∈ Iio (-1 : ℝ) ×ˢ univ, collar p = collar' (t, y) := fun h1 =>
      disjoint_left.1 hE.1 h1 ⟨_, ⟨ht, trivial⟩, rfl⟩
    simp only [τ, dif_neg h1, dif_pos h]
    rw [e'.injOn h.choose_spec.1 ⟨ht, trivial⟩ h.choose_spec.2]
  refine ⟨τ, fun i z hz => ContDiffAt.contDiffWithinAt ?_, fun t ht y => ?_, fun t ht y => ?_⟩
  · by_cases h1 : A.chart i z ∈ collar '' (Iio (-1) ×ˢ univ)
    · exact contDiffAt_of_time e hθ hl hz h1
    by_cases h2 : A.chart i z ∈ collar' '' (Ioi 1 ×ˢ univ)
    · exact contDiffAt_of_time e' hθ hr hz h2
    have hO : IsOpen (collar '' (Iic (-3 / 2) ×ˢ univ) ∪ collar' '' (Ici (3 / 2) ×ˢ univ))ᶜ :=
      ((hE.2.2.1 _ (by norm_num)).union (hE.2.2.2 _ (by norm_num))).isOpen_compl
    have hzO : A.chart i z ∈
        (collar '' (Iic (-3 / 2) ×ˢ univ) ∪ collar' '' (Ici (3 / 2) ×ˢ univ))ᶜ := by
      rintro (h | h)
      · exact h1 (image_mono (prod_mono_left (Iic_subset_Iio.2 (by norm_num))) h)
      · exact h2 (image_mono (prod_mono_left (Ici_subset_Ioi.2 (by norm_num))) h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hc := (A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hz)
    filter_upwards [hc.eventually (hO.mem_nhds hzO)] with r hr'
    by_cases h3 : A.chart i r ∈ collar '' (Iio (-1) ×ˢ univ)
    · obtain ⟨⟨t, y⟩, ⟨ht, -⟩, h⟩ := h3
      rw [← h, hl t ht y]
      refine hθ0 (abs_lt.2 ⟨?_, by linarith [mem_Iio.1 ht]⟩)
      by_contra h4
      exact hr' (.inl ⟨(t, y), ⟨mem_Iic.2 (by linarith), trivial⟩, h⟩)
    by_cases h4 : A.chart i r ∈ collar' '' (Ioi 1 ×ˢ univ)
    · obtain ⟨⟨t, y⟩, ⟨ht, -⟩, h⟩ := h4
      rw [← h, hr t ht y]
      refine hθ0 (abs_lt.2 ⟨by linarith [mem_Ioi.1 ht], ?_⟩)
      by_contra h5
      exact hr' (.inr ⟨(t, y), ⟨mem_Ici.2 (by linarith), trivial⟩, h⟩)
    exact (dif_neg h3).trans (dif_neg h4)
  · exact (hl t (mem_Iio.2 (by linarith)) y).trans (hθ2 (le_abs.2 (.inr (by linarith))))
  · exact (hr t (mem_Ioi.2 (by linarith)) y).trans (hθ2 (le_abs.2 (.inl ht)))

end Time

namespace CobordismData

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄)

/-- There are smooth functions `τ` which are the time `t` on the two ends of a cobordism. -/
theorem exists_smooth_time :
    ∃ τ : W → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun z => τ (X.atlas.chart i z)) (X.atlas.domain i)) ∧
      (∀ t ≤ -2, ∀ y, τ (left (t, y)) = t) ∧ ∀ t ≥ 2, ∀ y, τ (right (t, y)) = t :=
  CovariantNorm.exists_time X.leftEnd X.rightEnd X.isEndPair

variable {α : MarkedConnection a.atlas univ L.curve} {β : MarkedConnection b.atlas univ L'.curve}
  {c : MarkedConnection X.atlas univ w₄}
  (hc : Supplements.IsBetween X.leftEnd X.rightEnd α β c) [MeasurableSpace W] [BorelSpace W]

include hc in
/-- **The spaces `L²_(k,c)` of the source.**  For a connection `c` from `α` to `β` smooth 1-forms
converge in the space `L²_k` of the charts if and only if they converge at every point and are a
Cauchy sequence in the norm `∑_{l ≤ k} ∫ |∇_c^l a|² dvol` over `W` off `S₄`. -/
theorem tendsToIn_zero_iff_covDeriv (k : ℕ) {φ : ℕ → FrameOneForm X.atlas}
    {u : FrameOneForm X.atlas} (hφ : ∀ n, c.bundle.IsOneForm (φ n)) :
    TendsToIn X.leftEnd X.rightEnd 0 k φ u ↔
      (∀ i z, Tendsto (fun n => φ n i z) atTop (𝓝 (u i z))) ∧
      Tendsto (fun n : ℕ × ℕ => ∑ l ∈ Finset.range (k + 1), ∫⁻ x in S₄ᶜ,
        covDerivLengthSq X.metric c.form l (fun i z (idx : Fin 1 → Fin 4) =>
          φ n.1 i z (idx 0) - φ n.2 i z (idx 0)) x ∂riemannianVolume X.metric) atTop (𝓝 0) := by
  obtain ⟨τ, hτ, hl, hr⟩ := X.exists_smooth_time
  simpa only [zero_mul, Real.exp_zero, one_smul] using
    tendsToIn_oneForm_iff X.isEndPair X.isOriented X.isConvex hc hτ hl hr (ε := 0) (k := k) hφ

variable {τ : W → ℝ} (hτ : ∀ i, ContDiffOn ℝ ∞ (fun z => τ (X.atlas.chart i z)) (X.atlas.domain i))
  (hl : ∀ t ≤ -2, ∀ y, τ (left (t, y)) = t) (hr : ∀ t ≥ 2, ∀ y, τ (right (t, y)) = t)
include hc hτ hl hr

/-- **The space of the variations in the norm of the source.**  For a connection `c` from `α` to `β`
the 1-forms `u` in `exp (-ε t) L²₅` are the limits of the Cauchy sequences of smooth 1-forms with
compact support in the norm `‖a‖² = ∑_{l ≤ 5} ∫ |∇_c^l (exp (ε t) a)|² dvol` over `W` off `S₄`. -/
theorem mem_variations_iff_covDeriv {ε : ℝ} {u : FrameOneForm X.atlas} :
    u ∈ X.variations c ε ↔ ∃ φ : ℕ → FrameOneForm X.atlas,
      (∀ n, c.bundle.IsOneForm (φ n) ∧ IsCompactlySupported (φ n)) ∧
      (∀ i z, Tendsto (fun n => φ n i z) atTop (𝓝 (u i z))) ∧
      Tendsto (fun n : ℕ × ℕ => ∑ l ∈ Finset.range 6, ∫⁻ x in S₄ᶜ,
        covDerivLengthSq X.metric c.form l (fun i z (idx : Fin 1 → Fin 4) =>
          Real.exp (ε * τ (X.atlas.chart i z)) • (φ n.1 i z (idx 0) - φ n.2 i z (idx 0))) x
        ∂riemannianVolume X.metric) atTop (𝓝 0) :=
  exists_congr fun _ => and_congr_right fun hφ =>
    tendsToIn_oneForm_iff X.isEndPair X.isOriented X.isConvex hc hτ hl hr fun n => (hφ n).1

/-- **The space of the values in the norm of the source.**  For a connection `c` from `α` to `β` the
pairs in `exp (-ε t) L²₄` are the limits of the Cauchy sequences of smooth pairs of a section and a
self-dual 2-form with compact support in the norm `∑_{l ≤ 4} ∫ |∇_c^l (exp (ε t) a)|² dvol` over `W`
off `S₄`. -/
theorem mem_values_iff_covDeriv {ε : ℝ} {v : FrameZeroForm X.atlas × FrameTwoForm X.atlas} :
    v ∈ X.values c ε ↔ ∃ φ : ℕ → FrameZeroForm X.atlas × FrameTwoForm X.atlas,
      (∀ n, c.bundle.IsZeroForm (φ n).1 ∧ c.bundle.IsTwoForm (φ n).2 ∧
        (∀ i, ∀ z ∈ X.atlas.domain i, ∀ μ ν,
          selfDual X.metric (φ n).2 i z μ ν = (φ n).2 i z μ ν) ∧
        IsCompactlySupported (valueAt (φ n))) ∧
      (∀ i z, Tendsto (fun n => valueAt (φ n) i z) atTop (𝓝 (valueAt v i z))) ∧
      Tendsto (fun n : ℕ × ℕ => ∑ l ∈ Finset.range 5, (∫⁻ x in S₄ᶜ,
          covDerivLengthSq X.metric c.form l (fun i z (_ : Fin 0 → Fin 4) =>
            Real.exp (ε * τ (X.atlas.chart i z)) • ((φ n.1).1 i z - (φ n.2).1 i z)) x
          ∂riemannianVolume X.metric + ∫⁻ x in S₄ᶜ,
          covDerivLengthSq X.metric c.form l (fun i z (idx : Fin 2 → Fin 4) =>
            Real.exp (ε * τ (X.atlas.chart i z)) •
              ((φ n.1).2 i z (idx 0) (idx 1) - (φ n.2).2 i z (idx 0) (idx 1))) x
          ∂riemannianVolume X.metric)) atTop (𝓝 0) :=
  mem_weightedValues_iff X.isEndPair X.isOriented X.isConvex hc hτ hl hr

end CobordismData

end FarTopology.Excision
