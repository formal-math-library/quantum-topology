/-
Frames along the sheets of a constant disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageGraph

/-!
# Frames of a constant disc

The sheets of a constant disc are strips between two edges that do not move. A frame along such a
strip is constant in the coordinates of the pages, and near the edges it is that of the collars.

## Main results

* `SeibergWitten.HeegaardPlug.exists_stillFrame`: **the frame of a constant disc**.
* `SeibergWitten.HeegaardPlug.PlugField.mfderiv_pageChart_add`: it does not depend on the time.
* `SeibergWitten.HeegaardPlug.PlugField.mfderiv_pageMap_comp`: curves in the pages, in a coordinate.
-/

open Complex Filter Manifold Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **The frame of a constant disc**, at a point where two curves meet: in a coordinate of the
surface the frames of both collars are complex linear, and they differ by a constant factor. -/
theorem exists_stillFrame [RiemannSurface S] {w δ : ℝ} {P₁ P₂ : ℂ → S} {ν₁ ν₂ : ℂ × ℝ → ℂ}
    {x₁ x₂ : ℝ} (hδ : 0 < δ)
    (hP₁ : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P₁ z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P₁ z))
    (hP₂ : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P₂ z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P₂ z))
    (hPw₁ : ∀ z z' : ℂ, |z.im| < δ → |z'.im| < δ → (P₁ z = P₁ z' ↔ ∃ n : ℤ, z' = z + n * w))
    (hPw₂ : ∀ z z' : ℂ, |z.im| < δ → |z'.im| < δ → (P₂ z = P₂ z' ↔ ∃ n : ℤ, z' = z + n * w))
    (hν₁ : IsSqueeze w δ P₁ ν₁) (hν₂ : IsSqueeze w δ P₂ ν₂) (h : P₁ x₁ = P₂ x₂)
    (hx : LinearIndependent ℝ ![(show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P₁ x₁ (1 : ℂ)),
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P₂ x₂ (1 : ℂ))]) :
    let φ := chartAt ℂ (P₁ x₁)
    ∃ u k : ℂ, u.im ≠ 0 ∧ k ≠ 0 ∧
      (∀ y : ℂ, fderiv ℝ (fun z => φ (P₂ z)) x₂ (collarFrame ν₂ x₂ y) = k * y) ∧
      ∀ y : ℂ, fderiv ℝ (fun z => φ (P₁ z)) x₁ (collarFrame ν₁ x₁ (u * y)) = k * y := by
  intro φ
  have h0 (x : ℝ) : |(x : ℂ).im| < δ := by simpa using hδ
  have hs : P₁ x₁ ∈ φ.source := mem_chart_source ℂ _
  obtain ⟨a₁, V₁, C₁, r₁, -, hs₁, -, hr₁, ha₁, -, h₁⟩ := hν₁.exists_frame hP₁ hPw₁ (h0 x₁) rfl
  obtain ⟨a₂, V₂, C₂, r₂, -, hs₂, -, hr₂, ha₂, -, h₂⟩ := hν₂.exists_frame hP₂ hPw₂ (h0 x₂) h.symm
  have h₁' := (h₁ x₁ (h0 x₁) hs hs₁).2.2
  have h₂' := (h₂ x₂ (h0 x₂) (h ▸ hs) (h ▸ hs₂)).2.2
  rw [← h] at h₂'
  obtain ⟨b₁, hb₁⟩ : ∃ b : ℂ, b = (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P₁ x₁ (1 : ℂ)) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : ℂ, b = (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P₂ x₂ (1 : ℂ)) := ⟨_, rfl⟩
  rw [← hb₁] at ha₁
  rw [← hb₂] at ha₂
  rw [← hb₁, ← hb₂, LinearIndependent.pair_iff] at hx
  have ha₁0 : a₁ (φ (P₁ x₁)) ≠ 0 := by
    rw [ha₁]
    exact mul_ne_zero (ofReal_ne_zero.2 hr₁.ne') fun h0 => one_ne_zero (hx 1 0 (by simp [h0])).1
  have ha₂0 : a₂ (φ (P₁ x₁)) ≠ 0 := by
    rw [ha₂]
    exact mul_ne_zero (ofReal_ne_zero.2 hr₂.ne') fun h0 => one_ne_zero (hx 0 1 (by simp [h0])).2
  obtain ⟨u, hu⟩ : ∃ u, u = a₂ (φ (P₁ x₁)) / a₁ (φ (P₁ x₁)) := ⟨_, rfl⟩
  have hu' : a₂ (φ (P₁ x₁)) = u * a₁ (φ (P₁ x₁)) := by rw [hu, div_mul_cancel₀ _ ha₁0]
  refine ⟨u, _, fun h0 => ?_, ha₂0, h₂', fun y => (h₁' (u * y)).trans (by rw [hu']; ring)⟩
  have h3 : u = (u.re : ℂ) := Complex.ext rfl (by simpa using h0)
  have h4 := (hx (u.re * r₁) (-r₂) (by
    rw [ha₁, ha₂, h3] at hu'
    simp only [real_smul]
    push_cast
    linear_combination -hu')).2
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The coordinates of the pages at different times. -/
theorem PlugField.mfderiv_pageChart_add (F : PlugField o ι a b c thin T L) {ε : ℝ}
    {φ : OpenPartialHomeomorph S ℂ} {z x : ℂ} (s : ℝ) (b : ℂ)
    (h : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ) (z, x)) :
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ) (z + s * I, x)
      ((0 : ℂ), b) : ℝ × EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ) (z, x) ((0 : ℂ), b) := by
  let τ (p : ℂ × ℂ) : ℂ × ℂ := (p.1 - s * I, p.2)
  have hτ : τ (z + s * I, x) = (z, x) := by simp [τ]
  have h1 : HasFDerivAt τ ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (.snd ℝ ℂ ℂ)) (z + s * I, x) :=
    (hasFDerivAt_fst.sub_const _).prodMk hasFDerivAt_snd
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ ∘ τ) (z + s * I, x) _ :=
    (hτ ▸ h : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ)
      (τ (z + s * I, x))).hasMFDerivAt.comp _ h1.hasMFDerivAt
  have h3 (p : ℂ × ℂ) : F.pageChart ε φ p = ((F.pageChart ε φ (τ p)).1 + (1 - 2 * ε) * s,
      (F.pageChart ε φ (τ p)).2) := by
    refine Prod.ext ?_ ?_
    · simp [PlugField.pageChart, PlugField.pageMap, discMap, τ]
      ring
    · simp [PlugField.pageChart, PlugField.pageMap, discMap, τ]
  have h4 := (hasMFDerivAt_iff_hasFDerivAt.1 ((hasMFDerivAt_fst _).comp _ h2)).add_const
    ((1 - 2 * ε) * s)
  have h5 := h4.hasMFDerivAt.prodMk ((hasMFDerivAt_snd _).comp _ h2)
  have h6 := (h5.congr_of_eventuallyEq (.of_forall h3)).mfderiv
  have h7 := congrArg (fun p => (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ) p
    ((0 : ℂ), b) : ℝ × EuclideanSpace ℝ (Fin 3))) hτ
  exact (congrArg (· ((0 : ℂ), b)) h6).trans h7

/-- Curves in the pages, in a coordinate of the surface. -/
theorem PlugField.mfderiv_pageMap_comp [RiemannSurface S] (F : PlugField o ι a b c thin T L) {ε : ℝ}
    {P : ℂ → S} {y₀ : S} {z x : ℂ} (hP : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x)
    (hx : P x ∈ (chartAt ℂ y₀).source) (h : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (F.pageChart ε (chartAt ℂ y₀)) (z, chartAt ℂ y₀ (P x))) (v : ℂ) :
    let φ := chartAt ℂ y₀
    (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y => F.pageMap (ε + (1 - 2 * ε : ℝ) * z, P y)) x v : ℝ × EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ) (z, φ (P x))
          ((0 : ℂ), fderiv ℝ (fun y => φ (P y)) x v) := by
  intro φ
  have h1 : (fun y => F.pageMap (ε + (1 - 2 * ε : ℝ) * z, P y)) =ᶠ[𝓝 x]
      F.pageChart ε φ ∘ fun y => (z, φ (P y)) := by
    filter_upwards [hP.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hx)] with y hy
    simp [PlugField.pageChart, φ.left_inv hy]
  have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ (P x) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y₀) hx
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ (P x) :=
    ⟨h2.1, (h2.2.restrict_scalars ℝ).of_le le_top⟩
  have h4 : HasFDerivAt (fun y => (z, φ (P y))) _ x := (hasFDerivAt_const z x).prodMk
    ((h3.mdifferentiableAt one_ne_zero).comp x hP).differentiableAt.hasFDerivAt
  exact congrArg (· v) (h1.mfderiv_eq.trans (h.hasMFDerivAt.comp x h4.hasMFDerivAt).mfderiv)

end SeibergWitten.HeegaardPlug
