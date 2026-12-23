/-
The wide curve of a holomorphic disc is in the region of the disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideDiscCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveExchange

/-!
# The region of a wide curve

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideCurve.mem_region`: functions on the wide strip of a
  disc have their values in the region of the disc.
-/

open FloerAnalysis FloerAnalysis.GenericCurves Metric SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ}
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {X₀ : Fin g ⊕ Fin g → ℂ → ℂ}

/-- **Functions on the wide strip of a disc have their values in the region of the disc.** -/
theorem DiscSetting.IsWideCurve.mem_region
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm f (ζ.re, ζ.im)) X₀ t}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {x y : SymmetricProductSpace S g} {n : ℕ}
    {R : RegularDisc p a b s x y f n} {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {A : Fin g ⊕ Fin g → EdgeAxis w d} {K₁ ℓ' : ℝ} {x₀ x₁ : Fin g ⊕ Fin g → ℝ} {X : WideCurve M g}
    (h : D.IsWideCurve R G A K₁ ℓ' x₀ x₁ X) (hℓ : ℓ' ≤ ℓ / 4) {Z : StripSize g} {q : ℝ × M}
    (hq : X.IsOverStrip Z q) : q ∈ D.region := by
  obtain ⟨r, E, π, N, N', F₁, E', k, n₁, n₂, S₀, B, m, c', -, -, hE, hm, hS, -, -, -, hj⟩ :=
    h.exists_isAtlas
  obtain ⟨j, b, -, hb⟩ := hq
  obtain h1 | ⟨i, s, z, hz, -, h1⟩ | ⟨-, -, h1, h2⟩ := hj.cases q
  · obtain ⟨h2, s, hs, h3⟩ | ⟨-, h2, h3⟩ := hm.exists_eq q
    · exact h3 ▸ (hE.mem_region _ h2 s hs).2.1
    · obtain ⟨-, h4, h5⟩ := hj.page q h1
      simp [h4, h5, h2, h3] at hb
  · have h2 := mem_sheetPart_edgePlaces.1 hz
    exact h1 ▸ ((hS (edgeHandle i s)).mem_region z
      ⟨by linarith [h2.1, D.pos], h2.2.trans_le hℓ⟩).1
  · simp [h1, h2] at hb

end SeibergWitten.HeegaardPlug
