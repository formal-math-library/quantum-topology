/-
The wide strip of a disc that does not move is static.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideDiscCurve

/-!
# The wide strip of a disc that does not move

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideCurve.stripTerm_eq`: the term of order zero on the
  strip does not depend on the time.
-/

open FloerAnalysis FloerAnalysis.GenericCurves Manifold Metric SeibergWitten.VortexSurface Set
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The wide strip of a disc that does not move** is static. -/
theorem DiscSetting.IsWideCurve.stripTerm_eq {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
    {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t₀ : ℝ}
    {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {X₀ : Fin g ⊕ Fin g → ℂ → ℂ}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm f (ζ.re, ζ.im)) X₀ t₀}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {x y : SymmetricProductSpace S g} {n : ℕ}
    {R : RegularDisc p a b s x y f n} {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {A : Fin g ⊕ Fin g → EdgeAxis w d} {K₁ ℓ' : ℝ} {x₀ x₁ : Fin g ⊕ Fin g → ℝ} {X : WideCurve M g}
    (h : D.IsWideCurve R G A K₁ ℓ' x₀ x₁ X) (hε : ε < 1 / 2) (hℓ : 0 < ℓ)
    (hG : ∀ s, D.moving s = D.moving 0) (hξ : ∀ j s x, D.curve j (s, x) = D.curve j (0, x))
    {Z : StripSize g} (hq : Z.q = edgePlaces x₀) (hq' : Z.q' = edgePlaces x₁)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y}
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, X.S (s, t) = X.S (s, 0)) (t : ℝ) :
    X.stripTerm Z t = X.stripTerm Z 0 := by
  obtain ⟨-, -, -, -, -, F₁, E', k', n₁, n₂, S₀, B₀, m', c', -, -, -, -, hE', hl, hr, -⟩ :=
    h.exists_isAtlas
  obtain ⟨D₁, m₁, c₁, h1⟩ := hX.exists_isSlowWall
  have h2 := hX.hasBarriers
  rw [hq, hq'] at h1 h2
  exact WideCurve.stripTerm_eq (fun i s hs t => DiscSetting.walls_eq hε hℓ hG hξ hE' hl hr
    (fun i => (h1 i).1) h2 (fun i => (h1 i).2) i hs t) hS t

end SeibergWitten.HeegaardPlug
