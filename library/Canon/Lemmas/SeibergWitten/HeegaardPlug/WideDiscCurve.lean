/-
The wide curve of a holomorphic disc in the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscAtlas
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgePlaces
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# The wide curve of a disc

The surface of a holomorphic disc in a plug consists of the pages over the disc and of a sheet for
each handle. Together they are a holomorphic curve with a wide strip. We say what the functions of
this curve are.

## Main definition

* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideCurve`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves Metric SeibergWitten.VortexSurface Set
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ}
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {X₀ : Fin g ⊕ Fin g → ℂ → ℂ}

/-- The curve `X` is that of the disc `R` in the setting `D`. Over the pages its functions are the
motions of the disc in the frame `G`. Behind the edges it consists of sheets along the axes `A j`,
up to the places `x₁ j`, with barriers that begin at the places `x₀ j`. Further on the walls are
constant. -/
structure DiscSetting.IsWideCurve
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm f (ζ.re, ζ.im)) X₀ t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {x y : SymmetricProductSpace S g} {n : ℕ}
    (R : RegularDisc p a b s x y f n)
    (G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) (A : Fin g ⊕ Fin g → EdgeAxis w d) (K₁ ℓ' : ℝ)
    (x₀ x₁ : Fin g ⊕ Fin g → ℝ) (X : WideCurve M g) : Prop where
  setting_eq : X.v = D.v ∧ X.σ = D.σ ∧ X.P = D.form ∧ X.B = D.spinor ∧ X.d = D.radius ∧
    X.foot = D.foot
  wall_eq (i : Fin g) (s t : ℝ) :
    let s' := max (x₁ (.inr i) - 4 * D.μ) (min s (1 - x₁ (.inl i) + 4 * D.μ))
    X.m i (s, t) = X.m i (s', t) ∧ X.c i (s, t) = X.c i (s', t)
  exists_isAtlas :
    let k₀ : ℝ := (1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)
    let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
    ∃ (r : ℝ) (E : Set ℂ) (π : ℝ × M → ℂ) (N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ])
      (F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M) (E' k : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ])
      (n₁ n₂ : Fin g ⊕ Fin g → ℂ → ℂ) (S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ)
      (B : Fin g ⊕ Fin g → Set ℝ) (m c' : Fin g ⊕ Fin g → ℂ → ℝ),
      -- the pages
      (∀ z : ℂ, z.re ∈ Ioo 0 1 → z ∉ interior X.Z → discPlace ε D.μ z ∈ E) ∧
      0 < r ∧ D.IsOverPages (8 * D.μ) r E ∧ D.IsMotionMap R.chart R.curve E π N N' ∧
      -- the sheets and the walls
      (∀ j, D.IsEdgeSheet (A j) j (K₁ / 2) (x₀ j) (x₁ j) (F₁ j) (E' j) (k j) (n₁ j) (n₂ j) (S₀ j)
        (B j) (m j) (c' j)) ∧
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo (x₁ (.inr i) - 4 * D.μ) 0 →
        X.m i (z.re, z.im) = m (.inr i) z ∧ X.c i (z.re, z.im) = c' (.inr i) z) ∧
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo 1 (1 - x₁ (.inl i) + 4 * D.μ) →
        X.m i (z.re, z.im) = -m (.inl i) z ∧ X.c i (z.re, z.im) = c' (.inl i) z) ∧
      -- the pages and the sheets together
      let X₁ := D.edgeSheets F₁ E' k n₂ S₀
      let π₀ (p : ℝ × M) : ℂ := (-D.μ / (1 - 2 * ε) : ℝ) + k₀ * π p
      let L₀ (p : ℝ × M) := (N p).comp ((G ((π p).re, (π p).im)).comp e)
      let L₀' (p : ℝ × M) := (N' p).comp ((G ((π p).re, (π p).im)).comp ((k₀ * I : ℂ) • e))
      X₁.IsAtlas D.field.isFrame D.u X.v X.Ω X.σ X.P X.B X.d X.foot K₁ (4 * D.μ) ℓ' X.Z
        (edgePlaces (D.field.axisPlace 0)) (edgePlaces x₁) π₀ L₀ L₀' X.S X.m X.c ∧
      X₁.IsJoined (4 * D.μ) ℓ' (edgePlaces x₁) π₀ L₀ L₀' X.π X.L X.L'

end SeibergWitten.HeegaardPlug
