/-
The wide curve of a constant disc in the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurveAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideDiscCurve

/-!
# Lines at rest

The lines of a generator are a surface that does not move. We show that its setting is at rest, and
that its wide curve is static.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsSetting.isAtRest`: the setting is at rest.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideCurve.isStatic`: **the curve is static**.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric
open SeibergWitten.VortexSurface Set
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- The setting of a surface that does not move is at rest, if its normal section does not move. -/
theorem AlignedField.RigidSurface.IsSetting.isAtRest {A : Set M} {H' : Handle w d}
    {μ B η δ₁ η₁ K' κ' ℓ' : ℝ} {N : AlignedField F A H' P ν ε δ μ B} {C : ℕ → ℝ}
    {q : ℂ → SymmetricProductSpace S g} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
    {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}
    {R : N.RigidSurface K' κ' ℓ' C η q u G₁ G₂ x k m n δ₁ η₁ σ₀} {Ω Z : Set (ℝ × M)}
    {σ P' B' : ℝ → M → ℍ[ℝ]} {d' : ℝ} {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} (h : R.IsSetting Ω Z σ P' B' d' foot R' D)
    {x' : Fin g ⊕ Fin g → ℝ} (hR : R.curve = fun j => (N.guide j fun _ => x' j).curve)
    (hv : ∀ r, R.unit r = R.unit 0) (hσ : ∀ r, σ r = σ 0)
    (hf : ∀ (r : ℝ) (y : M), ‖σ 0 y‖ < d' → foot (r, y) = (r, (foot (0, y)).2)) : D.IsAtRest := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨fun j r t => by simp [hR, AlignedField.guide, edgeGuide, edgeCurve], hv, hσ, hf⟩

variable [RiemannSurface S] [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S}
  {x : SymmetricProductSpace S g}

/-- **The wide curve of a constant disc** does not move, if its setting is at rest and the frame on
the strip does not depend on the time. -/
theorem DiscSetting.IsWideCurve.isStatic (hT : IsPlugDiagram a b c T)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
      (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) X t}
    {R : RegularDisc p a b s x x (.const _ x) 0} {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {A : Fin g ⊕ Fin g → EdgeAxis w d} {K₁ ℓ' : ℝ} {x₀ x₁ : Fin g ⊕ Fin g → ℝ} {Q : WideCurve M g}
    (h : D.IsWideCurve R G A K₁ ℓ' x₀ x₁ Q) (hD : D.IsAtRest) (hε : ε ∈ Ioc 0 (1 / 4))
    (hℓ : ℓ' ≤ ℓ / 4) (hZ : Q.Z = ∅)
    {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x}
    (hG : ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv R.chart (q, CR.rep R.curve q) (G q v) = W q.1 v) :
    Q.IsStatic (1 - 2 * ε) := by
  obtain ⟨hv, hσ, -, -, hd, hf⟩ := h.setting_eq
  obtain ⟨r, E, π, N, N', F₁, E', k, n₁, n₂, S₀, B, m, c', hE', -, hE, hm, hS, -, -, -, hj⟩ :=
    h.exists_isAtlas
  exact hD.isStatic hT hε hE hm (fun z hz => hE' z hz (by simp [hZ])) hG hℓ hS hv hσ hd hf hj

end SeibergWitten.HeegaardPlug
