/-
Settings of holomorphic discs with larger numbers.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideDiscCurve

/-!
# Larger settings

The setting of a disc has a number `t` that is larger than the scale of the handles. We may take a
larger number, and the pages, the sheets and the wide curve stay the same.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideCurve.ofLE`: the wide curve of a disc.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsSetting.ofLE`: the setting of a surface.
-/

open FloerAnalysis FloerAnalysis.GenericCurves Metric SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t t' : ℝ}
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {X₀ : Fin g ⊕ Fin g → ℂ → ℂ}
  {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm f (ζ.re, ζ.im)) X₀ t}

/-- The wide curve of a disc is also that of a setting with a larger number `t'`. -/
theorem DiscSetting.IsWideCurve.ofLE {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S}
    {x y : SymmetricProductSpace S g} {n : ℕ} {R : RegularDisc p a b s x y f n}
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {A : Fin g ⊕ Fin g → EdgeAxis w d} {K₁ ℓ' : ℝ}
    {x₀ x₁ : Fin g ⊕ Fin g → ℝ} {X : WideCurve M g} (h : D.IsWideCurve R G A K₁ ℓ' x₀ x₁ X)
    (ht : t ≤ t') : (D.ofLE ht).IsWideCurve R G A K₁ ℓ' x₀ x₁ X := by
  obtain ⟨h1, h2, r, E, π, N, N', F₁, E', k, n₁, n₂, S₀, B, m, c', h3, hr, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, r, E, π, N, N', F₁, E', k, n₁, n₂, S₀, B, m, c', h3, hr, { h4 with }, { h5 with },
    fun j => { h6 j with }, h7⟩

omit [RiemannSurface S] [Nonempty S] in
/-- The setting of a rigid surface, with a larger number `t'`. -/
theorem AlignedField.RigidSurface.IsSetting.ofLE [T2Space M] [CompactSpace M] {A : Set M}
    {H' : Handle w d} {μ B η δ₁ η₁ K' κ' ℓ' : ℝ} {N : AlignedField F A H' P ν ε δ μ B} {C : ℕ → ℝ}
    {q : ℂ → SymmetricProductSpace S g} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
    {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}
    {R : N.RigidSurface K' κ' ℓ' C η q u G₁ G₂ x k m n δ₁ η₁ σ₀} {Ω Z : Set (ℝ × M)}
    {σ P' B' : ℝ → M → ℍ[ℝ]} {d' : ℝ} {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X₀ t} (h : R.IsSetting Ω Z σ P' B' d' foot R' D)
    (ht : t ≤ t') : R.IsSetting Ω Z σ P' B' d' foot R' (D.ofLE ht) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

end SeibergWitten.HeegaardPlug
