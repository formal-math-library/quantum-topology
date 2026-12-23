/-
Lemmas only: local terms at transverse embeddings from the stable linking number.
-/
import Canon.Lemmas.SkeinCount.Invariance.Embedded
import Canon.Lemmas.SkeinCount.Stability.Transfer

/-!
# Local terms at transverse embeddings of a scheme

The linking number is locally constant at a transverse embedding, so a boundary class constant
nearby gives the local term of a local sum of weights
(`SkeinsOnBranes.WeightedScheme.exists_hasLocalTerm_of_hasLocalWeight`).
-/

open Set Filter Topology Skein Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.WeightedScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {S : WeightedScheme B}

/-- At a transverse embedding near which the boundary class is constant, a local sum of weights
gives a local term. -/
theorem exists_hasLocalTerm_of_hasLocalWeight (hdim : finrank ℝ E = 6) {γ : ℝ → S.Param}
    (hγ : Continuous γ) {T : Set ℝ} {t₀ : ℝ} {c : S.Point} (hc : c ∈ S.moduli (γ t₀))
    (he : (S.curve c).IsEmbedded) (htr : (S.curve c).IsTransverse B (S.time (γ t₀)))
    {L₀ : OrientedLinkClass IM M}
    (hband : ∀ᶠ p in 𝓝 (S.time (γ t₀), c), (S.curve p.2).IsEmbedded →
      (S.curve p.2).IsTransverse B p.1 → ∀ L, (S.curve p.2).HasLink B p.1 L → L = L₀)
    {w : ℤ} (hw : S.HasLocalWeight γ T t₀ c w) : ∃ P, S.HasLocalTerm γ T t₀ {c} P :=
  ⟨_, hw.hasLocalTerm hγ (L₀ := L₀)
    (k := (S.curve c).chainNumber B (S.time (γ t₀)))
    (((S.eventually_chainNumber hdim hc he htr).and hband).mono
      fun _ hp _ _ _ he' htr' => ⟨hp.1 htr'.1, hp.2 he' htr'⟩)⟩

end SkeinsOnBranes.WeightedScheme

end
