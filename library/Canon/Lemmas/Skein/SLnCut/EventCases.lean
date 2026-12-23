import Canon.Lemmas.Skein.SLnCut.StrandSplice
import Canon.Lemmas.Skein.SLnCut.SweepMoves

/-!
# The two kinds of events

An event of a sweep of a generic web is a vertex or a fold, a nondegenerate critical point of the
coordinate across the wall on one strand.  So events keep sums if both kinds do.

## Main results

* `Skein.SLnCut.IsSweepWindow.event_cases`: the two kinds.
* `Skein.SLnCut.IsSweepWindow.exists_isEventInvariant_of_cases`: the reduction to them.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {M : Type*} [AddCommMonoid M]
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)} {f : FramedWeb (𝓡∂ 2) S₀ n → M}

/-- An event is a vertex or, away from the vertices, a nondegenerate fold of one strand. -/
theorem IsSweepWindow.event_cases (hw : IsSweepWindow o A ch ψ χ U Kc) {δ : ℝ}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : IsSweepGeneric ψ U δ c e) {q : Coords} (hq : q ∈ sweepEvents ψ U δ c e) :
    (∃ x, (endFrame e x).proj = ψ q) ∨ (∀ x, (endFrame e x).proj ≠ ψ q) ∧
      ∃ (κ : Fin nC ⊕ Fin nE) (t : ℝ), (∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) ∧
        (strandCurve c e κ t).proj = ψ q ∧ deriv (coordX ψ (strandCurve c e κ)) t = 0 ∧
        deriv (deriv (coordX ψ (strandCurve c e κ))) t ≠ 0 := by
  by_cases hx : ∃ x, (endFrame e x).proj = ψ q
  · exact .inl hx
  refine .inr ⟨not_exists.1 hx, ?_⟩
  obtain ⟨hqU, hqd, hq⟩ := hq
  have hF := hw.isWallChart.isFibreChart
  have key : ∀ {γ : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {t : ℝ},
      (γ t).proj = ψ q → (γ t).proj ∈ ψ '' U ∧ |coordX ψ γ t| ≤ δ := fun {γ t} ht =>
    ⟨⟨q, hqU, ht.symm⟩, by rwa [coordX, ht, hF.fibreInv_apply]⟩
  rcases hq with ⟨i, t, ht, hd⟩ | ⟨j, t, ht, htq, hd⟩ | hend
  · exact ⟨.inl i, t, fun j hj => absurd hj Sum.inl_ne_inr, ht, hd,
      h.circle i t (key ht).1 (key ht).2 hd⟩
  · exact ⟨.inr j, t, fun j' _ => ht, htq, hd, h.edge j t ht (key htq).1 (key htq).2 hd⟩
  · exact absurd hend hx

/-- **Events keep sums if vertices and folds do.** -/
theorem IsSweepWindow.exists_isEventInvariant_of_cases (hw : IsSweepWindow o A ch ψ χ U Kc)
    (hfold : ∃ T ∈ 𝓝 (0 : ℝ × ℝ),
      ∀ ⦃nC nE : ℕ⦄ ⦃c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
      ⦃e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
      ⦃W : FramedWeb (𝓡∂ 2) S n⦄, IsWebParam n c e → W.frames = webFrames c e →
      W.vertices = webVertices e → Sigma.fst '' W.frames ⊆ interior Kc →
      ∀ ⦃δ : ℝ⦄, IsSweepGeneric ψ U δ c e → ∀ ⦃q : Coords⦄, q ∈ sweepEvents ψ U δ c e →
      ∀ ⦃ε η₀ : ℝ⦄, 0 < η₀ → (∀ η : ℝ, |η| < η₀ → (-q 0 + η, ε) ∈ T) → |q 0| + η₀ ≤ δ →
      InjOn (levelHeight ε) (levelPoints ψ U W.frames (-q 0)) →
      (∀ η : ℝ, η ≠ 0 → |η| < η₀ → IsSweepGood n A ψ χ Kc {(-q 0 + η, ε)} c e) →
      (∀ x, (endFrame e x).proj ≠ ψ q) → ∀ ⦃κ : Fin nC ⊕ Fin nE⦄ ⦃t : ℝ⦄,
      (∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) → (strandCurve c e κ t).proj = ψ q →
      deriv (coordX ψ (strandCurve c e κ)) t = 0 →
      deriv (deriv (coordX ψ (strandCurve c e κ))) t ≠ 0 →
      ∃ η ∈ Ioo (0 : ℝ) η₀, ∀ ⦃m m' : M⦄, HasSweepSum pr A ψ χ f (-q 0 - η, ε) W m →
        HasSweepSum pr A ψ χ f (-q 0 + η, ε) W m' → m = m')
    (hvertex : ∃ T ∈ 𝓝 (0 : ℝ × ℝ),
      ∀ ⦃nC nE : ℕ⦄ ⦃c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
      ⦃e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
      ⦃W : FramedWeb (𝓡∂ 2) S n⦄, IsWebParam n c e → W.frames = webFrames c e →
      W.vertices = webVertices e → Sigma.fst '' W.frames ⊆ interior Kc →
      ∀ ⦃δ : ℝ⦄, IsSweepGeneric ψ U δ c e → ∀ ⦃q : Coords⦄, q ∈ sweepEvents ψ U δ c e →
      ∀ ⦃ε η₀ : ℝ⦄, 0 < η₀ → (∀ η : ℝ, |η| < η₀ → (-q 0 + η, ε) ∈ T) → |q 0| + η₀ ≤ δ →
      InjOn (levelHeight ε) (levelPoints ψ U W.frames (-q 0)) →
      (∀ η : ℝ, η ≠ 0 → |η| < η₀ → IsSweepGood n A ψ χ Kc {(-q 0 + η, ε)} c e) →
      ∀ ⦃x : Fin nE × Bool⦄, (endFrame e x).proj = ψ q →
      ∃ η ∈ Ioo (0 : ℝ) η₀, ∀ ⦃m m' : M⦄, HasSweepSum pr A ψ χ f (-q 0 - η, ε) W m →
        HasSweepSum pr A ψ χ f (-q 0 + η, ε) W m' → m = m') :
    ∃ T ∈ 𝓝 (0 : ℝ × ℝ), IsEventInvariant (n := n) pr A ψ χ U f Kc T := by
  obtain ⟨T₁, hT₁, hfold⟩ := hfold
  obtain ⟨T₂, hT₂, hvertex⟩ := hvertex
  refine ⟨T₁ ∩ T₂, inter_mem hT₁ hT₂, ?_⟩
  intro nC nE c e W hp hf hv hK δ hgen q hq ε η₀ hη hmem hδ hinj hgood
  rcases hw.event_cases hgen hq with ⟨x, hx⟩ | ⟨hne, κ, t, ht, htq, hd, hd2⟩
  · exact hvertex hp hf hv hK hgen hq hη (fun η h => (hmem η h).2) hδ hinj hgood hx
  · exact hfold hp hf hv hK hgen hq hη (fun η h => (hmem η h).1) hδ hinj hgood hne ht htq hd hd2

end Skein.SLnCut
