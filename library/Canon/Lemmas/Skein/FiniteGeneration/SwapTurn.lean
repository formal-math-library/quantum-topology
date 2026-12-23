/-
The turn-back system of the strip swap and its skein relation.
-/
import Canon.Lemmas.Skein.FiniteGeneration.LocalResolution
import Canon.Lemmas.Skein.FiniteGeneration.SwapCross
import Canon.Lemmas.Skein.FiniteGeneration.SwapFinger
import Canon.Lemmas.Skein.FiniteGeneration.SwapSmoothing

/-!
# The turn-back system of the strip swap

The stack of the strip swap, the two closed curves `α ∪ k₁` and `β ∪ k₂`, has one crossing of
its two connectors, at which it is the standard crossing in the chart
`Skein.StripSwap.crossChart`.  The skein relation at this crossing involves the two smoothings
of the stack.  One of them is the fingered curve at the time `0`, which spans the same framed
links as the curve `K` of the swap.  The other one is the *turn-back system*: the stack with the
arcs of the `0`-smoothing of the chart in place of the crossing.  Hence the framed links with
core `K` lie in the span of those of the stack and of the turn-back system.

## Main results

* `Skein.StripSwap.Setup.exists_turnback_cores`: the turn-back system, its points, its crossings
  and the skein relation.
-/

open Set Function Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.StripSwap

open Skein.Fibred

open Skein.KauffmanSphere (zeroArcs inftyArcs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {K : ℝ → F × ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Profile}
  {ι : Type*} {h : ι → ℝ → ℝ} {sa sb : ℝ}

omit [ChartedSpace H F] [IsManifold I ∞ F] in
/-- The shadow of the centre of the chart at the crossing of the connectors. -/
theorem crossChart_zero_fst (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (P : Profile) (τ : ℝ) : (crossChart e P τ 0).1 = e.symm !₂[P.x₀, 0] := by
  simp [crossChart, thick]

namespace Setup

/-- **The turn-back system of the strip swap.**  There is a core system `c₃` with regular
shadows whose points are the points of the stack off the standard ball of the chart at the
crossing of the connectors together with the two arcs of the `0`-smoothing in the ball; the
crossings of its shadows are crossings of the shadows of the stack other than the crossing of
the connectors; and the framed links with core `K` lie in the span of the framed links whose
cores are the stack and of those whose cores are `c₃`. -/
theorem exists_turnback_cores [Finite ι] [T2Space F] (hS : Setup o K e P h sa sb)
    (hE : Module.finrank ℝ E = 2) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (n₃ : ℕ) (c₃ : Fin n₃ → ℝ → F × ℝ), IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c₃ ∧
      IsRegularOver o Prod.fst c₃ univ ∧
      (∀ x, (∃ i s, c₃ i s = x) ↔
        ((∃ i s, stack K e P sa sb i s = x) ∧ x ∉ crossChart e P 1 '' standardBall) ∨
          x ∈ crossChart e P 1 '' (zeroArcs ∩ standardBall)) ∧
      crossingSet Prod.fst c₃ ⊆
        crossingSet Prod.fst (stack K e P sa sb) \ {e.symm !₂[P.x₀, 0]} ∧
      coreSpan o R A (fun _ : Fin 1 => K) ≤
        coreSpan o R A (stack K e P sa sb) ⊔ coreSpan o R A c₃ := by
  have hfd : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  obtain ⟨τ, e', t₁, c₁, t₂, c₂, hτ, hst⟩ := hS.exists_isStandardCores
  obtain ⟨n₀, d₀, n₁, d₁, hd₀, hd₁, hreg₀, hreg₁, hpt₀, hpt₁, hcr₀, hcr₁, -, h2, h3⟩ :=
    hst.exists_smoothing_cores hS.fibred hE3 R A hS.isCoreSystem_stack hS.isRegularOver_stack
  rw [crossChart_zero_fst] at hcr₀ hcr₁
  have hfing : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => fingered K e P sa sb 0) :=
    hS.isCoreFamily_fingered.2 0 ⟨le_rfl, zero_le_one⟩
  -- the smoothing whose points are those of the fingered curve spans the links of `K`
  have key : ∀ {n : ℕ} {d : Fin n → ℝ → F × ℝ}, IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) d →
      (∀ x, (∃ i s, d i s = x) ↔
        ((∃ i s, stack K e P sa sb i s = x) ∧ x ∉ crossChart e P 1 '' standardBall) ∨
          x ∈ crossChart e P 1 '' (inftyArcs ∩ standardBall)) →
      coreSpan o R A (fun _ : Fin 1 => K) = coreSpan o R A d := by
    intro n d hd hpt
    rw [hS.coreSpan_eq_coreSpan_fingered_zero R A]
    refine coreSpan_eq_of_iUnion_range_eq o R A hfing hd ?_
    ext x
    simp only [mem_iUnion, mem_range]
    rw [hpt x, ← hS.exists_fingered_zero_iff x]
    exact ⟨fun ⟨_, s, hs⟩ => ⟨s, hs⟩, fun ⟨s, hs⟩ => ⟨0, s, hs⟩⟩
  rcases hτ with rfl | rfl
  · refine ⟨n₀, d₀, hd₀, hreg₀, hpt₀, hcr₀, ?_⟩
    rw [key hd₁ hpt₁]
    exact h3
  · rw [crossChart_neg_one_image_standardBall, crossChart_neg_one_image_zeroArcs] at hpt₀
    rw [crossChart_neg_one_image_standardBall, crossChart_neg_one_image_inftyArcs] at hpt₁
    refine ⟨n₁, d₁, hd₁, hreg₁, hpt₁, hcr₁, ?_⟩
    rw [key hd₀ hpt₀]
    exact h2

end Setup

end Skein.StripSwap
