/-
The strip swap: a closed curve which crosses a strip twice in the same direction is a product of
two curves plus a third system, each with fewer points over the middle line of the strip.
-/
import Canon.Lemmas.Skein.FiniteGeneration.StackProduct
import Canon.Lemmas.Skein.FiniteGeneration.SwapCount
import Canon.Lemmas.Skein.FiniteGeneration.SwapThird
import Canon.Lemmas.Skein.FiniteGeneration.SwapTurn
import Canon.Lemmas.Skein.Fibred.Charts

/-!
# The strip swap

Let `F` be an oriented surface and `K` a closed core curve of the thickened surface `F × ℝ` whose
shadow is regular and simple and crosses a strip of a chart of `F` along the two lines `x = 0`
and `x = 1`, both upwards (`Skein.StripSwap.Strip`).  The strip swap expresses the framed links
with core `K` in the skein algebra of `F` by framed links which meet the middle line of the strip
in fewer points.

The construction, in the chart of the strip: the two strands of `K` in the strip are pushed
towards each other, the first above the second, until they are two *fingers* which touch over a
point of the middle line (`Skein.StripSwap.fingered`, a family of core curves, so the span of
the framed links does not change: `Skein.StripSwap.Setup.coreSpan_eq_coreSpan_fingered_zero`).
The two fingers are the `∞`-smoothing of a crossing of two *connectors*, which run across the
strip from one strand to the other (`Skein.StripSwap.Setup.exists_fingered_zero_iff`).  The
crossing itself is the *stack* of two closed curves, one above the other
(`Skein.StripSwap.stack`), whose framed links are products in the skein algebra; the other
smoothing consists of two *turn-backs*, which do not cross the middle line.  The skein relation
at the crossing gives the result.

## Main results

* `Skein.StripSwap.Setup.coreSpan_stack_le`: the span of the framed links whose cores are the two
  curves of the stack lies in the product of the spans for the two curves.
* `Skein.StripSwap.Strip.exists_isSwapOf`: the strip swap.
-/

open Set Function

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.StripSwap

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] {o : Manifold.Orientation I F}
  {K : ℝ → F × ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ι : Type*} {h : ι → ℝ → ℝ} {sa sb : ℝ}

/-- **The stack is a product.**  In the skein algebra of the surface the span of the classes of
the framed links whose cores are the two curves of the stack lies in the product of the span for
the upper curve and the span for the lower curve. -/
theorem Setup.coreSpan_stack_le {P : Profile}
    (hS : Setup (thickenedOrientation o) K e P h sa sb) (hE : Module.finrank ℝ E = 2)
    (R : Type*) [CommRing R] (A : Rˣ) :
    coreSpan (thickenedOrientation o) R A (stack K e P sa sb) ≤
      coreSpan (thickenedOrientation o) R A (fun _ : Fin 1 => stack K e P sa sb 0) *
        coreSpan (thickenedOrientation o) R A (fun _ : Fin 1 => stack K e P sa sb 1) := by
  refine coreSpan_le_mul_of_iUnion_range_eq hE o R A hS.isCoreSystem_stack
    hS.isCoreSystem_upper hS.isCoreSystem_lower ?_ fun _ s _ s' _ => ?_
  · ext x
    simp only [mem_union, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, s, hs⟩
      fin_cases i
      · exact Or.inl ⟨0, s, hs⟩
      · exact Or.inr ⟨0, s, hs⟩
    · rintro (⟨-, s, hs⟩ | ⟨-, s, hs⟩)
      · exact ⟨0, s, hs⟩
      · exact ⟨1, s, hs⟩
  · have h1 := hS.one_le_snd_upper s
    have h2 := hS.snd_lower_le s'
    show (lower K e P sa sb s').2 < (upper K e P sa sb s).2
    linarith

/-- **The strip swap.**  Let the closed core curve `K` of the thickened surface `F × ℝ` cross a
strip of a chart of `F` twice in the same direction (`Skein.StripSwap.Strip`).  Then, in the
skein algebra of `F`, the span of the classes of the framed links with core `K` lies in the
product of the spans for two closed curves `K₁` and `K₂`, plus the span for a third system of
curves `K₃`, and each of the three is a system produced by the swap
(`Skein.StripSwap.IsSwapOf`): off the rectangle of the strip it runs along `K`, and it has fewer
points than `K` over the middle line of the rectangle. -/
theorem Strip.exists_isSwapOf [Finite ι] {d : ℝ} (hE : Module.finrank ℝ E = 2)
    (hS : Strip (thickenedOrientation o) K e d h sa sb) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (K₁ K₂ : Fin 1 → ℝ → F × ℝ) (n₃ : ℕ) (K₃ : Fin n₃ → ℝ → F × ℝ),
      coreSpan (thickenedOrientation o) R A (fun _ : Fin 1 => K) ≤
        coreSpan (thickenedOrientation o) R A K₁ * coreSpan (thickenedOrientation o) R A K₂ ⊔
          coreSpan (thickenedOrientation o) R A K₃ ∧
      IsSwapOf (thickenedOrientation o) K e d K₁ ∧
      IsSwapOf (thickenedOrientation o) K e d K₂ ∧
      IsSwapOf (thickenedOrientation o) K e d K₃ := by
  obtain ⟨P, rfl, hSet⟩ := hS.exists_setup (isFibred_fst hE o)
  obtain ⟨n₃, c₃, hc₃, hreg₃, hpts, hcross, hspan⟩ := hSet.exists_turnback_cores hE R A
  exact ⟨fun _ => stack K e P sa sb 0, fun _ => stack K e P sa sb 1, n₃, c₃,
    hspan.trans (sup_le_sup_right (hSet.coreSpan_stack_le hE R A) _),
    hSet.isSwapOf_single 0, hSet.isSwapOf_single 1,
    hSet.isSwapOf_of_points hc₃ hreg₃ hpts hcross⟩

end Skein.StripSwap
