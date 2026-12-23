/-
Symmetry up to smooth forms along a change of a space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.States
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricSum

/-!
# Symmetry along a change

Symmetry up to smooth forms passes to segments of propagators and ignores the diagonal.  So along a
change between spaces with symmetric propagators those of the exact part are symmetric, too.

## Main results

* `QuantisationTheory.BVBFV.isSymmetricUpToSmooth_segment`
* `QuantisationTheory.BVBFV.SpaceChange.isSymmetricUpToSmooth_exactSpace`
-/

open Set
open scoped Manifold ContDiff
open Manifold FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

section Symmetric

variable {n : ℕ} {P : PolarisedManifold n}

/-- Symmetry up to smooth forms passes to segments. -/
theorem isSymmetricUpToSmooth_segment {η η' : P.PairForm n} (h : IsSymmetricUpToSmooth η)
    (h' : IsSymmetricUpToSmooth η') (t : ℝ) :
    IsSymmetricUpToSmooth ((1 - t) • η + t • η') := by
  obtain ⟨D, hD, hv⟩ := h
  obtain ⟨D', hD', hv'⟩ := h'
  refine ⟨fun q => (1 - t) • D q + t • D' q, fun x hx => ?_, fun q hq w => ?_⟩
  · rw [show formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x)
        (fun y => (1 - t) • D y + t • D' y) = fun z =>
      (1 - t) • formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) D z +
        t • formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) D' z from
      funext fun z => by ext v; rfl]
    exact ((hD x hx).const_smul _).add ((hD' x hx).const_smul _)
  · show (1 - t) * D q w + t * D' q w = ((1 - t) * η q w + t * η' q w) -
      (-1) ^ (n + 1) * ((1 - t) * (η q.swap fun i => ((w i).2, (w i).1)) +
        t * η' q.swap fun i => ((w i).2, (w i).1))
    rw [hv q hq w, hv' q hq w]
    ring

/-- Symmetry up to smooth forms ignores the diagonal. -/
theorem isSymmetricUpToSmooth_congr {η η' : P.PairForm n} (h : IsSymmetricUpToSmooth η)
    (he : ∀ q : P.M × P.M, q.1 ≠ q.2 → η' q = η q) : IsSymmetricUpToSmooth η' := by
  obtain ⟨D, hD, hv⟩ := h
  exact ⟨D, hD, fun q hq w => by rw [he q hq, he q.swap (Ne.symm hq)]; exact hv q hq w⟩

variable {ι : Type} [hι : Fintype ι] [hι' : DecidableEq ι]
  {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}

end Symmetric

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res}
  (D : SpaceChange W W' e) {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : ∀ P : PolarisedManifold (m + 1), Interaction (m + 1) P.M ι}
  {S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}

omit [Fintype ι] [DecidableEq ι] in
/-- Between symmetric propagators the propagators of the exact part are symmetric. -/
theorem SpaceChange.isSymmetricUpToSmooth_exactSpace (h : IsSymmetricUpToSmooth W.propagator)
    (h' : IsSymmetricUpToSmooth W'.propagator) (t : ℝ) :
    IsSymmetricUpToSmooth (D.exactSpace t).propagator := by
  have hS : Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
      (firstSum W D.a W.chiDual + secondSum W (fun r => W.chi r + changeFormA D.a r) D.b) :=
    isSmoothForm_of_mem_pairForms (Submodule.add_mem _ (productSum_mem _ _ _ _)
      (productSum_mem _ _ _ _))
  refine isSymmetricUpToSmooth_congr (isSymmetricUpToSmooth_add
    (isSymmetricUpToSmooth_segment h h' t) (hS.const_smul (-t))) fun z hne => ?_
  show W.propagator z + t • Manifold.extDeriv _ D.exactPrimitive z =
    (1 - t) • W.propagator z + t • W'.propagator z + (-t) • _
  rw [eq_sub_of_add_eq' (D.propagator_sub_eq hne).symm]
  module

end QuantisationTheory.BVBFV

end
