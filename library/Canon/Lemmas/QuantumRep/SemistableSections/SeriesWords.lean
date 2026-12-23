/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings

/-!
# Words of series that glue the bundle of a word of monomials

A word of loops whose coefficients are Laurent series glues the same bundle as a word of monomial
loops if the two differ by a matrix of functions regular off the marked point on the left and by a
holomorphic matrix on the right.  The values of the vacua of level `K` at their vectors differ by
the power `K` of one number.

## Main results

* `LaszloLoops.exists_forall_apply_seriesOperator_eq`: the two values.
-/

noncomputable section

open Topology
open scoped MatrixGroups
open FlatConnection QuantumRep.SUn

namespace LaszloLoops

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The values of the vacua at a word of series and at a word of monomials** that glue one
bundle. -/
theorem exists_forall_apply_seriesOperator_eq [NeZero N] (hN : 2 ≤ N) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {w : List (RootFactor N)} {v : List (SeriesFactor N)}
    {F G C : ℂ → Matrix (Fin N) (Fin N) ℂ} (hF : IsMatrixExpansion (seriesMatrix v).1 F)
    (hFdet : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (F s).det = 1)
    (hG : ∀ i j, IsRegularOffOrbit (mirrorMarking h) fun z => G z i j)
    (hC : ∀ i j, AnalyticAt ℂ (fun s => C s i j) 0)
    (hCdet : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (C s).det = 1)
    (hGC : ∀ᶠ s in 𝓝[≠] (0 : ℂ), G (Complex.I + s) * F s = loopMatrix w s * C s) :
    ∃ χ : ℂ, χ ≠ 0 ∧ ∀ K, ∀ φ ∈ vacuaFibre hN K (mirrorMarking h),
      φ (seriesOperator hN K v (CFT.slHighestVector hN (vacuumWeight hN K))) =
        χ ^ K * φ (loopOrbitVector hN K w) := by
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  obtain ⟨Q, hpt, hco⟩ := hP.exists_insertionData Unit
  choose c hc hc0 using fun i j => LaurentSeries.exists_isExpansionAtZero_of_analyticAt (hC i j)
  have hexp : IsMatrixExpansion (Matrix.of c) C := hc
  obtain ⟨D, hD⟩ : ∃ D : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ), D.1 = Matrix.of c :=
    ⟨⟨_, hexp.det.eq_series (LaurentSeries.IsExpansionAtZero.of_eventuallyEq
      expansionPairs.one_mem (hCdet.mono fun _ => Eq.symm))⟩, rfl⟩
  rw [← hD] at hexp
  set W := seriesMatrix (w.map monomialFactor)
  have hM : IsMatrixExpansion (W * D * (seriesMatrix v)⁻¹).1 fun s => G (Complex.I + s) :=
    fun i j => by
      refine ((((isMatrixExpansion_loopMatrix w).mul hexp).mul hF.adjugate) i j).of_eventuallyEq ?_
      filter_upwards [hGC, hFdet] with s hs hs'
      rw [← hs, mul_assoc, Matrix.mul_adjugate, hs', one_smul, mul_one]
  obtain ⟨T, hT, χ, hχ, hφ⟩ := exists_forall_apply_seriesOperator hN Q fun i j =>
    (hP.mem_expansions_iff (mirrorMarking_centre hh) hpt (.of_forall hco) _).2 ⟨_, hG i j, hM i j⟩
  obtain ⟨χ', hχ', hv⟩ := exists_forall_seriesOperator_eq hN (w := w.map monomialFactor)
    (w' := T ++ v) (by
      rw [seriesMatrix_append, hT, inv_mul_cancel_right, inv_mul_cancel_left,
        mem_regularLoops_iff, hD]
      exact hc0)
  simp only [seriesOperator_append, ← loopOrbitVector_eq] at hv
  refine ⟨χ * χ', mul_ne_zero hχ hχ', fun K φ hφK => ?_⟩
  rw [hφ K φ ((hP.mem_vacuaFibre_iff (mirrorMarking_centre hh) hpt (.of_forall hco) hN K φ).1 hφK),
    hv, map_smul, smul_eq_mul, mul_pow, mul_assoc]

end LaszloLoops

end
