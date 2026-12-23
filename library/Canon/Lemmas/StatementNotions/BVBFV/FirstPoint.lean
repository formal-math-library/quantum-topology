/-
Functions of the first point times forms on pairs of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.StatementNotions.BVBFV.CovectorFunction
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Functions of the first point

The derivative of a form on pairs of points times a function of the first point.

## Main results

* `StatementNotions.BVBFV.eq_zero_of_sum_covector_smul`: products with all covectors.
* `StatementNotions.BVBFV.extDeriv_fst_smul_apply`: `d (f θ) = df ∧ θ + f dθ`.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- **A function of `m` vectors is zero** if all its products with covectors are and the vectors
reach, for any `m` of them, one that is independent of these. -/
theorem eq_zero_of_sum_covector_smul {E X A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup A] [Module ℝ A] {m : ℕ} {T : (Fin m → X) → A} {p : X → E}
    {D : Set X} (hD : ∀ u : Fin m → E, ∃ e ∈ D, p e ∉ Submodule.span ℝ (range u))
    (h : ∀ (φ : E →L[ℝ] ℝ) (v : Fin (m + 1) → X), (∀ i, v i ∈ D) →
      ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ) * φ (p (v i))) • T (i.removeNth v) = 0)
    {v : Fin m → X} (hv : ∀ i, v i ∈ D) : T v = 0 := by
  obtain ⟨e, he, hspan⟩ := hD (p ∘ v)
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hspan
  have h0 := h (LinearMap.toContinuousLinearMap φ) (Fin.cons e v)
    (Fin.cases he hv)
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_, add_zero] at h0
  · refine (smul_eq_zero.1 h0).resolve_left ?_
    simpa using hφ
  · have hi : φ (p (v i)) = 0 := hker (Submodule.subset_span (mem_range_self i))
    simp [hi]

variable {n q : ℕ} {P : PolarisedManifold n} {θ : P.PairForm q}

/-- **The Leibniz rule** for a function of the first point, at pairs of distinct points. -/
theorem extDeriv_fst_smul_apply (hθ : IsSmoothOnTwoPoints P θ) {f : P.M → ℝ}
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f) {x : P.M × P.M} (hx : x.1 ≠ x.2)
    (v : Fin (q + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x => f x.1 • θ x : P.PairForm q) x v =
      ∑ i : Fin (q + 1), (-1 : ℝ) ^ (i : ℕ) * (NormedSpace.fromTangentSpace (f x.1)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ) f x.1 (v i).1) * θ x (i.removeNth v)) +
      f x.1 * Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) θ x v := by
  have hfx : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) f x.1 := (hf x.1).mdifferentiableAt (by simp)
  refine (Manifold.extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ ℝ)
    (f := fun x : P.M × P.M => f x.1) (hfx.comp x mdifferentiableAt_fst)
    ((hθ.contDiffWithinAt x hx).differentiableWithinAt (by simp)) v).trans ?_
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  have h : mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ) (fun x : P.M × P.M => f x.1) x (v i) =
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ) f x.1 (v i).1 := by
    rw [show (fun x : P.M × P.M => f x.1) = f ∘ Prod.fst from rfl,
      mfderiv_comp x hfx mdifferentiableAt_fst, mfderiv_fst]
    rfl
  rw [h]
  push_cast [zsmul_eq_mul]
  rfl

end StatementNotions.BVBFV
