/-
The linearised Seiberg-Witten equations on the product as operators on paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Adjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeField

/-!
# The linearised equations at a pair as operators on paths

Let `ι` carry variations on the product of the line with a three-manifold to square integrable paths
in a Hilbert space, and let `R` be a Green operator on these paths. The linearised Seiberg-Witten
equations at a pair are an operator `1 + b R` if this is true on sufficiently many test fields.

## Main definition

* `SeibergWitten.VortexSurface.IsPairOperator`: these operators.

## Main results

* `SeibergWitten.VortexSurface.IsPairOperator.norm_apply_le`: **estimates** for test fields are
  estimates for all paths.
* `SeibergWitten.VortexSurface.IsPairOperator.add`: **another pair.**
-/

open FloerAnalysis (fibreMul)
open Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Sums of terms. -/
private theorem greenOperator_add_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R : SquarePaths H →L[ℝ] SquarePaths H} (b c : ℝ →ᵇ H →L[ℝ] H) (f : SquarePaths H) :
    greenOperator R (b + c) f = greenOperator R b f + fibreMul volume 2 c (R f) := by
  have h1 : greenOperator R (b + c) f = f + fibreMul volume 2 (b + c) (R f) := rfl
  rw [h1, map_add, add_apply, ← add_assoc]
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The operator `1 + b R` on paths is the linearised equation at the pair `(A, φ)`, and its adjoint
is the formal adjoint, if `ι` carries test fields to paths. -/
structure IsPairOperator (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ι : (ℝ → Y → SpinorPair) → SquarePaths H)
    (R : SquarePaths H →L[ℝ] SquarePaths H) (b : ℝ →ᵇ H →L[ℝ] H) (A φ : ℝ → Y → ℍ[ℝ]) : Prop where
  dense : Dense {f | ∃ V, IsTestField univ V ∧ R f = ι V}
  apply_eq {f V} (hV : IsTestField univ V) (hf : R f = ι V) :
    greenOperator R b f = ι (pathHessian he u 1 A φ V)
  dense_adjoint : Dense {f | ∃ V, IsTestField univ V ∧ adjoint R f = ι V}
  adjoint_apply_eq {f V} (hV : IsTestField univ V) (hf : adjoint R f = ι V) :
    greenOperator (adjoint R) (adjointTerm b) f = ι (pathHessian he u (-1) A φ V)

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
    ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
include hι

/-- The norm of a test field. -/
theorem norm_eq_pathMean_of_inner {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
    ‖ι V‖ = pathMean e V := by
  rw [norm_eq_sqrt_real_inner, hι V V hV hV]
  simp only [real_inner_self_eq_norm_sq, pathMean]

variable [CompleteSpace H] {R : SquarePaths H →L[ℝ] SquarePaths H} {b c : ℝ →ᵇ H →L[ℝ] H}
  {A φ A' φ' : ℝ → Y → ℍ[ℝ]} (h : IsPairOperator he u ι R b A φ)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
include h hu hu0 hA hφ

/-- **Estimates for test fields** are estimates for all paths. -/
theorem IsPairOperator.norm_apply_le {k : ℕ} {W : Fin k → ℝ → Y → SpinorPair}
    (hW : ∀ i, IsTestField univ (W i)) {C : ℝ}
    (hC : ∀ V, IsTestField univ V → pathMean e V ≤ C * (pathMean e (pathHessian he u 1 A φ V) +
      ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖))
    (f : SquarePaths H) :
    ‖R f‖ ≤ C * (‖greenOperator R b f‖ + ‖fun i => ⟪ι (W i), R f⟫‖) := by
  refine h.dense.induction (P := fun f => ‖R f‖ ≤ C * (‖greenOperator R b f‖ +
    ‖fun i => ⟪ι (W i), R f⟫‖)) ?_ (isClosed_le (by fun_prop) (by fun_prop)) f
  rintro f ⟨V, hV, hf⟩
  have h1 := hV.pathHessian (he := he) hu hu0 hA hφ 1
  simp only [h.apply_eq hV hf, hf, norm_eq_pathMean_of_inner hι hV, norm_eq_pathMean_of_inner hι h1,
    hι _ _ (hW _) hV]
  exact hC V hV

/-- **Another pair** changes the terms of order zero. -/
theorem IsPairOperator.add
    (hadd : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ι (fun t y => V t y + V' t y) = ι V + ι V')
    (hd : Dense (ι '' {V | IsTestField univ V}))
    (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2)
    (hc : ∀ V, IsTestField univ V → fibreMul volume 2 c (ι V) = ι fun t y =>
      fieldTerm 1 (direction he u y) (A' t y - A t y) (φ' t y - φ t y) (V t y)) :
    IsPairOperator he u ι R (b + c) A' φ' := by
  have h1 (s : ℝ) {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) : IsTestField univ
      fun t y => fieldTerm s (direction he u y) (A' t y - A t y) (φ' t y - φ t y) (V t y) :=
    hV.of_eq_zero (contMDiff_fieldTerm hu hu0 (A := fun t y => A' t y - A t y)
      (φ := fun t y => φ' t y - φ t y) (hA'.sub hA) (hφ'.sub hφ) hV.1 s)
        fun t y h => by simp [fieldTerm, h]
  have h2 (s : ℝ) {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
      ι (pathHessian he u s A φ V) + ι (fun t y => fieldTerm s (direction he u y)
        (A' t y - A t y) (φ' t y - φ t y) (V t y)) = ι (pathHessian he u s A' φ' V) := by
    rw [← hadd _ _ (hV.pathHessian (he := he) hu hu0 hA hφ s) (h1 s hV)]
    exact congrArg ι (funext₂ fun t y => (pathHessian_eq_add A φ A' φ').symm)
  refine ⟨h.dense, fun {f V} hV hf => ?_, h.dense_adjoint, fun {f V} hV hf => ?_⟩
  · rw [greenOperator_add_apply, h.apply_eq hV hf, hf, hc V hV, h2 1 hV]
  · have h3 : adjointTerm (b + c) = adjointTerm b + adjointTerm c :=
      BoundedContinuousFunction.ext fun t => map_add (adjoint (𝕜 := ℝ) (E := H) (F := H)) _ _
    have h4 : fibreMul volume 2 (adjointTerm c) (ι V) = ι fun t y =>
        fieldTerm (-1) (direction he u y) (A' t y - A t y) (φ' t y - φ t y) (V t y) := by
      refine hd.eq_of_inner_left ℝ ?_
      rintro _ ⟨W, hW, rfl⟩
      rw [← adjoint_fibreMul, ContinuousLinearMap.adjoint_inner_left, hc W hW, hι _ _ hV (h1 1 hW),
        hι _ _ (h1 (-1) hV) hW]
      simp only [inner_fieldTerm, neg_neg]
    rw [h3, greenOperator_add_apply, h.adjoint_apply_eq hV hf, hf, h4, h2 (-1) hV]

end SeibergWitten.VortexSurface
