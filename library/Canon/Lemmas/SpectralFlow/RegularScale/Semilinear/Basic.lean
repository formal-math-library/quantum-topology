/-
Quadratic perturbations of a block of a solvable operator on its scale.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Regularity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Smooth sections lie in every order

* `SpectralFlow.SolvableOperator.embed_succ_eq`: the embedding of order `m + 1` through the image
  and the embedding of order `m`.
* `SpectralFlow.SolvableOperator.embed_mem_range_inclusion_pow`: smooth sections lie in every order.
-/

open Module Filter Topology UniformSpace
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

namespace SolvableOperator

variable (hT : SolvableOperator T)

/-- The embedding of order `m + 1` through the image and the embedding of order `m`. -/
theorem embed_succ_eq (m : ℕ) (u : S) :
    hT.embed (m + 1) u = hT.embed m (T u) - hT.shiftConst • hT.embed m u := by
  rw [← map_smul, ← map_sub, embed_apply, embed_apply, pow_succ, LinearEquiv.mul_apply,
    shiftEquiv_apply]

/-- Smooth sections lie in every order. -/
theorem embed_mem_range_inclusion_pow (m n : ℕ) (u : S) :
    hT.embed m u ∈ (hT.inclusion ^ n).range :=
  ⟨hT.embed (m + n) u, hT.inclusion_pow_embed m n u⟩

end SolvableOperator

end SpectralFlow
