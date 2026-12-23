/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.SolidTorusSkein

/-!
# Building and reading the predicate `IsIdempotentClosure`

The element `Q_μ` is used through three lemmas: an expansion of `e_μ` into braid words gives one,
every one comes from such an expansion, and a linear map of the Hecke algebra taking each braid
to its closure takes `e_μ` to `α_μ Q_μ`.

## Main statements

* `SkeinStructure.isIdempotentClosure_of`: the element built from an expansion of `e_μ`.
* `SkeinStructure.exists_of_isIdempotentClosure`: the expansion behind an element `Q_μ`.
* `SkeinStructure.exists_smul_eq_apply_of_isIdempotentClosure`: `α_μ Q_μ` is the image of `e_μ`.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.FramedAnnulus

variable {K : Type*} [Field K] {v s : Kˣ} {μ : YoungDiagram} {Q : AnnulusAlgebra v s}

/-- A closed idempotent is the closure of the element of Aiston and Morton, scaled. -/
theorem exists_of_isIdempotentClosure (h : IsIdempotentClosure v s μ Q) :
    ∃ (α : K) (f : List (Fin (μ.cells.card - 1) × Bool) →₀ K), α ≠ 0 ∧
      aistonMortonElement (1 : Kˣ) s μ * aistonMortonElement (1 : Kˣ) s μ =
        α • aistonMortonElement (1 : Kˣ) s μ ∧
      aistonMortonElement (1 : Kˣ) s μ = f.sum (fun w c => c •
        SkeinAlgebra.ofBraid (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹)
          (Braid.BraidGroup.mk _ (FreeGroup.mk w))) ∧
      α • Q = f.sum fun w c => c • closure _ _ _ w :=
  h

/-- The scaled closure of the element of Aiston and Morton is a closed idempotent. -/
theorem isIdempotentClosure_of (α : K) (f : List (Fin (μ.cells.card - 1) × Bool) →₀ K)
    (hα : α ≠ 0)
    (hsq : aistonMortonElement (1 : Kˣ) s μ * aistonMortonElement (1 : Kˣ) s μ =
      α • aistonMortonElement (1 : Kˣ) s μ)
    (he : aistonMortonElement (1 : Kˣ) s μ = f.sum (fun w c => c •
      SkeinAlgebra.ofBraid (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹)
        (Braid.BraidGroup.mk _ (FreeGroup.mk w))))
    (hQ : α • Q = f.sum fun w c => c • closure _ _ _ w) : IsIdempotentClosure v s μ Q :=
  ⟨α, f, hα, hsq, he, hQ⟩

/-- A linear map of the Hecke algebra which takes every braid to its closure takes `e_μ` to
`α Q_μ`, where `e_μ e_μ = α e_μ`. -/
theorem exists_smul_eq_apply_of_isIdempotentClosure
    (τ : SkeinAlgebra K (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹) μ.cells.card →ₗ[K]
      AnnulusAlgebra v s)
    (hτ : ∀ w : List (Fin (μ.cells.card - 1) × Bool),
      τ (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk _ (FreeGroup.mk w))) = closure _ _ _ w)
    (h : IsIdempotentClosure v s μ Q) :
    ∃ α : K, α ≠ 0 ∧ aistonMortonElement (1 : Kˣ) s μ * aistonMortonElement (1 : Kˣ) s μ =
        α • aistonMortonElement (1 : Kˣ) s μ ∧
      α • Q = τ (aistonMortonElement (1 : Kˣ) s μ) := by
  obtain ⟨α, f, hα, hsq, he, hQ⟩ := exists_of_isIdempotentClosure h
  refine ⟨α, hα, hsq, ?_⟩
  rw [hQ, he, map_finsuppSum]
  exact Finsupp.sum_congr fun w _ => by rw [map_smul, hτ]

end SkeinStructure

end
