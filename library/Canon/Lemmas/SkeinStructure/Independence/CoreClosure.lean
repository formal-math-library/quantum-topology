/-
The element of the diagram with one cell is the core of the solid torus.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.Homfly.Satellite.CoreValue
import Canon.Lemmas.SkeinStructure.Interface.IdempotentClosure
import Canon.Lemmas.SymmetricFunction.SmallDiagrams

/-!
# The element `Q` of one cell

When closing words extends to linear maps on the Hecke algebras, the element `Q_μ` of a diagram
with one cell is the core of the solid torus.  So a homomorphism from the symmetric functions
which takes every `s_μ` to an element `Q_μ` takes `h₁` to the core.

## Main results

* `SkeinStructure.eq_core_of_isIdempotentClosure`: the element of one cell.
* `SkeinStructure.map_complete_one_eq_core`: the image of `h₁`.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.FramedAnnulus SymmetricFunction Braid

variable {K : Type*} [Field K] {v s : Kˣ}
  (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n →ₗ[K] AnnulusAlgebra v s)
  (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
    τ n (SkeinAlgebra.ofBraid _ _ (BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w)

include τ hτ in
/-- The element `Q_μ` of a diagram with one cell is the core of the solid torus. -/
theorem eq_core_of_isIdempotentClosure {μ : YoungDiagram} (hμ : μ.cells.card = 1)
    {Q : AnnulusAlgebra v s} (hQ : IsIdempotentClosure v s μ Q) :
    Q = closure _ _ _ (n := 1) [] := by
  have he := aistonMortonElement_of_card_eq_one (1 : Kˣ) s μ hμ
  have hcore : τ μ.cells.card 1 = closure _ _ _ (n := 1) [] := by
    have h := hτ μ.cells.card []
    rw [show FreeGroup.mk ([] : List (Fin (μ.cells.card - 1) × Bool)) = 1 from rfl, map_one,
      map_one] at h
    rw [h]
    generalize μ.cells.card = n at hμ
    subst hμ
    rfl
  obtain ⟨α, hα, hee, hQe⟩ := exists_smul_eq_apply_of_isIdempotentClosure _ (hτ _) hQ
  have h1 := hQe.symm
  have h2 : τ μ.cells.card (aistonMortonElement (1 : Kˣ) s μ) =
      α • τ μ.cells.card (aistonMortonElement (1 : Kˣ) s μ) := by
    rw [← map_smul, ← hee, he, one_mul]
  rw [h1] at h2
  exact ((smul_right_injective _ hα h2).trans (h1.symm.trans (by rw [he, hcore])))

include τ hτ in
/-- `h₁` goes to the core when every Schur function goes to the element of its diagram. -/
theorem map_complete_one_eq_core {ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s}
    (hQ : ∀ μ : YoungDiagram, IsIdempotentClosure v s μ (ι (schur K μ))) :
    ι (complete K 1) = closure _ _ _ (n := 1) [] := by
  obtain ⟨μ, hc, hμ, hr⟩ := exists_singleCell
  rw [← eq_core_of_isIdempotentClosure τ hτ hμ (hQ μ),
    SmallDiagrams.schur_row_eq_X K hc (hr 0)]
  simp [complete]

end SkeinStructure
