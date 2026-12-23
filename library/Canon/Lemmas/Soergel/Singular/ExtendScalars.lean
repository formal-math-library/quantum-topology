import Canon.Soergel.Singular.Extension
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Elements and pieces of a complex with extended scalars

An element of the complex gives one of the extended complex by tensoring with one; it keeps its
bidegree and is non-zero if the element is.

## Main results

* `Soergel.GradedBimoduleComplex.extendedPiece_eq_bot`: no part in a homological degree in
  which the complex has none.
-/

open TensorProduct

noncomputable section

namespace Soergel.GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ σ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
  (M : GradedBimoduleComplex k wl wr) (ws : σ → ℤ)

/-- An element tensored with one keeps its bidegree. -/
theorem tmul_one_mem_extendedPiece {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) :
    m ⊗ₜ[k] (1 : MvPolynomial σ k) ∈ extendedPiece M ws a b := by
  refine Submodule.subset_span ⟨(a, b), m, 1, hm, ?_, rfl⟩
  simp only [sub_self]
  exact MvPolynomial.isWeightedHomogeneous_one k ws

/-- A non-zero element tensored with one is non-zero. -/
theorem tmul_one_ne_zero {m : M.carrier} (hm : m ≠ 0) :
    m ⊗ₜ[k] (1 : MvPolynomial σ k) ≠ 0 := fun h => hm <| by
  have h' := congrArg ((TensorProduct.rid k M.carrier).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      (MvPolynomial.aeval (fun _ : σ => (0 : k))).toLinearMap) h
  simpa using h'

/-- A homological degree without a part has none after extending the scalars. -/
theorem extendedPiece_eq_bot {b : ℤ} (h : ∀ a, M.piece a b = ⊥) (a : ℤ) :
    extendedPiece M ws a b = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨p, q⟩, m, f, hm, hf, rfl⟩
  simp only [Prod.fst_sub, Prod.snd_sub] at hm hf
  by_cases hq : b - q = 0
  · obtain rfl : q = b := by omega
    rw [h p, Submodule.mem_bot] at hm
    simp [hm]
  · rw [if_neg hq, Submodule.mem_bot] at hf
    simp [hf]

end Soergel.GradedBimoduleComplex
