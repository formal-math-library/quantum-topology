import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Restriction

/-!
# Classes with no strand of a colour

A map of `K₀(T^lam)` to the tensor product that sends triples to standard vectors sends the
projective without black strands to the tensor product of the highest weight vectors, and the
classes of colour content `ν` to vectors that `E i` kills when `ν i = 0`.

## Main statements

* `Canon.TensorProductAlgebra.map_of_no_black`: the highest vector.
* `Canon.TensorProductAlgebra.raising_map_of_eq_zero`: `E i` kills what has no colour `i`.
-/

noncomputable section

namespace Canon

universe u v

open QuantumGroup
open scoped Classical

variable {I : Type u} {D : CartanDatum I}

namespace QuantumGroup.HighestWeightTensor

/-- Red strands alone give the tensor product of the highest weight vectors. -/
lemma standardVector_replicate_none : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ),
    standardVector D n (List.replicate ℓ none) = highest D n := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro n
    rw [List.replicate_zero, standardVector_nil]
    rfl
  | succ m ih =>
    intro n
    rw [List.replicate_succ', standardVector_append_none, ih]
    rfl

end QuantumGroup.HighestWeightTensor

namespace TensorProductAlgebra

open HighestWeightTensor

variable {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ} {lam : Fin ℓ → I → ℕ}
  {η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam}

/-- The triple without black strands goes to the highest vector. -/
lemma map_of_no_black
    (hη : ∀ (ν : I →₀ ℕ) (w : Stendhal.Triple ν ℓ),
      η (K0.of P lam (projective P lam w)) = standardVector D lam w.val)
    (w : Stendhal.Triple (0 : I →₀ ℕ) ℓ) :
    η (K0.of P lam (projective P lam w)) = highest D lam := by
  rw [hη, ← standardVector_replicate_none lam]
  congr 1
  refine List.eq_replicate_iff.2 ⟨by simp [KLR.size], fun p hp => ?_⟩
  rw [← Multiset.mem_coe, w.2] at hp
  exact (Multiset.eq_of_mem_replicate (by simpa using hp))

/-- `E i` kills the images of the classes with no strand of colour `i`. -/
theorem raising_map_of_eq_zero
    (hη : ∀ (ν : I →₀ ℕ) (w : Stendhal.Triple ν ℓ),
      η (K0.of P lam (projective P lam w)) = standardVector D lam w.val)
    {ν : I →₀ ℕ} {i : I} (hi : ν i = 0) (Y : GradedProjective (degreePiece P lam ν)) :
    raising D lam i (η (K0.of P lam Y)) = 0 := by
  refine eq_zero_of_forall_standardVector_left fun l => ?_
  by_cases h : Stendhal.redCount l = ℓ
  · obtain ⟨μ, w, rfl⟩ := Stendhal.exists_triple_val.2 h
    rw [raising_apply]
    exact quasiRTwistedForm_E_smul_map_eq_zero hη i w Y fun he => by simp [← he] at hi
  · simp [standardVector_eq_zero lam (z := l) (by rwa [← Stendhal.redCount_eq_redStrands])]

end TensorProductAlgebra

end Canon

end
