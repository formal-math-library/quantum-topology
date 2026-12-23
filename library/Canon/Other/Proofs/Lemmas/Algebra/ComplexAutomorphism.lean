import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Automorphisms of the field of complex numbers

Two embeddings of a countable field into `ℂ` differ by an automorphism of `ℂ`; in particular all
primitive roots of unity of one order are conjugate.

## Main results

* `Canon.exists_ringEquiv_comp_eq`;
* `Canon.exists_ringEquiv_apply_eq_of_isPrimitiveRoot`.
-/

noncomputable section

open Polynomial Cardinal

namespace Canon

/-- Two embeddings of a countable field into `ℂ` differ by an automorphism of `ℂ`. -/
theorem exists_ringEquiv_comp_eq {R : Type} [Field R] [Countable R] (i j : R →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ r, σ (i r) = j r := by
  have key : ∀ (K L : Type) [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] [Algebra R K]
      [Algebra R L], ℵ₀ < Cardinal.mk K → Cardinal.mk K = Cardinal.mk L →
      ∃ σ : K ≃+* L, ∀ r, σ (algebraMap R K r) = algebraMap R L r := by
    intro K L _ _ _ _ _ _ hK hKL
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
    have hR : Cardinal.mk R ≤ ℵ₀ := Cardinal.mk_le_aleph0
    obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 <| by
      rw [← lift_injective (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ hs
          hR hK),
        ← lift_injective (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ ht hR
          (hKL ▸ hK)), hKL]
    refine ⟨IsAlgClosed.equivOfTranscendenceBasis _ _ e hs ht, fun r => ?_⟩
    rw [IsAlgClosed.equivOfTranscendenceBasis, IsScalarTower.algebraMap_apply R
      (Algebra.adjoin R (Set.range ((↑) : s → K))) K, IsAlgClosure.equivOfEquiv_algebraMap]
    simp
  exact @key ℂ ℂ _ _ _ _ i.toAlgebra j.toAlgebra
    (mk_complex ▸ aleph0_lt_continuum) rfl

/-- Two primitive roots of unity of one order are exchanged by an automorphism of `ℂ`. -/
theorem exists_ringEquiv_apply_eq_of_isPrimitiveRoot {n : ℕ} (hn : 0 < n) {x y : ℂ}
    (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) : ∃ σ : ℂ ≃+* ℂ, σ x = y := by
  have := Fact.mk (cyclotomic.irreducible_rat hn)
  have : Countable ℚ[X] :=
    Cardinal.mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (by simp))
  have : Countable (AdjoinRoot (cyclotomic n ℚ)) := AdjoinRoot.mk_surjective.countable
  have root : ∀ {z : ℂ}, IsPrimitiveRoot z n →
      eval₂ (algebraMap ℚ ℂ) z (cyclotomic n ℚ) = 0 := fun {z} hz => by
    rw [eval₂_eq_eval_map, map_cyclotomic]
    exact hz.isRoot_cyclotomic hn
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_comp_eq
    (AdjoinRoot.lift (algebraMap ℚ ℂ) x (root hx)) (AdjoinRoot.lift (algebraMap ℚ ℂ) y (root hy))
  exact ⟨σ, by simpa using hσ (AdjoinRoot.root _)⟩

end Canon

end
