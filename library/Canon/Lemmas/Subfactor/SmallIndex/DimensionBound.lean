import Canon.LambdaLattice.Dual
import Canon.LambdaLattice.TemperleyLiebJones
import Canon.Lemmas.LambdaLattice.CommutingSquares
import Canon.Lemmas.TemperleyLieb.Presentation
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Dimensions of the algebras of a λ-lattice

In a Temperley–Lieb–Jones λ-lattice of commuting squares `A i j` has dimension at most the
Catalan number of `j - i`, so a lattice with one larger algebra is not Temperley–Lieb–Jones. The dimensions of `A i j` are invariants of isomorphism and, since
`dim A i j = dim A (i + 1) (j + 1)`, of duality.

## Main results

* `CommutingSquareLattice.IsTemperleyLiebJones.finrank_alg_zero_le`
* `CommutingSquareLattice.Isomorphic.finrank_alg_eq`
* `CommutingSquareLattice.IsDual.finrank_alg_eq`
-/

open Module

universe u v w

namespace CommutingSquareLattice

variable {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {𝔅 : Type v} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  (L : CommutingSquareLattice 𝔄)

/-- The multiples `d • e (i + 1)` of the Jones projections of a λ-lattice of commuting squares of
modulus `d` satisfy the Temperley–Lieb relations with loop value `d`. -/
theorem relations_smul_e (N : ℕ) :
    TemperleyLiebB.JonesForm.Relations (L.modulus : ℂ)
      (fun i => (L.modulus : ℂ) • L.e (i + 1)) N where
  sq i _ := by
    rw [smul_mul_smul_comm, (L.e_isStarProjection (i + 1) (by omega)).isIdempotentElem.eq,
      smul_smul]
  braid i j _ _ hij := by
    have key : (L.modulus : ℂ) * (L.modulus : ℂ) * (L.modulus : ℂ) * ((L.modulus : ℂ)⁻¹ ^ 2) =
        (L.modulus : ℂ) := by
      field_simp [Complex.ofReal_ne_zero.2 L.modulus_pos.ne']
    rcases hij with rfl | rfl
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, L.e_mul_e_succ_mul_e (i + 1) (by omega),
        smul_smul, key]
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, L.e_succ_mul_e_mul_e_succ (j + 1) (by omega),
        smul_smul, key]
  comm i j _ hij := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, L.e_mul_comm (i + 1) (j + 1) (by omega) (by omega)]

/-- **The Catalan bound**: in a Temperley–Lieb–Jones λ-lattice `A 0 k` is spanned by the Jones
normal forms, so its dimension is at most the Catalan number of `k`. -/
theorem IsTemperleyLiebJones.finrank_alg_zero_le {L : CommutingSquareLattice 𝔄}
    (h : L.IsTemperleyLiebJones) (k : ℕ) : finrank ℂ (L.alg 0 k) ≤ catalan k := by
  classical
  rcases k with _ | k
  · have := L.nontrivial
    rw [L.alg_eq_bot 0 0 le_rfl, catalan_zero]
    exact (Subalgebra.finrank_bot (F := ℂ) (E := 𝔄)).le
  set a : ℕ → 𝔄 := fun i => (L.modulus : ℂ) • L.e (i + 1) with ha
  have hd : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  have h1 : (L.alg 0 (k + 1)).toSubalgebra ≤ Algebra.adjoin ℂ {x | ∃ i < k, x = a i} := by
    have key : ∀ j, 0 < j → j < k + 1 → L.e j ∈ Algebra.adjoin ℂ {x | ∃ i < k, x = a i} := by
      intro j hj hjk
      have h2 : L.e j = (L.modulus : ℂ)⁻¹ • a (j - 1) := by
        rw [ha]
        simp only
        rw [smul_smul, inv_mul_cancel₀ hd, one_smul, Nat.sub_add_cancel hj]
      rw [h2]
      exact Subalgebra.smul_mem _
        (Algebra.subset_adjoin (s := {x | ∃ i < k, x = a i}) ⟨j - 1, by omega, rfl⟩) _
    rw [h 0 (k + 1), StarAlgebra.adjoin_toSubalgebra]
    refine Algebra.adjoin_le ?_
    rintro x (⟨j, hj, hjk, rfl⟩ | ⟨j, hj, hjk, hxj⟩)
    · exact key j hj hjk
    · rw [show x = L.e j by
        rw [← star_star x, hxj, (L.e_isStarProjection j hj).isSelfAdjoint.star_eq]]
      exact key j hj hjk
  have h2 : (L.alg 0 (k + 1)).toSubalgebra.toSubmodule ≤
      TemperleyLiebB.JonesForm.spanWords ℂ a k :=
    fun x hx => (L.relations_smul_e k).adjoin_le_spanWords (h1 hx)
  have hset : {x | x ∈ TemperleyLiebB.JonesForm.words a k k} =
      ((TemperleyLiebB.JonesForm.words a k k).toFinset : Set 𝔄) := by
    ext x
    simp
  have hfin : FiniteDimensional ℂ (TemperleyLiebB.JonesForm.spanWords ℂ a k) := by
    unfold TemperleyLiebB.JonesForm.spanWords
    rw [hset]
    exact FiniteDimensional.span_finset ℂ _
  have h3 : finrank ℂ (TemperleyLiebB.JonesForm.spanWords ℂ a k) ≤ catalan (k + 1) := by
    unfold TemperleyLiebB.JonesForm.spanWords
    rw [hset]
    refine (finrank_span_finset_le_card _).trans ?_
    rw [← TemperleyLiebB.JonesForm.length_words_self a k]
    exact List.toFinset_card_le _
  exact (Submodule.finrank_mono h2).trans h3

/-- A λ-lattice of commuting squares with an algebra `A 0 k` larger than the Catalan number of
`k` is not Temperley–Lieb–Jones. -/
theorem not_isTemperleyLiebJones_of_catalan_lt {k : ℕ} (hk : catalan k < finrank ℂ (L.alg 0 k)) :
    ¬ L.IsTemperleyLiebJones :=
  fun h => hk.not_ge (h.finrank_alg_zero_le k)

/-- Isomorphic λ-lattices of commuting squares have algebras of equal dimensions. -/
theorem Isomorphic.finrank_alg_eq {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}
    (h : L.Isomorphic L') (i j : ℕ) : finrank ℂ (L.alg i j) = finrank ℂ (L'.alg i j) := by
  obtain ⟨φ, hφ, -⟩ := h
  have e : (L.alg i j).toSubalgebra.toSubmodule.map (φ.toAlgEquiv.toLinearEquiv : 𝔄 →ₗ[ℂ] 𝔅) =
      (L'.alg i j).toSubalgebra.toSubmodule := by
    ext y
    refine ⟨?_, fun hy => ⟨φ.symm y, (hφ i j _).2 (by rw [φ.apply_symm_apply]; exact hy),
      φ.apply_symm_apply y⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact (hφ i j x).1 hx
  exact (LinearEquiv.finrank_map_eq φ.toAlgEquiv.toLinearEquiv
    (L.alg i j).toSubalgebra.toSubmodule).symm.trans (by rw [e]; rfl)

/-- A dual λ-lattice has, one step up, algebras of the same dimensions; hence the dimension of
`A i j` is a duality invariant. -/
theorem IsDual.finrank_alg_eq {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}
    (h : L.IsDual L') {i j : ℕ} (hij : i ≤ j) :
    finrank ℂ (L'.alg i j) = finrank ℂ (L.alg i j) := by
  obtain ⟨ψ, hψ, hmem, hsurj, -⟩ := h
  have e : (L'.alg i j).toSubalgebra.toSubmodule.map ψ.toAlgHom.toLinearMap =
      (L.alg (i + 1) (j + 1)).toSubalgebra.toSubmodule := by
    ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hmem i j x).1 hx
    · obtain ⟨x, rfl⟩ := hsurj i j y hy
      exact ⟨x, (hmem i j x).2 hy, rfl⟩
  rw [L.finrank_alg_succ i j hij]
  exact (Submodule.equivMapOfInjective ψ.toAlgHom.toLinearMap hψ
    (L'.alg i j).toSubalgebra.toSubmodule).finrank_eq.trans (by rw [e]; rfl)

end CommutingSquareLattice
