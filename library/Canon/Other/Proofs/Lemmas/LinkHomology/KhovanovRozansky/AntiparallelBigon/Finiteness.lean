import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Arcs
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Marking

/-!
# Finiteness of the factorizations of an antiparallel bigon

The resolutions in normal variables and the two pairs of arcs have finite-dimensional cohomology.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

open MatrixFactorization

variable (ρ : Bool) (n : ℕ)

/-- A resolution in normal variables has finite-dimensional cohomology, as the marked one has. -/
lemma state_hasFiniteCohomology (s : Finset (Fin 2)) : (state ρ n s).HasFiniteCohomology := by
  refine hasFiniteCohomology_koszul n fun i => ?_
  have h := Ideal.mem_map_of_mem
    (rename (markEquiv ρ) : MvPolynomial (marking ρ).InternalMark ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ)
    ((marking ρ).X_pow_mem_entryIdeal n s ((markEquiv ρ).symm i))
  rw [map_pow, rename_X, Equiv.apply_symm_apply] at h
  unfold Marking.entryIdeal at h
  rw [Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨_, ⟨r, rfl⟩ | ⟨r, rfl⟩, rfl⟩
  · exact Or.inl ⟨rows ρ r, by simp [first_rows, MvPolynomial.map_rename]⟩
  · exact Or.inr ⟨rows ρ r, by simp [second_rows, MvPolynomial.map_rename]⟩

/-- Two arcs have finite-dimensional cohomology, there being no internal variable. -/
lemma arcs_hasFiniteCohomology (apart : Bool) : (arcs ρ n apart).HasFiniteCohomology :=
  hasFiniteCohomology_koszul n fun i => i.elim

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
