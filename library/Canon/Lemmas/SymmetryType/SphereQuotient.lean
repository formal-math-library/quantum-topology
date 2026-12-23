import Canon.AlgebraicTopology.StableHomotopy.SphereFamily
import Canon.Lemmas.SymmetryType.ExtendedGroup

/-!
# The extended symmetry groups of a stabilization and spheres

For a stabilization `(H_m, ρ_m, i_m)` of a symmetry type with extended symmetry groups `Ĥ_m`, the
quotient `Ĥ_{m+1} / î_m Ĥ_m` is the unit sphere of `ℝ^{m+1}`: the rotation part of `ρ̂_{m+1}` is
transitive on rays, by a Householder reflection, and the elements that fix the first basis vector
are those of the image of `î_m`, by the pullback property of a stabilization.
-/

open Matrix

namespace SymmetryType

namespace Stabilization

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization) (k : ℕ)

/-- The quotient `Ĥ_{m+1} / î_m Ĥ_m` of extended symmetry groups is the unit sphere of
`ℝ^{m+1}`, for `m = n + k`: the rotation part of `ρ̂_{m+1}` restricts along `î_m` to
`diag(1, ρ̂_m)`, it is transitive on rays, the elements that fix the first basis vector are
those of the image of `î_m`, and `î_m` is injective. -/
theorem isSphereQuotient_extendedIncl :
    StiefelThom.IsSphereQuotient (T.extendedIncl k)
      ((MonoidHom.snd ℤˣ (orthogonalGroup (Fin (n + k)) ℝ)).comp (T.extendedHom k))
      ((MonoidHom.snd ℤˣ (orthogonalGroup (Fin (n + k + 1)) ℝ)).comp (T.extendedHom (k + 1))) :=
  ⟨fun _ => rfl, T.exists_extendedHom_snd_mulVec k, T.mem_range_extendedIncl k,
    T.extendedIncl_injective k⟩

/-- The sign `Ĥ_{m+1} → {±1}` is onto, for `m = n + k`: `Ĥ_{m+1}` is an extension of `H_{m+1}` by
`{±1}`. -/
theorem surjective_sign_extendedHom_succ :
    Function.Surjective fun g : T.extendedGroup (k + 1) => (T.extendedHom (k + 1) g).1 := by
  intro ε
  let d : Fin (n + (k + 1)) → ℝ := Function.update 1 ⟨0, by omega⟩ ((ε : ℤ) : ℝ)
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  have hd : ∀ j, d j * d j = 1 := fun j => by
    rcases eq_or_ne j ⟨0, by omega⟩ with rfl | h
    · simpa [d] using hε
    · rw [show d j = 1 from Function.update_of_ne h _ _, mul_one]
  have hA : diagonal d ∈ orthogonalGroup (Fin (n + (k + 1))) ℝ := by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
    exact (congrArg diagonal (funext hd)).trans diagonal_one
  have hdet : (diagonal d).det = ((ε : ℤ) : ℝ) := by
    rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp
  obtain ⟨γ, hγ⟩ := T.exists_extendedHom_eq (k + 1) ε ⟨diagonal d, hA⟩ hdet.symm
  exact ⟨γ, by simp only [hγ]⟩

end Stabilization

end SymmetryType
