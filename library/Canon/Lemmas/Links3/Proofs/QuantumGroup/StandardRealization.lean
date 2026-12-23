import Canon.Lemmas.QuantumGroup.RealizationStandard
import Canon.Published3.QuantumGroup.MinimalRealization

/-!
# The realization of an invertible Cartan matrix

An invertible Cartan matrix has a realization on the space `I → ℂ`, with the unit vectors as simple
coroots and the columns of the matrix as simple roots. It is the official minimal realization: the
corank is zero, so the basis of the official realization consists of the simple coroots alone.
-/

namespace Published3.Links.StandardRealization

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The rank of an invertible Cartan matrix is the number of indices. -/
theorem card_add_rank (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) :
    Fintype.card Empty + (C.cartan.map (Int.cast : ℤ → ℂ)).rank = Fintype.card I := by
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_empty, zero_add]

/-- The columns of an invertible Cartan matrix are linearly independent. -/
theorem linearIndependent_rootValues (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) :
    LinearIndependent ℂ (rootValues C (Empty.elim : Empty → Set I)) :=
  .of_comp (LinearMap.funLeft ℂ ℂ Sum.inl) (Matrix.linearIndependent_cols_of_det_ne_zero hdet)

/-- **The realization of an invertible Cartan matrix.** For every invertible Cartan matrix the
realization `QuantumGroup.Realization.ofDetNeZero` on `I → ℂ` is the official minimal realization,
whose space `I ⊕ ∅ → ℂ` is identified with `I → ℂ` by the bijection of `I ⊕ ∅` and `I`: the simple
coroots and the simple roots are the same. -/
theorem ofDetNeZero_agreement (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) :
    let R :=
      minimalRealization C Empty.elim (card_add_rank hdet) (linearIndependent_rootValues hdet)
    let e : (I → ℂ) ≃ₗ[ℂ] (I ⊕ Empty → ℂ) := .funCongrLeft ℂ ℂ (Equiv.sumEmpty I Empty)
    (∀ i, e ((Realization.ofDetNeZero C hdet).coroot i) = R.coroot i) ∧
      ∀ i x, R.root i (e x) = (Realization.ofDetNeZero C hdet).root i x := by
  refine ⟨fun i => funext ?_, fun i x => ?_⟩
  · rintro (j | j)
    · simp [minimalRealization, Pi.single_apply, LinearMap.funLeft]
    · exact j.elim
  · rw [Realization.ofDetNeZero_root_apply]
    simp [minimalRealization, Fintype.linearCombination_apply, rootValues, mul_comm]

end Published3.Links.StandardRealization
