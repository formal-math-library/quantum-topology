import Canon.StandardForms.CompactQuantumGroup

/-!
# The two iterates of the comultiplication of a compact quantum group

`(Δ ⊗ id)`, followed by the re-bracketing of `(A ⊗ A) ⊗ A`, is a `*`-homomorphism with values
`(id ⊗ inl) (Δ a) (1 ⊗ (1 ⊗ b))` on elementary tensors, and it agrees with `id ⊗ Δ` after `Δ`.

## Main results

* `exists_comulTensorId`: this homomorphism.
-/

noncomputable section

open CStarMinTensor

universe u

namespace StandardForms.CompactQuantumGroup

variable {A B C : Type u} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- Re-bracketing `d ⊗ c` places `d` in the first two legs and `c` in the third. -/
theorem assoc_tmul_eq_mapRight_inl_mul (d : CStarMinTensor A B) (c : C) :
    assoc A B C (tmul d c) = mapRight A (inl B C) d * tmul 1 (tmul 1 c) := by
  have h : (assocHom A B C).comp (inl (CStarMinTensor A B) C) = mapRight A (inl B C) :=
    starAlgHom_ext_tmul fun a b => by simp [inl_apply, assocHom_tmul, mapRight_tmul]
  have hd : assocHom A B C (tmul d 1) = mapRight A (inl B C) d := DFunLike.congr_fun h d
  change assocHom A B C (tmul d c) = _
  rw [← mul_one d, ← one_mul c, ← tmul_mul_tmul, map_mul, hd, mul_one, one_mul, ← tmul_one_one,
    assocHom_tmul]

variable {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- A compact quantum group has a homomorphism with the values of `Δ ⊗ id` on elementary tensors
that agrees with `id ⊗ Δ` on the range of `Δ`. -/
theorem IsCompactQuantumGroup.exists_comulTensorId (hΔ : IsCompactQuantumGroup Δ) :
    ∃ Γ : CStarMinTensor A A →⋆ₐ[ℂ] CStarMinTensor A (CStarMinTensor A A),
      (∀ a b, Γ (tmul a b) = mapRight A (inl A A) (Δ a) * tmul 1 (tmul 1 b)) ∧
        ∀ a, Γ (Δ a) = mapRight A Δ (Δ a) :=
  ⟨(assocHom A A A).comp (mapLeft Δ A),
    fun a b => by
      rw [StarAlgHom.comp_apply, mapLeft_tmul]
      exact assoc_tmul_eq_mapRight_inl_mul (Δ a) b,
    hΔ.coassoc⟩

end StandardForms.CompactQuantumGroup

end
