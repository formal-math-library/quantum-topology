/-
Tests for the conjugate of a Morita context between an algebra and its opposite: the actions on
the two conjugate bimodules, the two pairings, the conjugate of the conjugate, and the Morita
context of the transpose of rational `2 × 2` matrices (computed actions and pairing of its
conjugate, which differs from the context and is isomorphic to it through the transpose).
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Rat
import Canon.Lemmas.Morita.Involution
import Canon.Morita.Conjugate

namespace Morita.ConjugateSanity

open CategoryTheory Bicategory MulOpposite Matrix Bimodule

/-- The bimodules of the conjugate of a Morita context `(M, N, ε, η)` between `A` and `Aᵒᵖ` are
`M` and `N` with the two actions exchanged: `a ⋆ n ⋆ bᵒᵖ = b · n · aᵒᵖ` and
`aᵒᵖ ⋆ m ⋆ b = bᵒᵖ · m · a`. -/
theorem conj_lsmul_rsmul (k : Type) [CommRing k] (A : Alg2 k) (s : Context A A.op) (a b : A)
    (m : s.M.carrier) (n : s.N.carrier) :
    s.conj.N.str.lsmul a (s.conj.N.str.rsmul (op (Alg2.opEquiv A b)) n) =
        s.N.str.rsmul (op (Alg2.opEquiv A a)) (s.N.str.lsmul b n) ∧
      s.conj.M.str.lsmul (Alg2.opEquiv A a) (s.conj.M.str.rsmul (op b) m) =
        s.M.str.rsmul (op a) (s.M.str.lsmul (Alg2.opEquiv A b) m) :=
  ⟨rfl, rfl⟩

/-- The pairings of the conjugate of a Morita context `(M, N, ε, η)` between `A` and `Aᵒᵖ` are
those of the context with the two arguments exchanged, read in the other algebra:
`ε̄ (n ⊗ m) = η⁻¹ (m ⊗ n)` and `η̄⁻¹ (m ⊗ n) = ε (n ⊗ m)`. -/
theorem conj_pairings (k : Type) [CommRing k] (A : Alg2 k) (s : Context A A.op)
    (m : s.M.carrier) (n : s.N.carrier) :
    Alg2.opEquiv A (s.conj.counit.hom (tmul s.conj.N.str s.conj.M.str n m)) =
        s.unit.inv (tmul s.M.str s.N.str m n) ∧
      s.conj.unit.inv (tmul s.conj.M.str s.conj.N.str m n) =
        Alg2.opEquiv A (s.counit.hom (tmul s.N.str s.M.str n m)) :=
  ⟨(Alg2.opEquiv A).apply_symm_apply _, rfl⟩

/-- The conjugate of the conjugate of a Morita context has the pairings of the context. -/
theorem conj_conj_pairings (k : Type) [CommRing k] (A : Alg2 k) (s : Context A A.op)
    (m : s.M.carrier) (n : s.N.carrier) :
    s.conj.conj.counit.hom (tmul s.conj.conj.N.str s.conj.conj.M.str n m) =
        s.counit.hom (tmul s.N.str s.M.str n m) ∧
      s.conj.conj.unit.inv (tmul s.conj.conj.M.str s.conj.conj.N.str m n) =
        s.unit.inv (tmul s.M.str s.N.str m n) :=
  ⟨(Alg2.opEquiv A).symm_apply_apply _, (Alg2.opEquiv A).apply_symm_apply _⟩

/-- The Morita context between the rational `2 × 2` matrices and their opposite algebra given
by the transpose: both bimodules are the matrices, with `a · n · bᵒᵖ = a * n * bᵀ` on `N`. -/
def transpose :
    Context (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)).op :=
  Context.ofAlgEquiv (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (B := (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)).op) (transposeAlgEquiv (Fin 2) ℚ ℚ)

/-- In the conjugate of the Morita context of the transpose, the bimodule `N̄` has
`a ⋆ n ⋆ bᵒᵖ = b * n * aᵀ`, and the counit is `ε̄ (n ⊗ m) = (m * n)ᵀ`. -/
theorem transpose_conj_apply (a b n m : Matrix (Fin 2) (Fin 2) ℚ) :
    transpose.conj.N.str.lsmul a (transpose.conj.N.str.rsmul (op (op b)) n) = b * n * aᵀ ∧
      transpose.conj.counit.hom (tmul transpose.conj.N.str transpose.conj.M.str n m) =
        (m * n)ᵀ :=
  ⟨rfl, rfl⟩

/-- The conjugate of the Morita context of the transpose is not that context: the matrix unit
`E₁₂` acts on the unit matrix of `N̄` by `E₁₂ ⋆ 1 = E₂₁`, and on that of `N` by `E₁₂ · 1 = E₁₂`. -/
theorem transpose_conj_lsmul_ne :
    transpose.conj.N.str.lsmul !![0, 1; 0, 0] (1 : Matrix (Fin 2) (Fin 2) ℚ) ≠
      transpose.N.str.lsmul !![0, 1; 0, 0] (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  have h₁ : (1 : Matrix (Fin 2) (Fin 2) ℚ) * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ =
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * 1 := h
  have h₂ := congrFun (congrFun h₁ 0) 1
  simp at h₂

/-- The Morita context of the transpose is isomorphic to its conjugate: the transpose of
matrices, on both bimodules, is an isomorphism of Morita contexts. -/
theorem transpose_iso_conj : Nonempty (transpose ≅ transpose.conj) :=
  ⟨Context.ofInvolution (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (transposeAlgEquiv (Fin 2) ℚ ℚ) fun _ => rfl⟩

/-- For an involution `τ` of an algebra `A`, an isomorphism `τ : A ≃ Aᵒᵖ` of algebras with
`τ (τ a) = a`, the Morita context of `τ` is isomorphic to its conjugate by the map `x ↦ τ x` on
both bimodules. -/
theorem exists_iso_conj_of_involution (k : Type) [CommRing k] (A : Alg2 k)
    (τ : A.carrier ≃ₐ[k] A.op.carrier)
    (hτ : ∀ a : A.carrier, τ ((Alg2.opEquiv A).symm (τ a)) = Alg2.opEquiv A a) :
    ∃ e : Context.ofAlgEquiv τ ≅ (Context.ofAlgEquiv τ).conj,
      ∀ x : A.carrier, e.hom.f x = (Alg2.opEquiv A).symm (τ x) ∧
        e.hom.g x = (Alg2.opEquiv A).symm (τ x) :=
  ⟨Context.ofInvolution τ hτ, fun _ => ⟨rfl, rfl⟩⟩

end Morita.ConjugateSanity
