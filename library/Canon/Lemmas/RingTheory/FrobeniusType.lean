import Canon.RingTheory.HopfAlgebra.Kaplansky
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Algebras of Frobenius type and matrices

The definition asks for a condition on simple modules in one universe. In terms of matrices it
reads: if `n × n` matrices represent `A` without a common invariant subspace, then `n` divides the
dimension of `A`.

## Main result

* `Algebra.isOfFrobeniusType_iff_forall_matrix`
-/

universe u v

open Matrix Module

namespace Algebra

variable (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- **Frobenius type in terms of matrices**: the degree of each irreducible representation by
matrices divides the dimension of the algebra. -/
theorem isOfFrobeniusType_iff_forall_matrix : IsOfFrobeniusType k A ↔
    ∀ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k), 0 < n →
      (∀ W : Submodule k (Fin n → k), (∀ a, ∀ w ∈ W, ρ a *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤) →
      n ∣ finrank k A := by
  constructor
  · intro h n ρ hn hρ
    let _ : Module A (Fin n → k) :=
      Module.compHom _ (((toLinAlgEquiv' : Matrix (Fin n) (Fin n) k ≃ₐ[k] _).toAlgHom.comp ρ :
        A →ₐ[k] End k (Fin n → k)) : A →+* End k (Fin n → k))
    have hs : ∀ (a : A) (w : Fin n → k), a • w = ρ a *ᵥ w := fun _ _ => rfl
    have _ : IsScalarTower k A (Fin n → k) :=
      ⟨fun c a w => by rw [hs, hs, map_smul, smul_mulVec]⟩
    have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hV : IsSimpleModule A (Fin n → k) := (isSimpleModule_iff A _).2
      { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
        eq_bot_or_eq_top := fun W => by
          simpa using hρ (W.restrictScalars k) fun a w hw => W.smul_mem a hw }
    obtain ⟨w, hw⟩ := exists_ne (0 : Fin n → k)
    let e := (LinearMap.toSpanSingleton A _ w).quotKerEquivOfSurjective
      (IsSimpleModule.toSpanSingleton_surjective A hw)
    simpa [(e.restrictScalars k).finrank_eq] using h _ (IsSimpleModule.congr e)
  · intro h V _ _ _ _ hV
    have := hV.nontrivial
    have : FiniteDimensional k V := Module.Finite.trans A V
    let b := finBasis k V
    refine h _ ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (lsmul k k V)) finrank_pos
      fun W hW => ?_
    let W' : Submodule A V :=
      { __ := W.comap b.equivFun.toLinearMap
        smul_mem' := fun a x hx => by
          have h1 : LinearMap.toMatrixAlgEquiv b (lsmul k k V a) *ᵥ b.repr x = b.repr (a • x) :=
            LinearMap.toMatrix_mulVec_repr b b _ x
          simpa [← h1] using hW a _ hx }
    have hW' : (W'.restrictScalars k).map b.equivFun.toLinearMap = W :=
      Submodule.map_comap_eq_of_surjective b.equivFun.surjective W
    exact (eq_bot_or_eq_top W').imp (fun h0 => by simpa [h0] using hW'.symm)
      fun h0 => by simpa [h0, LinearEquiv.range] using hW'.symm

end Algebra
