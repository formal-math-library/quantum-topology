/-
The quantum torus of two punctured discs is the tensor square of that of one.
-/
import Canon.QuantumGroup.ClusterRealisation.UniversalRMatrix

/-!
# The tensor square of the quantum torus of a punctured disc

The quantum torus `DoubleTorus` of two disjoint punctured discs is the tensor product `D_n ⊗ D_n`,
and `flip` exchanges the two factors.

## Main results

* `QuantumGroup.ClusterRealisation.exists_tensorSquare_equiv`.
-/

open Cluster Skein TensorProduct

namespace QuantumGroup.ClusterRealisation

variable {n : ℕ} {k : Type*} [Field k] (v : kˣ)

/-- **The tensor square and its flip**: the quantum torus of two discs is the tensor product
`D_n ⊗ D_n` by the maps of the two factors, and there `flip` sends `x ⊗ y` to `y ⊗ x`. -/
theorem exists_tensorSquare_equiv :
    ∃ f : DiscTorus k v n ⊗[k] DiscTorus k v n ≃ₐ[k] DoubleTorus k v n,
      (∀ x y, f (x ⊗ₜ y) = firstFactor v x * secondFactor v y) ∧
        ∀ x y, flip v (f (x ⊗ₜ y)) = f (y ⊗ₜ x) := by
  have hform : ∀ a b : DiscVertex n ⊕ DiscVertex n → ℤ, quiverForm (doubleMatrix n) a b =
      quiverForm (discMatrix n) (a ∘ Sum.inl) (b ∘ Sum.inl) +
        quiverForm (discMatrix n) (a ∘ Sum.inr) (b ∘ Sum.inr) := fun a b => by
    rw [← form_doubleMatrix, Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr]
  let f := tensorEmbedding (n := n) v (AlgHom.id k _)
  have hf : ∀ x y, f (x ⊗ₜ y) = firstFactor v x * secondFactor v y :=
    Algebra.TensorProduct.lift_tmul _ _ _
  let g : DoubleTorus k v n →ₐ[k] DiscTorus k v n ⊗[k] DiscTorus k v n :=
    QuantumTorus.lift
      (fun a => QuantumTorus.e v _ (a ∘ Sum.inl) ⊗ₜ QuantumTorus.e v _ (a ∘ Sum.inr))
      (fun a b => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, QuantumTorus.e_mul_e, QuantumTorus.e_mul_e,
          smul_tmul_smul, ← Units.val_mul, ← zpow_add, ← hform]
        rfl)
      (congrArg₂ _ QuantumTorus.e_zero QuantumTorus.e_zero)
  have hg : ∀ a, g (QuantumTorus.e v _ a) =
      QuantumTorus.e v _ (a ∘ Sum.inl) ⊗ₜ QuantumTorus.e v _ (a ∘ Sum.inr) :=
    QuantumTorus.lift_e _ _ _
  have h1 : f.comp g = AlgHom.id k _ := QuantumTorus.algHom_ext fun a => by
    rw [AlgHom.comp_apply, hg, hf, firstFactor, secondFactor, QuantumTorus.map_e,
      QuantumTorus.map_e, QuantumTorus.e_mul_e, hform]
    have e : firstExponent n (a ∘ Sum.inl) + secondExponent n (a ∘ Sum.inr) = a := by
      ext (i | i) <;> simp [firstExponent, secondExponent]
    rw [e]
    simp [firstExponent, secondExponent]
  have h2 : g.comp f = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext (QuantumTorus.algHom_ext fun a => ?_)
      (QuantumTorus.algHom_ext fun a => ?_)
    · show g (f (_ ⊗ₜ 1)) = _ ⊗ₜ 1
      rw [hf, map_one, mul_one, firstFactor, QuantumTorus.map_e, hg, ← QuantumTorus.e_zero]
      rfl
    · show g (f (1 ⊗ₜ _)) = 1 ⊗ₜ _
      rw [hf, map_one, one_mul, secondFactor, QuantumTorus.map_e, hg, ← QuantumTorus.e_zero]
      rfl
  have h3 : (flip v).comp (firstFactor v) = secondFactor (n := n) v :=
    QuantumTorus.algHom_ext fun a => by
      rw [AlgHom.comp_apply, firstFactor, secondFactor, flip, QuantumTorus.map_e,
        QuantumTorus.map_e, QuantumTorus.map_e]
      congr 1
      ext (i | i) <;> rfl
  have h4 : (flip v).comp (secondFactor v) = firstFactor (n := n) v :=
    QuantumTorus.algHom_ext fun a => by
      rw [AlgHom.comp_apply, firstFactor, secondFactor, flip, QuantumTorus.map_e,
        QuantumTorus.map_e, QuantumTorus.map_e]
      congr 1
      ext (i | i) <;> rfl
  refine ⟨AlgEquiv.ofAlgHom f g h1 h2, hf, fun x y => (congrArg (flip v) (hf x y)).trans
    (Eq.trans ?_ (hf y x).symm)⟩
  rw [map_mul, show flip v (firstFactor v x) = _ from AlgHom.congr_fun h3 x,
    show flip v (secondFactor v y) = _ from AlgHom.congr_fun h4 y]
  exact (commute_firstFactor_secondFactor v y x).symm

end QuantumGroup.ClusterRealisation
