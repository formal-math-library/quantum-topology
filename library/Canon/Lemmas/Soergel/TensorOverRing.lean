import Canon.Soergel.Tensor

/-!
# The tensor product of bimodule complexes and Mathlib's tensor product

The tensor product of two complexes of graded bimodules is a quotient of a tensor product over the
ground ring.  Its module is Mathlib's tensor product over the polynomial ring
(`exists_tensor_equiv_tensorProduct`).
-/

open TensorProduct

namespace Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- Let the polynomial ring act on `M` from the right and on `N` from the left.  Then the module of
`M.tensor N` is Mathlib's tensor product of `M` and `N` over the polynomial ring, by the map that
sends the class of `m ⊗ m'` to `m ⊗ m'`. -/
theorem exists_tensor_equiv_tensorProduct (M N : BimoduleComplex k n)
    [Module (MvPolynomial (Fin n) k) M.carrier] [Module (MvPolynomial (Fin n) k) N.carrier]
    [IsScalarTower k (MvPolynomial (Fin n) k) M.carrier]
    [IsScalarTower k (MvPolynomial (Fin n) k) N.carrier]
    (hM : ∀ i m, (MvPolynomial.X i : MvPolynomial (Fin n) k) • m = M.xr i m)
    (hN : ∀ i m', (MvPolynomial.X i : MvPolynomial (Fin n) k) • m' = N.xl i m') :
    ∃ e : (M.tensor N).carrier ≃ₗ[k] M.carrier ⊗[MvPolynomial (Fin n) k] N.carrier,
      ∀ m m', e ((tensorKer M N).mkQ (m ⊗ₜ[k] m')) = m ⊗ₜ[MvPolynomial (Fin n) k] m' := by
  have hbal (f : MvPolynomial (Fin n) k) : ∀ m m',
      (tensorKer M N).mkQ ((f • m) ⊗ₜ[k] m') = (tensorKer M N).mkQ (m ⊗ₜ[k] (f • m')) := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      intro m m'
      rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, TensorProduct.smul_tmul]
    | add p q hp hq =>
      intro m m'
      rw [add_smul, add_smul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, hp,
        hq]
    | mul_X p i hp =>
      intro m m'
      rw [mul_smul, hp, hM, mul_comm, mul_smul, hN, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨i, m, p • m', rfl⟩
  let φ : M.carrier ⊗[k] N.carrier →ₗ[k] M.carrier ⊗[MvPolynomial (Fin n) k] N.carrier :=
    TensorProduct.mapOfCompatibleSMul (MvPolynomial (Fin n) k) k k M.carrier N.carrier
  have hφ (m : M.carrier) (m' : N.carrier) :
      φ (m ⊗ₜ[k] m') = m ⊗ₜ[MvPolynomial (Fin n) k] m' := rfl
  have hker : tensorKer M N ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, m, m', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hφ, hφ, ← hM, ← hN, TensorProduct.smul_tmul,
      sub_self]
  let ψ : M.carrier ⊗[MvPolynomial (Fin n) k] N.carrier →+ (M.tensor N).carrier :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
          (fun m' => ((tensorKer M N).mkQ (m ⊗ₜ[k] m') : (M.tensor N).carrier))
          fun a b => by rw [TensorProduct.tmul_add, map_add]; rfl)
        fun a b => by
          ext m'
          simp only [AddMonoidHom.add_apply, TensorProduct.add_tmul, map_add]
          rfl)
      fun r m m' => hbal r m m'
  refine ⟨LinearEquiv.ofBijective ((tensorKer M N).liftQ φ hker) ?_, fun m m' => rfl⟩
  have hψφ : ∀ t, ψ ((tensorKer M N).liftQ φ hker t) = t := by
    intro t
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (tensorKer M N) t
    induction u using TensorProduct.induction_on with
    | zero => exact map_zero ψ
    | tmul m m' => rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; rfl
  refine ⟨fun a b h => ?_, fun t => ?_⟩
  · rw [← hψφ a, ← hψφ b, h]
  · induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul m m' => exact ⟨(tensorKer M N).mkQ (m ⊗ₜ[k] m'), rfl⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ a b⟩

end Soergel.BimoduleComplex
