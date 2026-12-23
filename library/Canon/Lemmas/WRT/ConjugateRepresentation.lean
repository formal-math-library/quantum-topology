/-
A representation of an algebra with two eigenvectors of one element for different eigenvalues
has a conjugate which differs from it on that element.
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A conjugate of a representation which differs from it

Let `ρ` be a homomorphism of algebras from an algebra `K` over a field `k` to the endomorphisms
of a vector space `V`.  If an element `m` of `K` has two non-zero eigenvectors for different
eigenvalues, conjugating `ρ` by a transvection which moves the first eigenvector in the
direction of the second gives a homomorphism of algebras whose value at `m` is another operator.

* `WRT.exists_algHom_apply_ne`: the existence of such a homomorphism.
-/

namespace WRT

/-- Let `ρ` be a homomorphism of algebras from `K` to the endomorphisms of a vector space `V`
over a field, and let `v₀` and `v₁` be non-zero eigenvectors of the operator `ρ m` for two
different eigenvalues `c₀` and `c₁`.  Then some homomorphism of algebras from `K` to the
endomorphisms of `V` takes another value at `m`: the conjugate of `ρ` by the transvection
`x ↦ x + f(x) v₁`, for a linear form `f` which vanishes on `v₁` and not on `v₀`. -/
theorem exists_algHom_apply_ne {k K V : Type*} [Field k] [Ring K] [Algebra k K]
    [AddCommGroup V] [Module k V] (ρ : K →ₐ[k] Module.End k V) (m : K) {v₀ v₁ : V} {c₀ c₁ : k}
    (h₀ : ρ m v₀ = c₀ • v₀) (h₁ : ρ m v₁ = c₁ • v₁) (hne : c₀ ≠ c₁) (hv₀ : v₀ ≠ 0)
    (hv₁ : v₁ ≠ 0) : ∃ ρ' : K →ₐ[k] Module.End k V, ρ' m ≠ ρ m := by
  -- a linear form which vanishes on `v₁` and not on `v₀`
  have hnot : v₀ ∉ Submodule.span k {v₁} := by
    intro hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hmem
    rw [map_smul, h₁, smul_smul, smul_smul, mul_comm c c₁, ← sub_eq_zero, ← sub_smul, ← sub_mul,
      mul_smul] at h₀
    rcases smul_eq_zero.1 h₀ with h | h
    · exact hne (sub_eq_zero.1 h).symm
    · exact hv₀ h
  obtain ⟨f, hf₀, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hf₁ : f v₁ = 0 := (Submodule.eq_bot_iff _).1 hf (f v₁)
    ⟨v₁, Submodule.mem_span_singleton_self v₁, rfl⟩
  -- the transvection `x ↦ x + f(x) v₁` and its inverse
  have hNN : (f.smulRight v₁) ∘ₗ (f.smulRight v₁) = 0 := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply, map_smul,
      hf₁, smul_zero, zero_smul, LinearMap.zero_apply]
  let e : V ≃ₗ[k] V :=
    LinearEquiv.ofLinearMap (LinearMap.id + f.smulRight v₁) (LinearMap.id - f.smulRight v₁)
      (by rw [LinearMap.add_comp, LinearMap.comp_sub, LinearMap.comp_sub, LinearMap.id_comp,
        LinearMap.comp_id, LinearMap.id_comp, hNN, sub_zero, sub_add_cancel])
      (by rw [LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_add, LinearMap.id_comp,
        LinearMap.comp_id, LinearMap.id_comp, hNN, add_zero, add_sub_cancel_right])
  have he : ∀ x, e x = x + f x • v₁ := fun x => rfl
  refine ⟨((e.conjAlgEquiv k : Module.End k V ≃ₐ[k] Module.End k V) : _ →ₐ[k] _).comp ρ,
    fun h => ?_⟩
  have h2 : e (ρ m (e.symm (e v₀))) = ρ m (e v₀) := LinearMap.congr_fun h (e v₀)
  rw [LinearEquiv.symm_apply_apply, he v₀, map_add, map_smul, h₀, h₁, he, map_smul, smul_eq_mul,
    add_right_inj, smul_smul, ← sub_eq_zero, ← sub_smul] at h2
  rcases smul_eq_zero.1 h2 with h3 | h3
  · have h4 : (c₀ - c₁) * f v₀ = 0 := by
      rw [← h3]
      ring
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact hne (sub_eq_zero.1 h5)
    · exact hf₀ h5
  · exact hv₁ h3

end WRT
