/-
The state sum of the model triangle cut into a biangle and a triangle: a left inverse, on the
stacks, of the map from Lê's presented algebra to the stated skein algebra.
-/
import Canon.Lemmas.QuantumTrace.TriangleModelStack
import Canon.Lemmas.Skein.BigonTriangleGauge
import Canon.Lemmas.Skein.BigonTriangleStackFill
import Canon.Lemmas.Skein.EdgeCoaction

/-!
# The state sum of the triangle

Lê's presented algebra of the ideal triangle maps to the stated skein algebra of the triangle by
sending the generators to the corner arcs.  This map is injective because it has a left inverse
on the products of a word in each of the two corner subalgebras at the corners `1` and `2`: the
state sum of Bonahon and Wong, in the form of Costantino and Lê, with values in the tensor
square of `O_{q²}(SL(2))`.

The model triangle is the strip without a point of its right edge.  The state sum is
`Ψ = swap ∘ (ε ∘ Θ ⊗ id ⊗ id) ∘ (Δ_D ⊗ id) ∘ Δ_U`, where `Δ_U` and `Δ_D` are the coactions of
`O_{q²}(SL(2))` at the upper and at the lower right edge, `Θ` fills the removed point and `ε` is
the counit of the biangle.  The product of a word at the corner `1` and a word at the corner `2`
is the class of a stack of upper arcs above lower arcs; the coactions relabel its states on the
two right edges, its filling is a family of parallel arcs of the biangle, and the counit keeps
the one term in which every arc has two equal states.

## Main results

* `QuantumGroup.OqSL2.exists_linearMap_apply_stack_eq_signWord_tmul`: the algebra of the state
  sum, for any module in the place of the stated skein module.
* `Skein.BigonTriangle.exists_linearMap_cornerTensor_of_counit`: the state sum of the model
  triangle is a left inverse on the stacks, given the counit of the biangle.
-/

open scoped Manifold ContDiff TensorProduct
open Set QuantumGroup

noncomputable section

namespace QuantumGroup

namespace OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- **The state sum on the stacks.**  Let `Δ_D`, `Δ_U` be linear maps from a module `M` to
`M ⊗ O_q(SL(2))` and `c` a linear form on `M`, and let `stack η_D μ_D η_U μ_U` be elements of
`M`, for states `η_D`, `μ_D` of `n` lower arcs and `η_U`, `μ_U` of `m` upper arcs, such that

* `Δ_U` and `Δ_D` send a stack to the sum over the states `s` of the stack with `μ_U`, `μ_D`
  replaced by `s`, tensor the word of `s` and `μ_U`, `μ_D`,
* `c` is `1` on a stack with `η_D = μ_D` and `η_U = μ_U`, and `0` on the other stacks.

Then there is a linear map from `M` to the tensor square of `O_q(SL(2))` that sends every stack
to the tensor product of the word of its upper arcs and the word of its lower arcs. -/
theorem exists_linearMap_apply_stack_eq_signWord_tmul {M : Type*} [AddCommGroup M] [Module R M]
    (c : M →ₗ[R] R) (ΔD ΔU : M →ₗ[R] M ⊗[R] OqSL2 R q)
    (stack : ∀ {n m : ℕ}, (Fin n → ℤˣ) → (Fin n → ℤˣ) → (Fin m → ℤˣ) → (Fin m → ℤˣ) → M)
    (hU : ∀ {n m : ℕ} (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ),
      ΔU (stack ηD μD ηU μU) = ∑ s : Fin m → ℤˣ, stack ηD μD ηU s ⊗ₜ[R] signWord s μU)
    (hD : ∀ {n m : ℕ} (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ),
      ΔD (stack ηD μD ηU μU) = ∑ s : Fin n → ℤˣ, stack ηD s ηU μU ⊗ₜ[R] signWord s μD)
    (hc : ∀ {n m : ℕ} (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ),
      c (stack ηD μD ηU μU) = if ηD = μD ∧ ηU = μU then 1 else 0) :
    ∃ Ψ : M →ₗ[R] OqSL2 R q ⊗[R] OqSL2 R q,
      ∀ {n m : ℕ} (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ),
        Ψ (stack ηD μD ηU μU) = signWord ηU μU ⊗ₜ[R] signWord ηD μD := by
  classical
  refine ⟨(TensorProduct.comm R (OqSL2 R q) (OqSL2 R q)).toLinearMap ∘ₗ
    TensorProduct.map ((TensorProduct.lid R (OqSL2 R q)).toLinearMap ∘ₗ
      TensorProduct.map c LinearMap.id) LinearMap.id ∘ₗ
    TensorProduct.map ΔD LinearMap.id ∘ₗ ΔU, fun {n m} ηD μD ηU μU => ?_⟩
  have hval : ((TensorProduct.comm R (OqSL2 R q) (OqSL2 R q)).toLinearMap ∘ₗ
      TensorProduct.map ((TensorProduct.lid R (OqSL2 R q)).toLinearMap ∘ₗ
        TensorProduct.map c LinearMap.id) LinearMap.id ∘ₗ
      TensorProduct.map ΔD LinearMap.id ∘ₗ ΔU) (stack ηD μD ηU μU) =
      ∑ s : Fin m → ℤˣ, ∑ s' : Fin n → ℤˣ, (if ηD = s' ∧ ηU = s then (1 : R) else 0) •
        ((signWord s μU : OqSL2 R q) ⊗ₜ[R] (signWord s' μD : OqSL2 R q)) := by
    simp only [LinearMap.comp_apply, hU, map_sum, TensorProduct.map_tmul, hD,
      TensorProduct.sum_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
      TensorProduct.comm_tmul, hc, TensorProduct.tmul_smul]
  rw [hval, Finset.sum_eq_single ηU, Finset.sum_eq_single ηD]
  · rw [if_pos ⟨rfl, rfl⟩, one_smul]
  · intro s' _ hs'
    rw [if_neg fun h => hs' h.1.symm, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    refine Finset.sum_eq_zero fun s' _ => ?_
    rw [if_neg fun h => hs h.2.symm, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end OqSL2

end QuantumGroup

namespace Skein

namespace BigonTriangle

variable (R : Type*) [CommRing R]

/-- **The state sum of the model triangle is a left inverse on the stacks.**  Let `ε` be a
linear form on the stated skein module of the biangle whose value on `n` parallel arcs is `1`
if every arc has two equal states and `0` otherwise, and let `ψ` be an algebra map from Lê's
presented algebra of the triangle to the stated skein algebra of the model triangle that sends
the generators to the corner arcs.  Then there is a linear map `Ψ` from the stated skein module
of the model triangle to the tensor square of `O_{q²}(SL(2))` that sends the image under `ψ` of
the product of the word with the signs `η`, `μ` in the subalgebra of the corner `1` and the word
with the signs `η'`, `μ'` in the subalgebra of the corner `2`, with the sides exchanged, to the
tensor product of the two words. -/
theorem exists_linearMap_cornerTensor_of_counit (r : Rˣ)
    (ε : StatedSkein Bigon.orientation R r →ₗ[R] R)
    (hε : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (Bigon.arcs R r η μ) = if η = μ then 1 else 0)
    (ψ : TriangleAlgebra R r →ₐ[R] StatedSkein orientation R r)
    (hψ : ∀ g, ψ (TriangleAlgebra.gen R r g) = cornerArc R r g) :
    ∃ Ψ : StatedSkein orientation R r →ₗ[R] OqSL2 R (r ^ 4) ⊗[R] OqSL2 R (r ^ 4),
      ∀ (n m : ℕ) (η μ : Fin n → ℤˣ) (η' μ' : Fin m → ℤˣ),
        Ψ (ψ (TriangleAlgebra.cornerAlgHom R r 1 (OqSL2.signWord η μ) *
          TriangleAlgebra.cornerAlgHomSwap R r 2 (OqSL2.signWord η' μ'))) =
        OqSL2.signWord η μ ⊗ₜ[R] OqSL2.signWord η' μ' := by
  obtain ⟨Θ, hΘ⟩ := exists_linearMap_fill R r
  obtain ⟨ΔD, hΔD⟩ := StatedSkein.exists_edgeCoaction orientation R r (C := lowerEdge)
    lowerEdge_boundaryComponent
  obtain ⟨ΔU, hΔU⟩ := StatedSkein.exists_edgeCoaction orientation R r (C := upperEdge)
    upperEdge_boundaryComponent
  obtain ⟨Ψ, hΨ⟩ := OqSL2.exists_linearMap_apply_stack_eq_signWord_tmul (ε ∘ₗ Θ) ΔD ΔU
    (fun ηD μD ηU μU => StatedSkein.mk orientation R r (stackTangle ηD μD ηU μU))
    (fun {n m} ηD μD ηU μU => hΔU (stackTangle ηD μD ηU μU) m μU
      (fun s => stackTangle ηD μD ηU s) fun s => isRelabelAt_upperEdge_stackTangle ηD μD ηU μU s)
    (fun {n m} ηD μD ηU μU => hΔD (stackTangle ηD μD ηU μU) n μD
      (fun s => stackTangle ηD s ηU μU) fun s => isRelabelAt_lowerEdge_stackTangle ηD μD s ηU μU)
    (fun {n m} ηD μD ηU μU => by
      obtain ⟨T', hfill, hiso⟩ := exists_isFill_stackTangle ηD μD ηU μU
      rw [LinearMap.comp_apply, hΘ _ T' (isSeparated_stackTangle ηD μD ηU μU) hfill,
        StatedSkein.mk_eq_of_isotopic (o := Bigon.orientation) (R := R) (r := r) hiso]
      have h := hε (n + m) (Fin.append ηD ηU) (Fin.append μD μU)
      rw [Bigon.arcs] at h
      rw [h]
      refine if_congr ⟨fun h => ⟨?_, ?_⟩, ?_⟩ rfl rfl
      · funext j
        simpa using congrFun h (Fin.castAdd m j)
      · funext i
        simpa using congrFun h (Fin.natAdd n i)
      · rintro ⟨rfl, rfl⟩
        rfl)
  refine ⟨Ψ, fun n m η μ η' μ' => ?_⟩
  rw [apply_cornerAlgHom_mul_eq_mk_stackTangle ψ hψ η' μ' η μ, hΨ]

end BigonTriangle

end Skein
