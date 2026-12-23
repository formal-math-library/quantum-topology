import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Canon.QuantumGroup.CompactMatrix.Isomorphism
import Mathlib.RingTheory.Flat.Basic

/-!
# Isomorphisms of compact matrix quantum groups on the generators

The comultiplication maps the coefficient algebra into its algebraic tensor square, which embeds
in the minimal tensor product.  Hence a `*`-isomorphism of coefficient algebras intertwines the
comultiplications as soon as it does so on the entries of the fundamental matrix, and isomorphy is
an equivalence relation.

## Main results

* `CompactMatrixQuantumGroup.IsIsomorphic.of_fund`: it suffices to intertwine on the generators.
* `CompactMatrixQuantumGroup.IsIsomorphic.refl`, `.symm`, `.trans`.
-/

noncomputable section

open CStarMinTensor
open scoped TensorProduct

universe u v w

namespace CompactMatrixQuantumGroup

variable {n m l : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{v} m}
  {K : CompactMatrixQuantumGroup.{w} l}

variable (G) in
/-- The algebraic tensor square of the coefficient algebra inside `A ⊗ A`. -/
def coefficientTensor :
    G.coefficientAlgebra ⊗[ℂ] G.coefficientAlgebra →ₐ[ℂ] CStarMinTensor G.carrier G.carrier :=
  (ofAlgTensor G.carrier G.carrier).toAlgHom.comp
    (Algebra.TensorProduct.map G.coefficientAlgebra.subtype.toAlgHom
      G.coefficientAlgebra.subtype.toAlgHom)

theorem coefficientTensor_tmul (x y : G.coefficientAlgebra) :
    G.coefficientTensor (x ⊗ₜ y) = tmul (x : G.carrier) (y : G.carrier) := rfl

theorem coefficientTensor_star (z : G.coefficientAlgebra ⊗[ℂ] G.coefficientAlgebra) :
    G.coefficientTensor (star z) = star (G.coefficientTensor z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.star_tmul, coefficientTensor_tmul, coefficientTensor_tmul, star_tmul]; rfl
  | add a b ha hb => rw [star_add, map_add, ha, hb, map_add, star_add]

theorem coefficientTensor_injective : Function.Injective G.coefficientTensor :=
  ofAlgTensor_injective.comp
    (TensorProduct.map_injective_of_flat_flat G.coefficientAlgebra.subtype.toAlgHom.toLinearMap
      G.coefficientAlgebra.subtype.toAlgHom.toLinearMap
      Subtype.val_injective Subtype.val_injective)

/-- The entry of the fundamental matrix in the coefficient algebra. -/
def fundCoefficient (G : CompactMatrixQuantumGroup.{u} n) (i j : Fin n) : G.coefficientAlgebra :=
  ⟨G.fund i j, StarAlgebra.subset_adjoin ℂ _ ⟨(i, j), rfl⟩⟩

/-- The square of a `*`-homomorphism of coefficient algebras respects the involution. -/
theorem map_star_tensor (φ : G.coefficientAlgebra →⋆ₐ[ℂ] H.coefficientAlgebra)
    (z : G.coefficientAlgebra ⊗[ℂ] G.coefficientAlgebra) :
    Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom (star z) =
      star (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.star_tmul, map_star]
  | add a b ha hb => rw [star_add, map_add, ha, hb, map_add, star_add]

/-- A `*`-homomorphism of coefficient algebras that intertwines on the generators intertwines. -/
theorem exists_coefficientTensor_eq (φ : G.coefficientAlgebra →⋆ₐ[ℂ] H.coefficientAlgebra)
    (hφ : ∀ i j, H.comul (φ (fundCoefficient G i j)) =
      ∑ k, tmul (φ (fundCoefficient G i k) : H.carrier) (φ (fundCoefficient G k j) : H.carrier))
    (a : G.coefficientAlgebra) :
    ∃ x : G.coefficientAlgebra ⊗[ℂ] G.coefficientAlgebra, G.coefficientTensor x = G.comul a ∧
      H.coefficientTensor (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom x) = H.comul (φ a) := by
  obtain ⟨a, ha⟩ := a
  refine StarAlgebra.adjoin_induction (R := ℂ) (p := fun y hy =>
    ∃ x : G.coefficientAlgebra ⊗[ℂ] G.coefficientAlgebra, G.coefficientTensor x = G.comul y ∧
      H.coefficientTensor (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom x) =
        H.comul (φ ⟨y, hy⟩)) ?_ ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨∑ k, fundCoefficient G i k ⊗ₜ fundCoefficient G k j, ?_, ?_⟩
    · simp only [map_sum, coefficientTensor_tmul]
      exact (G.comul_fund i j).symm
    · simp only [map_sum, Algebra.TensorProduct.map_tmul, coefficientTensor_tmul]
      exact (hφ i j).symm
  · intro r
    refine ⟨algebraMap ℂ _ r,
      (G.coefficientTensor.commutes r).trans (AlgHomClass.commutes G.comul r).symm, ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes]
    exact ((congrArg (fun b : H.coefficientAlgebra => H.comul (b : H.carrier))
      (AlgHomClass.commutes φ r)).trans (AlgHomClass.commutes H.comul r)).symm
  · rintro y z hy hz ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
    refine ⟨p + q, by rw [map_add, hp, hq, map_add], ?_⟩
    rw [map_add, map_add, hp', hq', ← map_add]
    exact congrArg H.comul (congrArg Subtype.val (map_add φ ⟨y, hy⟩ ⟨z, hz⟩)).symm
  · rintro y z hy hz ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
    refine ⟨p * q, by rw [map_mul, hp, hq, map_mul], ?_⟩
    rw [map_mul, map_mul, hp', hq', ← map_mul]
    exact congrArg H.comul (congrArg Subtype.val (map_mul φ ⟨y, hy⟩ ⟨z, hz⟩)).symm
  · rintro y hy ⟨p, hp, hp'⟩
    refine ⟨star p, by rw [coefficientTensor_star, hp, map_star], ?_⟩
    rw [map_star_tensor, coefficientTensor_star, hp', ← map_star]
    exact congrArg H.comul (congrArg Subtype.val (map_star φ ⟨y, hy⟩)).symm

/-- It suffices to intertwine the comultiplications on the entries of the fundamental matrix. -/
theorem IsIsomorphic.of_fund (φ : G.coefficientAlgebra ≃⋆ₐ[ℂ] H.coefficientAlgebra)
    (hφ : ∀ i j, H.comul (φ (fundCoefficient G i j)) =
      ∑ k, tmul (φ (fundCoefficient G i k) : H.carrier) (φ (fundCoefficient G k j) : H.carrier)) :
    IsIsomorphic G H := by
  refine ⟨φ, fun a k b c h => ?_⟩
  obtain ⟨x, hx, hx'⟩ := exists_coefficientTensor_eq φ.toStarAlgHom hφ a
  have : x = ∑ i, b i ⊗ₜ c i := coefficientTensor_injective (by
    simp only [hx, map_sum, coefficientTensor_tmul, h])
  rw [this] at hx'
  simp only [map_sum, Algebra.TensorProduct.map_tmul, coefficientTensor_tmul] at hx'
  exact hx'.symm

/-- The comultiplication maps the coefficient algebra into its tensor square. -/
theorem exists_comul_eq_sum (a : G.coefficientAlgebra) :
    ∃ (k : ℕ) (b c : Fin k → G.coefficientAlgebra),
      G.comul a = ∑ i, tmul (b i : G.carrier) (c i : G.carrier) := by
  obtain ⟨x, hx, -⟩ := exists_coefficientTensor_eq (StarAlgHom.id ℂ G.coefficientAlgebra)
    (fun i j => G.comul_fund i j) a
  obtain ⟨k, b, c, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  exact ⟨k, b, c, by simp only [← hx, map_sum, coefficientTensor_tmul]⟩

variable (G) in
/-- Every quantum group is isomorphic to itself. -/
theorem IsIsomorphic.refl : IsIsomorphic G G :=
  of_fund (StarAlgEquiv.refl ℂ G.coefficientAlgebra) fun i j => G.comul_fund i j

/-- The inverse of an isomorphism intertwines the comultiplications. -/
theorem comul_symm {φ : G.coefficientAlgebra ≃⋆ₐ[ℂ] H.coefficientAlgebra}
    (hφ : ∀ (a : G.coefficientAlgebra) (k : ℕ) (b c : Fin k → G.coefficientAlgebra),
      G.comul a = ∑ i, tmul (b i : G.carrier) (c i : G.carrier) →
        H.comul (φ a) = ∑ i, tmul (φ (b i) : H.carrier) (φ (c i) : H.carrier))
    (a : H.coefficientAlgebra) (k : ℕ) (b c : Fin k → H.coefficientAlgebra)
    (hab : H.comul a = ∑ i, tmul (b i : H.carrier) (c i : H.carrier)) :
    G.comul (φ.symm a) = ∑ i, tmul (φ.symm (b i) : G.carrier) (φ.symm (c i) : G.carrier) := by
  obtain ⟨l, p, q, hpq⟩ := exists_comul_eq_sum (φ.symm a)
  have h' := hφ _ l p q hpq
  rw [φ.apply_symm_apply, hab] at h'
  have hx : (∑ i, b i ⊗ₜ[ℂ] c i) = ∑ i, φ (p i) ⊗ₜ[ℂ] φ (q i) :=
    coefficientTensor_injective (by simpa only [map_sum, coefficientTensor_tmul] using h')
  let ψ := φ.symm.toStarAlgHom.toAlgHom
  have hy := congrArg (fun z => G.coefficientTensor (Algebra.TensorProduct.map ψ ψ z)) hx
  simp only [map_sum, Algebra.TensorProduct.map_tmul, coefficientTensor_tmul] at hy
  rw [hpq]
  simpa [ψ] using hy.symm

/-- Isomorphy is symmetric. -/
theorem IsIsomorphic.symm (h : IsIsomorphic G H) : IsIsomorphic H G := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.symm, comul_symm hφ⟩

/-- Isomorphy is transitive. -/
theorem IsIsomorphic.trans (h : IsIsomorphic G H) (h' : IsIsomorphic H K) : IsIsomorphic G K := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.trans ψ, fun a k b c hab => hψ _ k _ _ (hφ a k b c hab)⟩

end CompactMatrixQuantumGroup
