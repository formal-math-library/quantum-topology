import Canon.Lemmas.WRT.LarsenWang.Seed
import Canon.Lemmas.WRT.LarsenWang.Split
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The seed in a set of unitary matrices

An embedding of `M₂ × ∏ M_L` in the matrices of size `n` carries the traceless matrices of the
first factor, found in the Lie algebra of the preimage of a closed set `H`, to a seed of the
Lie algebra of `H`.

## Main results

* `WRT.LarsenWang.isSeed_span_lieSet`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix JonesRep
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] {L : ι → ℕ}

/-- An algebra map of a product of matrix algebras carries the complex span of the Lie algebra of
the preimage of a set into that of the set. -/
lemma map_mem_span_lieSet {H : Set (Matrix n n ℂ)}
    (Φ : (Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)) →⋆ₐ[ℂ] Matrix n n ℂ)
    {X : Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)}
    (hX : X ∈ Submodule.span ℂ (lieSet (Φ ⁻¹' H))) : Φ X ∈ Submodule.span ℂ (lieSet H) := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    refine Submodule.subset_span fun t => ?_
    let +nondep : NormedAlgebra ℚ
        (Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)) :=
      .restrictScalars ℚ ℝ _
    have h : Φ (NormedSpace.exp (t • x)) ∈ H := hx t
    rwa [NormedSpace.map_exp Φ Φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional,
      show Φ (t • x) = t • Φ x by
        rw [← Complex.coe_smul, ← Complex.coe_smul]; exact map_smul Φ (t : ℂ) x] at h
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- **The seed of a closed set of unitary matrices.** The images of the matrix units of the first
factor are a seed of the Lie algebra of `H`, if the preimage of `H` has two elements as in
`inl_mem_span_lieSet`. -/
theorem isSeed_span_lieSet {H : Set (Matrix n n ℂ)} (hcl : IsClosed H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (hstar : ∀ a ∈ H, star a ∈ H)
    (hu : ∀ u ∈ H, star u * u = 1)
    {Φ : (Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)) →⋆ₐ[ℂ]
      Matrix n n ℂ}
    (hΦ : Function.Injective Φ)
    {τ τ' : Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)}
    (hτ : Φ τ ∈ H) (hτ' : Φ τ' ∈ H) (hne : τ.1 * τ'.1 ≠ τ'.1 * τ.1)
    {a b : ℂ} (hτ1 : τ.1 = diagonal ![a, b]) (hab : a + b ≠ 0)
    {z : ∀ e, Fin (L e) → ℂ} (hτ2 : ∀ e, τ.2 e = diagonal (z e))
    (hω : (a / b) ^ 2 ≠ 1)
    (hinf : ∀ μ ν : ℂ, μ + ν = (τ.1 * star τ'.1).trace → μ * ν = (τ.1 * star τ'.1).det →
      ∀ k : ℕ, 0 < k → μ ^ k ≠ ν ^ k)
    (hkill : ∀ e, ∀ M : Matrix (Fin (L e)) (Fin (L e)) ℂ, M.trace = 0 →
      M * τ'.2 e = τ'.2 e * M → (∀ i j, M i j ≠ 0 →
        z e i / z e j = 1 ∨ z e i / z e j = a / b ∨ z e i / z e j = b / a) → M = 0) :
    IsSeed (Submodule.span ℂ (lieSet H)) (Φ (Matrix.single 0 0 1, 0))
      (Φ (Matrix.single 1 1 1, 0)) (Φ (Matrix.single 0 1 1, 0)) := by
  have hmem : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.trace = 0 →
      Φ (M, 0) ∈ Submodule.span ℂ (lieSet H) := fun M hM => map_mem_span_lieSet Φ
    (inl_mem_span_lieSet (H := Φ ⁻¹' H)
      (hcl.preimage Φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional)
      (fun x hx y hy => by
        show Φ (x * y) ∈ H
        rw [map_mul]; exact hmul _ hx _ hy)
      (fun u hu' => hΦ (by rw [map_mul, map_star, map_one]; exact hu _ hu'))
      hτ (show Φ (star τ) ∈ H by rw [map_star]; exact hstar _ hτ)
      hτ' (show Φ (star τ') ∈ H by rw [map_star]; exact hstar _ hτ')
      hne hτ1 hab hτ2 hω hinf hkill hM)
  have hsingle : star (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.single 1 0 1 := by
    rw [star_eq_conjTranspose, conjTranspose_single, star_one]
  refine ⟨?_, ?_, ?_, ?_, hmem _ (by simp), ?_⟩
  · rw [← map_star, ← map_mul, Prod.star_def, Prod.mk_mul_mk, hsingle,
      single_mul_single_same, one_mul, zero_mul]
  · rw [← map_star, ← map_mul, Prod.star_def, Prod.mk_mul_mk, hsingle,
      single_mul_single_same, one_mul, mul_zero]
  · rw [← map_mul, Prod.mk_mul_mk, single_mul_single_same, one_mul, zero_mul]
  · rw [← map_mul, Prod.mk_mul_mk, zero_mul,
      Matrix.single_mul_single_of_ne (α := ℂ) _ _ _ _ (show (0 : Fin 2) ≠ 1 by decide),
      show ((0, 0) : Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)) = 0
        from rfl, map_zero]
  · rw [← map_sub, Prod.mk_sub_mk, sub_zero]
    exact hmem _ (by simp)

end WRT.LarsenWang

end
