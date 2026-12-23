/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.KoszulForms
import Canon.OblomkovRozansky.Generators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Coefficients along the monomials of a set of equations

A space `W` split as `Λ ⊗ V`, with `Λ` spanned by monomials `θ^A` indexed by the sets `A` of
equations, gives coefficients in `Ω ⊗ V` of the elements of `Ω ⊗ W`; we record them and the grading
by `|A|`, and identify the matrix of a Koszul complex with the contraction of
`MatrixFactorization.KoszulForms`.
-/

noncomputable section

open TensorProduct MatrixFactorization

namespace OblomkovRozansky

variable {K : Type*} [Field K] (Ω : Type*) [Ring Ω] [Algebra K Ω] {W V : Type*} [AddCommGroup W]
  [Module K W] [AddCommGroup V] [Module K V] {ι : Type} [LinearOrder ι]
  (Φ : W ≃ₗ[K] Finset ι → V)

/-- The component along `θ^A`. -/
def componentAt (A : Finset ι) : W →ₗ[K] V :=
  LinearMap.proj A ∘ₗ Φ.toLinearMap

/-- The inclusion of `θ^A ⊗ V`. -/
def monomialAt (A : Finset ι) : V →ₗ[K] W :=
  Φ.symm.toLinearMap ∘ₗ LinearMap.single K (fun _ => V) A

theorem componentAt_monomialAt_self (A : Finset ι) (v : V) :
    componentAt Φ A (monomialAt Φ A v) = v := by
  simp [componentAt, monomialAt]

theorem componentAt_monomialAt_of_ne {A B : Finset ι} (h : A ≠ B) (v : V) :
    componentAt Φ A (monomialAt Φ B v) = 0 := by
  simp [componentAt, monomialAt, Pi.single_eq_of_ne h]

/-- The coefficient of `θ^A`. -/
abbrev coeffAt (A : Finset ι) : Ω ⊗[K] W →ₗ[Ω] Ω ⊗[K] V :=
  (componentAt Φ A).baseChange Ω

/-- The element with one coefficient. -/
abbrev placeAt (A : Finset ι) : Ω ⊗[K] V →ₗ[Ω] Ω ⊗[K] W :=
  (monomialAt Φ A).baseChange Ω

variable {Ω}

theorem coeffAt_placeAt_self (A : Finset ι) (x : Ω ⊗[K] V) :
    coeffAt Ω Φ A (placeAt Ω Φ A x) = x := by
  induction x with
  | zero => simp
  | tmul ω v => simp [componentAt_monomialAt_self]
  | add x y hx hy => simp [hx, hy]

theorem coeffAt_placeAt_of_ne {A B : Finset ι} (h : A ≠ B) (x : Ω ⊗[K] V) :
    coeffAt Ω Φ A (placeAt Ω Φ B x) = 0 := by
  induction x with
  | zero => simp
  | tmul ω v => simp [componentAt_monomialAt_of_ne Φ h]
  | add x y hx hy => simp [hx, hy]

section Fintype

variable [Fintype ι]

theorem sum_monomialAt_componentAt (w : W) :
    ∑ A, monomialAt Φ A (componentAt Φ A w) = w := by
  refine Φ.injective ?_
  simp only [map_sum, monomialAt, componentAt, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.coe_single, LinearMap.proj_apply]
  exact Finset.univ_sum_single (Φ w)

/-- An element is the sum of its coefficients. -/
theorem sum_placeAt_coeffAt (x : Ω ⊗[K] W) :
    ∑ A, placeAt Ω Φ A (coeffAt Ω Φ A x) = x := by
  induction x with
  | zero => simp
  | tmul ω w => simp [← tmul_sum, sum_monomialAt_componentAt]
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]

theorem ext_coeffAt {x y : Ω ⊗[K] W} (h : ∀ A, coeffAt Ω Φ A x = coeffAt Ω Φ A y) : x = y := by
  rw [← sum_placeAt_coeffAt Φ x, ← sum_placeAt_coeffAt Φ y]
  simp only [h]

/-- The projection of `W` on the part of degree `i`. -/
def degreePart (i : ℤ) : W →ₗ[K] W :=
  Φ.symm.toLinearMap ∘ₗ
    (LinearMap.pi fun A => if (A.card : ℤ) = i then LinearMap.proj A else 0) ∘ₗ Φ.toLinearMap

omit [Fintype ι] [LinearOrder ι] in
theorem componentAt_degreePart (i : ℤ) (A : Finset ι) (w : W) :
    componentAt Φ A (degreePart Φ i w) = if (A.card : ℤ) = i then componentAt Φ A w else 0 := by
  simp only [componentAt, degreePart, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.proj_apply, LinearMap.pi_apply]
  split_ifs <;> rfl

omit [Fintype ι] [LinearOrder ι] in
/-- The coefficients of the part of degree `i`. -/
theorem coeffAt_degreePart (i : ℤ) (A : Finset ι) (x : Ω ⊗[K] W) :
    coeffAt Ω Φ A ((degreePart Φ i).baseChange Ω x) =
      if (A.card : ℤ) = i then coeffAt Ω Φ A x else 0 := by
  induction x with
  | zero => simp
  | tmul ω w =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, componentAt_degreePart]
    split_ifs <;> simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    split_ifs <;> simp

end Fintype

section Koszul

variable [Fintype ι]

omit [Fintype ι] in
theorem shuffle_singleton (a : ι) (B : Finset ι) :
    Forms.shuffle {a} B = (KoszulForms.insertSign a B : ℂ) := by
  rw [Forms.shuffle, Finset.singleton_product, Finset.filter_map, Finset.card_map,
    KoszulForms.insertSign]
  simp

/-- The matrix of the Koszul complex is the contraction. -/
theorem sum_mul_koszulCoeff {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ}
    {S : BorelSpace G R₀ n ℓ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (row : ι → S.Point → ℂ) (z : S.Point) (c : Finset ι → M) (A' : Finset ι) :
    ∑ A, koszulCoeff row z A A' • c A =
      KoszulForms.contraction (fun a => row a z) Finset.univ c A' := by
  simp only [koszulCoeff, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun a => Finset.univ.filter fun A : Finset ι => a ∈ A) (fun A a => by simp),
    KoszulForms.contraction_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.univ \ A'))]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have haA : a ∉ A' := (Finset.mem_sdiff.1 ha).2
    rw [Finset.sum_eq_single (insert a A')]
    · rw [if_pos (Finset.erase_insert haA).symm, shuffle_singleton, mul_smul,
        Int.cast_smul_eq_zsmul]
    · intro A hA hne
      rw [if_neg fun h => hne ?_]
      rw [h, Finset.insert_erase (Finset.mem_filter.1 hA).2]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun A _ => if_neg fun h => ?_
    simp [h] at ha

end Koszul

end OblomkovRozansky
