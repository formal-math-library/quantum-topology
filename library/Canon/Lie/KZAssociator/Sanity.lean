import Canon.Lie.KZAssociator
import Canon.Lie.Casimir.Sanity
import Canon.Lie.LegPair.Sanity
import Canon.Lemmas.KZAssociator.Eval
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.Lie.TensorPower
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Tests for the Knizhnik–Zamolodchikov associator of a Lie algebra with a two-tensor

* Values: the series `Φ_KZ(ħ t₁₂, ħ t₂₃)` is `1 + (ħ² / 24) [t₁₂, t₂₃]` modulo `ħ³`, its
  coefficient of `ħ³` is `-(i ζ(3) / (8 π³)) [t₁₂ + t₂₃, [t₁₂, t₂₃]]`, which fixes the sign of
  `2 π i`, and its coefficient of `ħ ^ d` is homogeneous of degree `d` in `t`; at the tensor `2 π i t` it is the
  value at `t₁₂`, `t₂₃` of the series `KZ.phi` of the equation without the factor `1 / (2 π i)`.
* Properties: it is invertible, its coefficients are invariant under the diagonal adjoint
  action when `t` is invariant, and it is `1` when `t₁₂` and `t₂₃` commute, in particular for
  `t = 0` and for an abelian Lie algebra; every homomorphism to a commutative algebra sends it
  to `1`; for a symmetric tensor, the series with the three tensor factors in the opposite order
  is its inverse, `Φ₃₂₁ Φ = 1`.
* Example: for the Lie algebra of matrices and a tensor `a ⊗ b`, the coefficient of `ħ²` acts on
  the tensor cube of the defining representation as `(1 / 24) a ⊗ (b a - a b) ⊗ b`; for
  `a = E₁₂`, `b = E₂₁` in `𝔤𝔩₂` this is not zero, so the associator is not `1`.
-/

namespace LieAlgebra

open PowerSeries UniversalEnvelopingAlgebra
open scoped TensorProduct

section General

variable (g : Type*) [LieRing g] [LieAlgebra ℂ g]

/-- The Knizhnik–Zamolodchikov associator begins with `1`. -/
theorem coeff_zero_kzAssociator (t : g ⊗[ℂ] g) : coeff 0 (kzAssociator g t) = 1 :=
  KZAssociator.coeff_zero_eval_phi _ _

/-- The Knizhnik–Zamolodchikov associator has no term in `ħ`. -/
theorem coeff_one_kzAssociator (t : g ⊗[ℂ] g) : coeff 1 (kzAssociator g t) = 0 :=
  KZAssociator.coeff_one_eval_phi _ _

/-- The coefficient of `ħ²` in the Knizhnik–Zamolodchikov associator is `[t₁₂, t₂₃] / 24`. -/
theorem coeff_two_kzAssociator (t : g ⊗[ℂ] g) :
    coeff 2 (kzAssociator g t) = (1 / 24 : ℂ) •
      (legPair ℂ g 3 0 1 t * legPair ℂ g 3 1 2 t - legPair ℂ g 3 1 2 t * legPair ℂ g 3 0 1 t) := by
  rw [kzAssociator, KZAssociator.coeff_two_eval_phi, smul_mul_smul_comm, smul_mul_smul_comm,
    ← smul_sub, smul_smul]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

/-- The Knizhnik–Zamolodchikov associator is an invertible series. -/
theorem isUnit_kzAssociator (t : g ⊗[ℂ] g) : IsUnit (kzAssociator g t) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_kzAssociator]
  exact isUnit_one

/-- For an invariant tensor `t`, the coefficients of the Knizhnik–Zamolodchikov associator are
invariant under the diagonal adjoint action of the Lie algebra. -/
theorem coeff_kzAssociator_mem_invariants {t : g ⊗[ℂ] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) (d : ℕ) :
    coeff d (kzAssociator g t) ∈ invariants ℂ g 3 :=
  KZAssociator.coeff_eval_phi_mem _
    (Subalgebra.smul_mem _ (legPair_mem_invariants ℂ g 3 0 1 ht) _)
    (Subalgebra.smul_mem _ (legPair_mem_invariants ℂ g 3 1 2 ht) _) d

/-- When `t₁₂` and `t₂₃` commute, the Knizhnik–Zamolodchikov associator is `1`. -/
theorem kzAssociator_of_commute {t : g ⊗[ℂ] g}
    (h : Commute (legPair ℂ g 3 0 1 t) (legPair ℂ g 3 1 2 t)) : kzAssociator g t = 1 :=
  KZAssociator.eval_phi_of_commute ((h.smul_left _).smul_right _).eq

/-- For the tensor `t = 0` the Knizhnik–Zamolodchikov associator is `1`. -/
theorem kzAssociator_zero : kzAssociator g (0 : g ⊗[ℂ] g) = 1 :=
  kzAssociator_of_commute g (by rw [map_zero]; exact Commute.zero_left _)

/-- The coefficient of `ħ ^ d` in the Knizhnik–Zamolodchikov associator is homogeneous of degree
`d` in the tensor: the series depends on `ħ` and `t` through `ħ t` only. -/
theorem coeff_kzAssociator_smul (c : ℂ) (t : g ⊗[ℂ] g) (d : ℕ) :
    coeff d (kzAssociator g (c • t)) = c ^ d • coeff d (kzAssociator g t) := by
  rw [kzAssociator, kzAssociator, map_smul, map_smul, smul_comm _ c, smul_comm _ c]
  exact KZAssociator.coeff_eval_phi_smul c _ _ d

/-- At the tensor `2 π i t` the Knizhnik–Zamolodchikov associator is the value at `t₁₂`, `t₂₃`
of the series `KZ.phi` of the equation `dG/dz = (A / z + B / (z - 1)) G`, which carries no factor
`1 / (2 π i)`. -/
theorem kzAssociator_two_pi_I_smul (t : g ⊗[ℂ] g) :
    kzAssociator g ((2 * Real.pi * Complex.I) • t) =
      Associator.eval KZ.phi (legPair ℂ g 3 0 1 t) (legPair ℂ g 3 1 2 t) := by
  have h : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [kzAssociator, map_smul, map_smul, smul_smul, smul_smul, inv_mul_cancel₀ h, one_smul,
    one_smul]

/-- Every homomorphism from the third tensor power of the enveloping algebra to a commutative
algebra sends the Knizhnik–Zamolodchikov associator to `1`: its terms of positive degree are
sums of commutators. -/
theorem map_kzAssociator_of_comm {R : Type*} [CommRing R] [Algebra ℂ R]
    (F : (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] R) (t : g ⊗[ℂ] g) :
    PowerSeries.map F.toRingHom (kzAssociator g t) = 1 := by
  rw [kzAssociator, KZAssociator.map_eval_phi]
  exact KZAssociator.eval_phi_of_commute (mul_comm _ _)

/-- For a symmetric tensor `t`, the Knizhnik–Zamolodchikov associator with its three tensor
factors in the opposite order is its inverse: `Φ₃₂₁ Φ = 1`. -/
theorem kzAssociator_rev_mul {t : g ⊗[ℂ] g} (ht : TensorProduct.comm ℂ g g t = t) :
    PowerSeries.map (legs ℂ g (Fin.revPerm (n := 3)).toEmbedding).toRingHom (kzAssociator g t) *
      kzAssociator g t = 1 := by
  have h01 : legs ℂ g (Fin.revPerm (n := 3)).toEmbedding (legPair ℂ g 3 0 1 t) =
      legPair ℂ g 3 1 2 t := by
    rw [legs_legPair]
    exact legPair_swap_of_comm_eq ℂ g 3 (by decide) ht
  have h12 : legs ℂ g (Fin.revPerm (n := 3)).toEmbedding (legPair ℂ g 3 1 2 t) =
      legPair ℂ g 3 0 1 t := by
    rw [legs_legPair]
    exact legPair_swap_of_comm_eq ℂ g 3 (by decide) ht
  rw [kzAssociator, KZAssociator.map_eval_phi, map_smul, map_smul, h01, h12]
  exact KZAssociator.eval_phi_swap_mul _ _

/-- In an abelian Lie algebra the elements `s_{ij}` and `s'_{kl}` commute, whatever the tensors
and the factors. -/
theorem commute_legPair_of_isLieAbelian [IsLieAbelian g] (n : ℕ) (i j i' j' : Fin n)
    (s s' : g ⊗[ℂ] g) : Commute (legPair ℂ g n i j s) (legPair ℂ g n i' j' s') := by
  have key : ∀ (l m : Fin n) (x y : g), Commute (legι ℂ g n l x) (legι ℂ g n m y) := by
    intro l m x y
    have h := legι_mul_sub ℂ g n l m x y
    rw [trivial_lie_zero, map_zero, ite_self, sub_eq_zero] at h
    exact h
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add s₁ s₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  | tmul a b =>
    induction s' using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add s₁ s₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | tmul c d =>
      rw [legPair_tmul, legPair_tmul]
      exact ((key i i' a c).mul_right (key i j' a d)).mul_left
        ((key j i' b c).mul_right (key j j' b d))

/-- For an abelian Lie algebra the Knizhnik–Zamolodchikov associator is `1`, whatever the
tensor. -/
theorem kzAssociator_of_isLieAbelian [IsLieAbelian g] (t : g ⊗[ℂ] g) : kzAssociator g t = 1 :=
  kzAssociator_of_commute g (commute_legPair_of_isLieAbelian g 3 0 1 1 2 t t)

end General

section DegreeThree

attribute [local instance] LieRing.ofAssociativeRing

variable (g : Type*) [LieRing g] [LieAlgebra ℂ g]

/-- The coefficient of `ħ³` in the Knizhnik–Zamolodchikov associator is
`-ζ(3) / (2 π i)³ [t₁₂ + t₂₃, [t₁₂, t₂₃]]`, which is `-(i ζ(3) / (8 π³)) [t₁₂ + t₂₃, [t₁₂, t₂₃]]`:
the first coefficient that changes with the sign of `2 π i`. -/
theorem coeff_three_kzAssociator (t : g ⊗[ℂ] g) :
    coeff 3 (kzAssociator g t) = (-(Complex.I * riemannZeta 3) / (8 * (Real.pi : ℂ) ^ 3)) •
      ⁅legPair ℂ g 3 0 1 t + legPair ℂ g 3 1 2 t, ⁅legPair ℂ g 3 0 1 t, legPair ℂ g 3 1 2 t⁆⁆ := by
  rw [kzAssociator, KZAssociator.coeff_eval_phi_smul, KZAssociator.coeff_three_eval_phi,
    smul_smul, Ring.lie_def, Ring.lie_def]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  rw [inv_pow, mul_pow, mul_pow, hI]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

end DegreeThree

section Matrices

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (M : Type*) [Ring M] [Algebra ℂ M]

/-- For an associative algebra `M` with the commutator bracket and a tensor `a ⊗ b`, the
coefficient of `ħ²` in the Knizhnik–Zamolodchikov associator is sent to
`(1 / 24) a ⊗ (b a - a b) ⊗ b` by the homomorphism from the third tensor power of the enveloping
algebra to `M ⊗ M ⊗ M` given by the identity of `M` in each factor: the first factor of `t₁₂`
is in the first place, the second factor of `t₂₃` in the third place. -/
theorem tensorRep₃_coeff_two_kzAssociator_tmul (a b : M) :
    tensorRep₃ (UniversalEnvelopingAlgebra.lift ℂ (LieHom.id : M →ₗ⁅ℂ⁆ M))
        (coeff 2 (kzAssociator M (a ⊗ₜ[ℂ] b))) =
      (1 / 24 : ℂ) • (a ⊗ₜ[ℂ] ((b * a - a * b) ⊗ₜ[ℂ] b)) := by
  rw [coeff_two_kzAssociator, map_smul, tensorRep₃_legPair_commutator]

/-- For `𝔤𝔩₂` and the tensor `E₁₂ ⊗ E₂₁` the coefficient of `ħ²` in the Knizhnik–Zamolodchikov
associator acts on the tensor cube of the defining representation as
`(1 / 24) E₁₂ ⊗ (E₂₂ - E₁₁) ⊗ E₂₁`. -/
theorem tensorRep₃_coeff_two_kzAssociator_gl_two :
    tensorRep₃ (UniversalEnvelopingAlgebra.lift ℂ
          (LieHom.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ))
        (coeff 2 (kzAssociator (Matrix (Fin 2) (Fin 2) ℂ)
          (Matrix.single 0 1 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 1 0 (1 : ℂ)))) =
      (1 / 24 : ℂ) • (Matrix.single 0 1 (1 : ℂ) ⊗ₜ[ℂ]
        ((Matrix.single 1 1 (1 : ℂ) - Matrix.single 0 0 (1 : ℂ)) ⊗ₜ[ℂ]
          Matrix.single 1 0 (1 : ℂ))) := by
  rw [tensorRep₃_coeff_two_kzAssociator_tmul]
  simp

/-- For `𝔤𝔩₂` and the tensor `E₁₂ ⊗ E₂₁` the Knizhnik–Zamolodchikov associator is not `1`: its
coefficient of `ħ²` is not zero. -/
theorem kzAssociator_gl_two_ne_one :
    kzAssociator (Matrix (Fin 2) (Fin 2) ℂ)
      (Matrix.single 0 1 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 1 0 (1 : ℂ)) ≠ 1 := by
  intro h
  have h2 := coeff_two_kzAssociator (Matrix (Fin 2) (Fin 2) ℂ)
    (Matrix.single 0 1 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 1 0 (1 : ℂ))
  rw [h, coeff_one, if_neg (by decide), eq_comm, smul_eq_zero] at h2
  exact legPair_commutator_gl_two_ne_zero (h2.resolve_left (by norm_num))

/-- For `𝔤𝔩₂` with the Casimir tensor `∑ E_{ij} ⊗ E_{ji}` of the trace form, the
Knizhnik–Zamolodchikov associator has invariant coefficients and is not `1`: `t₁₂` and `t₂₃`
act on the tensor cube of the defining representation as the exchange of the first two,
respectively the last two, factors, which do not commute. -/
theorem kzAssociator_casimirTensor_gl_two :
    (∀ d, coeff d (kzAssociator (Matrix (Fin 2) (Fin 2) ℂ)
        (casimirTensor (matrixTraceForm (Fin 2) ℂ))) ∈
          invariants ℂ (Matrix (Fin 2) (Fin 2) ℂ) 3) ∧
      kzAssociator (Matrix (Fin 2) (Fin 2) ℂ) (casimirTensor (matrixTraceForm (Fin 2) ℂ)) ≠ 1 := by
  refine ⟨coeff_kzAssociator_mem_invariants _
    (lie_casimirTensor _ (matrixTraceForm_lieInvariant (Fin 2) ℂ)), fun h => ?_⟩
  have h2 := coeff_two_kzAssociator (Matrix (Fin 2) (Fin 2) ℂ)
    (casimirTensor (matrixTraceForm (Fin 2) ℂ))
  rw [h, coeff_one, if_neg (by decide), eq_comm, smul_eq_zero] at h2
  have h3 := h2.resolve_left (by norm_num)
  rw [casimirTensor_matrixTraceForm] at h3
  have h01 : ∀ a b : Matrix (Fin 2) (Fin 2) ℂ,
      tensorRep₃ (UniversalEnvelopingAlgebra.lift ℂ
          (LieHom.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ))
        (legPair ℂ (Matrix (Fin 2) (Fin 2) ℂ) 3 0 1 (a ⊗ₜ[ℂ] b)) = a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] 1) := by
    intro a b
    simp [legPair_tmul, tensorRep₃_legι_zero, tensorRep₃_legι_one,
      Algebra.TensorProduct.tmul_mul_tmul]
  have h12 : ∀ a b : Matrix (Fin 2) (Fin 2) ℂ,
      tensorRep₃ (UniversalEnvelopingAlgebra.lift ℂ
          (LieHom.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ))
        (legPair ℂ (Matrix (Fin 2) (Fin 2) ℂ) 3 1 2 (a ⊗ₜ[ℂ] b)) = 1 ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] b) := by
    intro a b
    simp [legPair_tmul, tensorRep₃_legι_one, tensorRep₃_legι_two,
      Algebra.TensorProduct.tmul_mul_tmul]
  have h4 := congrArg
    (fun z => (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℂ ℂ 0 1)
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℂ ℂ 1 1)
        (Matrix.entryLinearMap ℂ ℂ 1 0)))
      (tensorRep₃ (UniversalEnvelopingAlgebra.lift ℂ
        (LieHom.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ)) z)) h3
  simp only [Fin.sum_univ_two, map_add, map_sub, map_mul, h01, h12, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearMap.mul'_apply, Matrix.entryLinearMap_apply, map_zero] at h4
  simp [Matrix.mul_apply, Matrix.single_apply] at h4

/-- For `𝔤𝔩₂` and the tensor `(E₁₂ + E₂₁) ⊗ (E₁₁ - E₂₂)` the coefficient of `ħ³` in the
Knizhnik–Zamolodchikov associator is not zero: `ζ(3) ≠ 0` and `[t₁₂ + t₂₃, [t₁₂, t₂₃]] ≠ 0`.  So
the series with the opposite sign of `2 π i`, which has the opposite coefficient, is another
series. -/
theorem coeff_three_kzAssociator_gl_two_ne_zero :
    coeff 3 (kzAssociator (Matrix (Fin 2) (Fin 2) ℂ)
      ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] !![1, 0; 0, -1])) ≠ 0 := by
  rw [coeff_three_kzAssociator]
  refine smul_ne_zero ?_ legPair_double_commutator_gl_two_ne_zero
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hζ : riemannZeta 3 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hζ))
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hπ))

end Matrices

end LieAlgebra
