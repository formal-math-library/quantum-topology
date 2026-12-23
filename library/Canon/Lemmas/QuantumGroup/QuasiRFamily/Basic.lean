/-
The quasi-R-matrix over a field: first properties of the family of its components.
-/
import Canon.QuantumGroup.QuasiRFamily
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Canonical
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# The components of the quasi-R-matrix over a field

* `Uq.IsQuasiRMatrix.zero`, `Uq.IsQuasiRMatrix.mem_span`, `Uq.IsQuasiRMatrix.comul_E_mul`,
  `Uq.IsQuasiRMatrix.comul_F_mul`: the four conditions of the definition.
* `Uq.IsQuasiRMatrix.eq_zero`: the components outside the positive cone vanish.
* `Uq.IsQuasiRMatrix.K_tmul_K_mul`: the components commute with `K_μ ⊗ K_μ`.
* `RestrictedUq.isQuasiRMatrix_of_isSpecialization`,
  `RestrictedUq.IsQuasiRMatrix.exists_isSpecialization`: at a unit `ζ` of a commutative ring, the
  family of the specialisations of integral components is the quasi-R-matrix, and in finite type
  the quasi-R-matrix is of this form.
* `RestrictedUq.IsQuasiRMatrix.exists_isSpecialization_smul`: in general the components have
  denominators, which are units at `ζ`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

section fields

variable {Θ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}

/-- The component of degree zero of a quasi-R-matrix is `1 ⊗ 1`. -/
theorem IsQuasiRMatrix.zero (h : IsQuasiRMatrix k q C Θ) : Θ 0 = 1 :=
  h.1

/-- The component of degree `ν` of a quasi-R-matrix lies in `U⁻_ν ⊗ U⁺_ν`. -/
theorem IsQuasiRMatrix.mem_span (h : IsQuasiRMatrix k q C Θ) (ν : I →₀ ℤ) :
    Θ ν ∈ Submodule.span k {t | ∃ x ∈ monomialSpan k q C (F k q _) ν,
      ∃ y ∈ monomialSpan k q C (E k q _) ν, t = x ⊗ₜ[k] y} :=
  h.2.1 ν

/-- `Δ(E_i) Θ = Θ Δ̄(E_i)`, in degree `ν`. -/
theorem IsQuasiRMatrix.comul_E_mul (h : IsQuasiRMatrix k q C Θ) (ν : I →₀ ℤ) (i : I) :
    (E k q _ i ⊗ₜ[k] 1) * Θ ν + (K k q _ ((RootDatum.rootLattice C).root i) ⊗ₜ[k] E k q _ i) *
        Θ (ν - (RootDatum.rootLattice C).root i) =
      Θ ν * (E k q _ i ⊗ₜ[k] 1) + Θ (ν - (RootDatum.rootLattice C).root i) *
        (K k q _ (-(RootDatum.rootLattice C).root i) ⊗ₜ[k] E k q _ i) :=
  h.2.2.1 ν i

/-- `Δ(F_i) Θ = Θ Δ̄(F_i)`, in degree `ν`. -/
theorem IsQuasiRMatrix.comul_F_mul (h : IsQuasiRMatrix k q C Θ) (ν : I →₀ ℤ) (i : I) :
    (1 ⊗ₜ[k] F k q _ i) * Θ ν + (F k q _ i ⊗ₜ[k] K k q _ (-(RootDatum.rootLattice C).root i)) *
        Θ (ν - (RootDatum.rootLattice C).root i) =
      Θ ν * (1 ⊗ₜ[k] F k q _ i) + Θ (ν - (RootDatum.rootLattice C).root i) *
        (F k q _ i ⊗ₜ[k] K k q _ ((RootDatum.rootLattice C).root i)) :=
  h.2.2.2 ν i

end fields

/-- The components of a quasi-R-matrix outside the positive cone vanish. -/
theorem IsQuasiRMatrix.eq_zero {Θ : (I →₀ ℤ) →
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (h : IsQuasiRMatrix k q C Θ) {ν : I →₀ ℤ} (hν : ¬ 0 ≤ ν) : Θ ν = 0 :=
  eq_zero_of_mem_span hν (h.mem_span ν)

/-- The components of a quasi-R-matrix commute with `K_μ ⊗ K_μ`: the relation
`Δ(u) Θ = Θ Δ̄(u)` for `u = K_μ`. -/
theorem IsQuasiRMatrix.K_tmul_K_mul {Θ : (I →₀ ℤ) →
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (h : IsQuasiRMatrix k q C Θ) (μ ν : I →₀ ℤ) :
    (K k q _ μ ⊗ₜ[k] K k q _ μ) * Θ ν = Θ ν * (K k q _ μ ⊗ₜ[k] K k q _ μ) := by
  have h1 := h.mem_span ν
  generalize Θ ν = t at h1
  induction h1 using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      K_mul_of_mem_monomialSpan_F μ hx, K_mul_of_mem_monomialSpan_E μ hy,
      TensorProduct.smul_tmul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul]
  | zero => rw [mul_zero, zero_mul]
  | add u v _ _ hu hv => rw [mul_add, hu, hv, add_mul]
  | smul c u _ hu => rw [mul_smul_comm, hu, smul_mul_assoc]

end Uq

namespace RestrictedUq

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The element `t'` of the tensor square of the quantum group `U_ζ` at `ζ` is the specialisation
at `X ↦ ζ` of the element `t` of `U⁻_ν ⊗ U⁺_ν`, where `U` is the quantum group over `ℚ(X)`: `t`
is a sum of tensors `x ⊗ y` with `x` in the integral form of `U⁻` and in `U⁻_ν`, `y` in the
integral form of `U⁺` and in `U⁺_ν`, and `t'` is the sum of the tensors `(1 ⊗ x) ⊗ (1 ⊗ y)` of
their images in `U_ζ`. -/
def IsSpecialization (ν : I →₀ ℤ)
    (t : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) ⊗[RatFunc ℚ]
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (t' : RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice C) B ζ) : Prop :=
  letI := specializationAlgebra B ζ
  ∃ (n : ℕ) (x y : Fin n → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)),
    (∀ s, (x s).1 ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ∧
      (x s).1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C (Uq.F _ _ _) ν ∧
      (y s).1 ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) ∧
      (y s).1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C (Uq.E _ _ _) ν) ∧
    t = ∑ s, (x s).1 ⊗ₜ[RatFunc ℚ] (y s).1 ∧
    t' = ∑ s, ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] x s :
        RestrictedUq (RootDatum.rootLattice C) B ζ) ⊗ₜ[B]
      ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] y s :
        RestrictedUq (RootDatum.rootLattice C) B ζ)

variable {C B ζ}
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
    RestrictedUq (RootDatum.rootLattice C) B ζ}

/-- If the components of the quasi-R-matrix over `ℚ(X)` are integral, then their specialisations
are the quasi-R-matrix at `ζ`. -/
theorem isQuasiRMatrix_of_isSpecialization
    {Θ₀ : (I →₀ ℤ) → Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) ⊗[RatFunc ℚ]
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (h₀ : Uq.IsQuasiRMatrix (RatFunc ℚ) (genericParameter ℚ) C Θ₀)
    (h : ∀ ν, IsSpecialization C B ζ ν (Θ₀ ν) (Θ ν)) : IsQuasiRMatrix C B ζ Θ := by
  refine ⟨Θ₀, ⟨h₀, fun ν => ⟨1, ?_, ?_⟩⟩, fun ν => h ν⟩
  · rw [map_one]
    exact isUnit_one
  · rw [map_one, one_smul, OneMemClass.coe_one, one_smul]
    exact h ν

/-- The components of the quasi-R-matrix at `ζ` are the values of its components over `ℚ(X)`. -/
theorem IsQuasiRMatrix.exists_isSpecialization_smul (h : IsQuasiRMatrix C B ζ Θ) :
    ∃ Θ₀ : (I →₀ ℤ) → Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) ⊗[RatFunc ℚ]
        Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C),
      Uq.IsQuasiRMatrix (RatFunc ℚ) (genericParameter ℚ) C Θ₀ ∧
        ∀ ν, ∃ d : laurentSubalgebra ℤ ℚ, IsUnit (specializationHom B ζ d) ∧
          IsSpecialization C B ζ ν ((d : RatFunc ℚ) • Θ₀ ν) (specializationHom B ζ d • Θ ν) :=
  let ⟨Θ₀, h, _⟩ := h
  ⟨Θ₀, h⟩

/-- In finite type the components of the quasi-R-matrix at `ζ` are the specialisations of the
components of the quasi-R-matrix over `ℚ(X)`. -/
theorem IsQuasiRMatrix.exists_isSpecialization [Fintype I] (hC : C.IsFiniteType)
    (h : IsQuasiRMatrix C B ζ Θ) :
    ∃ Θ₀ : (I →₀ ℤ) → Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) ⊗[RatFunc ℚ]
        Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C),
      Uq.IsQuasiRMatrix (RatFunc ℚ) (genericParameter ℚ) C Θ₀ ∧
        ∀ ν, IsSpecialization C B ζ ν (Θ₀ ν) (Θ ν) :=
  have : Fact C.IsFiniteType := ⟨hC⟩
  let ⟨Θ₀, h₀, h₁⟩ := h
  ⟨Θ₀, h₀.1, fun ν => h₁ ν⟩

/-- The product of two tensors in the tensor square of the restricted quantum group. -/
theorem tmul_mul_tmul {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ}
    (a b c d : RestrictedUq R B ζ) : (a ⊗ₜ[B] b) * (c ⊗ₜ[B] d) = (a * c) ⊗ₜ[B] (b * d) :=
  @Algebra.TensorProduct.tmul_mul_tmul B (RestrictedUq R B ζ) (RestrictedUq R B ζ) _
    Ring.toSemiring.toNonAssocSemiring.toNonUnitalNonAssocSemiring Algebra.toModule _ _
    Ring.toSemiring.toNonAssocSemiring.toNonUnitalNonAssocSemiring Algebra.toModule _ _ a c b d

end RestrictedUq

end QuantumGroup
