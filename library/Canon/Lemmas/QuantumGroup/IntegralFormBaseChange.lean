/-
The quantum group over `F(q)` is the base change of Lusztig's integral form.
-/
import Canon.Lemmas.QuantumGroup.IntegralFormHopf

/-!
# Base change of a lattice to the field of fractions

Let `A` be a commutative ring mapping to a field `K` in which every element has a denominator
from `A`, and let `M` be an `A`-submodule of a `K`-vector space `V` that spans `V` over `K`.
Then `c ⊗ x ↦ c • x` is an isomorphism `K ⊗ M ≃ V`
(`QuantumGroup.exists_tensor_linearEquiv_of_span_eq_top`).

For a ring `R₀` with field of fractions `F`, every element of `F(X)` has a denominator in
`R₀[X, X⁻¹]` (`QuantumGroup.exists_mul_mem_laurentSubalgebra`), so this applies to integral
forms over `R₀[X, X⁻¹]` of algebras over `F(X)`.
-/

open scoped TensorProduct Polynomial

namespace QuantumGroup

section Generic

variable {A K V : Type*} [CommRing A] [Field K] [Algebra A K] [AddCommGroup V] [Module K V]
  [Module A V] [IsScalarTower A K V]

/-- A lattice in a vector space over the field of fractions: if every element of the field `K`
has a denominator in the ring `A`, and an `A`-submodule `M` of a `K`-vector space `V` spans `V`
over `K`, then `V` is the base change `K ⊗ M` of `M`, by `c ⊗ x ↦ c • x`. -/
theorem exists_tensor_linearEquiv_of_span_eq_top (M : Submodule A V)
    (hden : ∀ c : K, ∃ s : A, algebraMap A K s ≠ 0 ∧
      algebraMap A K s * c ∈ (algebraMap A K).range)
    (hspan : Submodule.span K (M : Set V) = ⊤) :
    ∃ e : K ⊗[A] M ≃ₗ[K] V, ∀ (c : K) (x : M), e (c ⊗ₜ[A] x) = c • (x : V) := by
  let φ : K ⊗[A] M →ₗ[K] V :=
    TensorProduct.AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton K (M →ₗ[A] V) M.subtype)
  have hφ : ∀ (c : K) (x : M), φ (c ⊗ₜ[A] x) = c • (x : V) := fun c x => by
    simp [φ]
  have hclear : ∀ y : K ⊗[A] M, ∃ s : A, algebraMap A K s ≠ 0 ∧
      ∃ m : M, algebraMap A K s • y = (1 : K) ⊗ₜ[A] m := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨1, by rw [map_one]; exact one_ne_zero, 0, by simp⟩
    | tmul c x =>
      obtain ⟨s, hs, a, ha⟩ := hden c
      refine ⟨s, hs, a • x, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, ← ha, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨s₁, hs₁, m₁, h₁⟩ := h₁
      obtain ⟨s₂, hs₂, m₂, h₂⟩ := h₂
      refine ⟨s₁ * s₂, by rw [map_mul]; exact mul_ne_zero hs₁ hs₂, s₂ • m₁ + s₁ • m₂, ?_⟩
      have e1 : algebraMap A K (s₁ * s₂) • y₁ = algebraMap A K s₂ • ((1 : K) ⊗ₜ[A] m₁) := by
        rw [← h₁, smul_smul, map_mul, mul_comm]
      have e2 : algebraMap A K (s₁ * s₂) • y₂ = algebraMap A K s₁ • ((1 : K) ⊗ₜ[A] m₂) := by
        rw [← h₂, smul_smul, map_mul]
      have e3 : ∀ (s : A) (m : M), algebraMap A K s • ((1 : K) ⊗ₜ[A] m) = (1 : K) ⊗ₜ[A] (s • m) := by
        intro s m
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]
      rw [smul_add, e1, e2, e3, e3, TensorProduct.tmul_add]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨s, hs, m, hm⟩ := hclear y
    have h1 : φ (algebraMap A K s • y) = 0 := by rw [map_smul, hy, smul_zero]
    rw [hm, hφ, one_smul] at h1
    have h2 : m = 0 := Subtype.ext h1
    rw [h2, TensorProduct.tmul_zero] at hm
    exact (smul_eq_zero.mp hm).resolve_left hs
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    intro x hx
    exact ⟨(1 : K) ⊗ₜ[A] (⟨x, hx⟩ : M), by rw [hφ, one_smul]⟩
  exact ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩, hφ⟩

end Generic

section Denominators

variable (R₀ F : Type*) [CommRing R₀] [Field F] [Algebra R₀ F] [FaithfulSMul R₀ F]

/-- The image of a polynomial in `F(X)` lies in `F[X, X⁻¹]`. -/
theorem algebraMap_polynomial_mem_laurentSubalgebra (p : F[X]) :
    algebraMap F[X] (RatFunc F) p ∈ laurentSubalgebra F F := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    (Polynomial.aeval_mem_adjoin_singleton F (RatFunc.X : RatFunc F))

variable [IsFractionRing R₀ F]

/-- Every rational function has a nonzero denominator in `R₀[X, X⁻¹]`, when `F` is the field of
fractions of `R₀`. -/
theorem exists_mul_mem_laurentSubalgebra (c : RatFunc F) :
    ∃ s : laurentSubalgebra R₀ F, algebraMap (laurentSubalgebra R₀ F) (RatFunc F) s ≠ 0 ∧
      algebraMap (laurentSubalgebra R₀ F) (RatFunc F) s * c ∈
        (algebraMap (laurentSubalgebra R₀ F) (RatFunc F)).range := by
  obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors F[X]) c
  have hq0 : algebraMap F[X] (RatFunc F) q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.2
  obtain ⟨n₁, hn₁, h1⟩ := exists_smul_mem_laurentSubalgebra R₀ F
    (algebraMap_polynomial_mem_laurentSubalgebra F (q : F[X]))
  obtain ⟨n₂, hn₂, h2⟩ := exists_smul_mem_laurentSubalgebra R₀ F
    (algebraMap_polynomial_mem_laurentSubalgebra F p)
  have hne : ∀ n ∈ nonZeroDivisors R₀, algebraMap R₀ (RatFunc F) n ≠ 0 := by
    intro n hn h0
    rw [IsScalarTower.algebraMap_apply R₀ F (RatFunc F)] at h0
    exact (IsLocalization.map_units F (⟨n, hn⟩ : nonZeroDivisors R₀)).ne_zero
      ((algebraMap F (RatFunc F)).injective (h0.trans (map_zero _).symm))
  have hn₁' := hne n₁ hn₁
  have hn₂' := hne n₂ hn₂
  refine ⟨⟨n₂ • n₁ • algebraMap F[X] (RatFunc F) q, Subalgebra.smul_mem _ h1 n₂⟩, ?_, ?_⟩
  · change n₂ • n₁ • algebraMap F[X] (RatFunc F) q ≠ 0
    rw [Algebra.smul_def, Algebra.smul_def]
    exact mul_ne_zero hn₂' (mul_ne_zero hn₁' hq0)
  · refine ⟨⟨n₁ • n₂ • algebraMap F[X] (RatFunc F) p, Subalgebra.smul_mem _ h2 n₁⟩, ?_⟩
    change n₁ • n₂ • algebraMap F[X] (RatFunc F) p =
      (n₂ • n₁ • algebraMap F[X] (RatFunc F) q) * c
    rw [← h, smul_mul_assoc, smul_mul_assoc, smul_comm n₁ n₂, mul_comm]

end Denominators

end QuantumGroup
