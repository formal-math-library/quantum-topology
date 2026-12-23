import Canon.NumberTheory.ClassFieldTheory.Reciprocity.MaximalAbelianExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.Algebraic.Integral

noncomputable section

section MaximalAbelian

/-- The maximal abelian extension contains every cyclotomic extension `K(ζ_N)`, where `N ≥ 1`
and `ζ` is a primitive `N`-th root of unity in an integral (algebraic) extension `Ω` of `K`.
For `K = ℚ`, `ℚ^ab` contains every cyclotomic field `ℚ(ζ_N)`.
Catalogue: nt-def-maximal-abelian-extension. -/
theorem adjoin_primitiveRoot_le_maximalAbelianExtension {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] [Algebra.IsIntegral K Ω] {N : ℕ} [NeZero N] {ζ : Ω} (hζ : IsPrimitiveRoot ζ N) :
    IntermediateField.adjoin K {ζ} ≤ maximalAbelianExtension K Ω := by
  have hcyc : IsCyclotomicExtension {N} K (IntermediateField.adjoin K {ζ}) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension K
  have hab : IsAbelianGalois K (IntermediateField.adjoin K {ζ}) :=
    IsCyclotomicExtension.isAbelianGalois {N} K (IntermediateField.adjoin K {ζ})
  have hfd : FiniteDimensional K (IntermediateField.adjoin K {ζ}) :=
    IsCyclotomicExtension.finiteDimensional {N} K (IntermediateField.adjoin K {ζ})
  exact le_iSup_of_le (IntermediateField.adjoin K {ζ})
    (le_iSup_of_le hfd (le_iSup_of_le hab le_rfl))

/-- `ℚ(ζ_N) ⊆ ℚ^ab` inside `AlgebraicClosure ℚ`. Here
`Algebra ℚ (AlgebraicClosure ℚ)` elaborates as `DivisionRing.toRatAlgebra`, for which
`Algebra.IsIntegral` is not synthesised; it is transported from `AlgebraicClosure.instAlgebra`
(the two `ℚ`-algebra structures agree).
Catalogue: nt-def-maximal-abelian-extension. -/
theorem adjoin_primitiveRoot_le_maximalAbelianExtension_rat {N : ℕ} [NeZero N]
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ N) :
    IntermediateField.adjoin ℚ {ζ} ≤ maximalAbelianExtension ℚ (AlgebraicClosure ℚ) := by
  have h : @Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) :=
    (AlgebraicClosure.isAlgebraic ℚ).isIntegral
  have : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) := by
    convert h
    exact Subsingleton.elim _ _
  exact adjoin_primitiveRoot_le_maximalAbelianExtension hζ

/-- Degenerate case: over an algebraically closed base field `K` the maximal abelian extension is
trivial, for every extension `Ω` (every finite subextension of `Ω / K` is `K`).
Catalogue: nt-def-maximal-abelian-extension. -/
theorem maximalAbelianExtension_eq_bot_of_isAlgClosed (K Ω : Type*) [Field K] [Field Ω]
    [Algebra K Ω] [IsAlgClosed K] : maximalAbelianExtension K Ω = ⊥ :=
  eq_bot_iff.2 <| iSup_le fun L => iSup_le fun _ => iSup_le fun _ =>
    (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L).le

/-- Characterisation: any two automorphisms of `Ω` over `K` commute on `K^ab`, i.e. `K^ab / K` has
commutative Galois action (the composite of abelian extensions is abelian).
Catalogue: nt-def-maximal-abelian-extension. -/
theorem maximalAbelianExtension_comm {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (σ τ : Ω ≃ₐ[K] Ω) {x : Ω} (hx : x ∈ maximalAbelianExtension K Ω) :
    σ (τ x) = τ (σ x) := by
  set c : Ω ≃ₐ[K] Ω := (τ * σ)⁻¹ * (σ * τ) with hc_def
  have hle : maximalAbelianExtension K Ω ≤
      IntermediateField.fixedField (Subgroup.zpowers c) := by
    refine iSup_le fun L => iSup_le fun _ => iSup_le fun hL => ?_
    intro y hy
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    have hcomm : AlgEquiv.restrictNormalHom L σ * AlgEquiv.restrictNormalHom L τ =
        AlgEquiv.restrictNormalHom L τ * AlgEquiv.restrictNormalHom L σ :=
      hL.is_comm.comm _ _
    have hc1 : AlgEquiv.restrictNormalHom L c = 1 := by
      rw [hc_def, map_mul, map_inv, map_mul, map_mul, hcomm, inv_mul_cancel]
    have hker : Subgroup.zpowers c ≤ (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L).ker :=
      (Subgroup.zpowers_le).2 (MonoidHom.mem_ker.2 hc1)
    have hg1 : AlgEquiv.restrictNormal g L = 1 := MonoidHom.mem_ker.1 (hker hg)
    exact (AlgEquiv.restrictNormal_eq_one_iff L g).1 hg1 y hy
  have hcx : c x = x :=
    (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) c (Subgroup.mem_zpowers c)
  have key : ((τ * σ) * c) x = (τ * σ) x := by rw [AlgEquiv.mul_apply, hcx]
  rw [show (τ * σ) * c = σ * τ by rw [hc_def, mul_inv_cancel_left]] at key
  simpa [AlgEquiv.mul_apply] using key

end MaximalAbelian
