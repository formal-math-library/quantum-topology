import Canon.AlgebraicGeometry.Variety.Descent
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial TensorProduct

namespace NT.Witnesses.AlgebraicGeometry.Variety.Descent

section Model

variable {k₀ k A B : Type u} [Field k₀] [Field k] [Algebra k₀ k] [CommRing A] [Algebra k₀ A]
  [CommRing B] [Algebra k B]

/-- Milne's model: if `B ≅ k ⊗_{k₀} A` as `k`-algebras, then `Spec A` (over `k₀`) is a model of
`Spec B` (over `k`) over `k₀`, via `Spec A ×_{k₀} k ≅ Spec (A ⊗_{k₀} k) ≅ Spec B`. -/
noncomputable def modelOfAlgEquiv (e : B ≃ₐ[k] k ⊗[k₀] A) :
    Scheme.Model k₀ (Spec.map (CommRingCat.ofHom (algebraMap k B))) where
  X₀ := Spec (.of A)
  f₀ := Spec.map (CommRingCat.ofHom (algebraMap k₀ A))
  iso := Over.isoMk (pullbackSpecIso k₀ A k ≪≫ Scheme.Spec.mapIso
      (e.toRingEquiv.trans (Algebra.TensorProduct.comm k₀ k A).toRingEquiv).toCommRingCatIso.op)
    (by
      dsimp
      rw [Category.assoc, ← Spec.map_comp, ← pullbackSpecIso_hom_snd]
      congr 2
      ext c
      simp [Algebra.TensorProduct.comm_tmul])

/-- The affine line `𝔸¹_ℝ = Spec ℝ[X]` is a model over `ℝ` of the affine line
`𝔸¹_ℂ = Spec ℂ[X]`, via `ℂ[X] ≅ ℂ ⊗_ℝ ℝ[X]` (Milne, Modular functions and modular forms,
p. 92: `X₀ = Specm A`, `X = Specm (k ⊗_{k₀} A)`, with `k₀ = ℝ`, `A = ℝ[X]`). -/
noncomputable def modelAffineLineComplexOverReal :
    Scheme.Model ℝ (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) :=
  modelOfAlgEquiv (polyEquivTensor' ℝ ℂ)

/-- The underlying scheme of the model is `Spec ℝ[X]`. -/
theorem modelAffineLineComplexOverReal_X₀ :
    modelAffineLineComplexOverReal.X₀ = Spec (.of ℝ[X]) := rfl

end Model

section CrossedHom

attribute [local instance] Units.mulDistribMulActionRight

/-- The principal crossed homomorphism `σ ↦ α⁻¹ · σ(α)` of an element `α` of a group with a
discrete topological group acting on it. -/
def principal {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Group A]
    [MulDistribMulAction Γ A] (α : A) : ContinuousCrossedHom Γ A where
  toFun σ := α⁻¹ * σ • α
  map_mul' σ τ := by
    rw [smul_mul', smul_inv', mul_smul]
    group
  isLocallyConstant' := IsLocallyConstant.of_discrete _

/-- The crossed homomorphism `Gal(ℂ/ℝ) → ℂˣ`, `σ ↦ i⁻¹ σ(i)`, for the Galois action of
`Gal(ℂ/ℝ)` (discrete Krull topology) on `ℂˣ`: the principal cocycle of `i`. -/
noncomputable def galComplexRealUnits : ContinuousCrossedHom (ℂ ≃ₐ[ℝ] ℂ) ℂˣ :=
  principal (Units.mk0 Complex.I Complex.I_ne_zero)

/-- The crossed homomorphism `galComplexRealUnits` sends complex conjugation to `-1`; in
particular it is not the trivial crossed homomorphism. -/
theorem galComplexRealUnits_conj :
    (galComplexRealUnits.toFun Complex.conjAe : ℂ) = -1 := by
  simp [galComplexRealUnits, principal, Complex.conjAe_coe]

end CrossedHom

end NT.Witnesses.AlgebraicGeometry.Variety.Descent

