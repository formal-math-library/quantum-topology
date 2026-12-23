/-
A twist package of the Killing form that trivialises a given Drinfeld associator.
-/
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.DrinfeldCategory.BlockTwist
import Canon.QuantumGroup.UhDrinfeldJimboRibbon

/-!
# A twist that trivialises a given associator

A twist package can be changed so that its twist carries a given associator of `(g, τ)` to `1`
(`QuantumGroup.UhB.IsTwistPackageOp.exists_twistedAssociator_eq_one`).  So `U_h(𝔤)` in the
normalisation of the Killing form has such a package for every Drinfeld associator, with the
tensor `∑ e a ⊗ e a` of an orthonormal basis `e` of the Killing form
(`QuantumGroup.UhB.exists_isTwistPackageOp_killingParameter`).
-/

open PowerSeries UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumGroup

namespace UhB

universe u v

section Normalise

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type u} [CommRing k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} {g : Type v} [LieRing g] [LieAlgebra k g]

/-- **A twist package that trivialises a given associator.**  The isomorphism is kept. -/
theorem IsTwistPackageOp.exists_twistedAssociator_eq_one {τ : g ⊗[k] g}
    (hτ : LieAlgebra.IsSymmInvariantTensor k τ) {hC : C.IsFiniteType} {w : List I}
    {F₀ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    {ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)}
    (h : IsTwistPackageOp k C t g hC τ w F₀ ψ)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : LieAlgebra.IsAlgAssociator k g τ Φ) :
    ∃ F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      IsTwistPackageOp k C t g hC τ w F ψ ∧ twistedAssociator k g F⁻¹ Φ = 1 := by
  obtain ⟨G, -, hG0, hGε, hΦG, htw, hconj, hR⟩ :=
    exists_mul_twistedAssociator_eq_one hτ h.assoc hΦ
  refine ⟨F₀ * G, ⟨?_, fun i => ?_, ?_, fun x => ?_, ?_, h.counit⟩, htw⟩
  · rw [Units.val_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h.coeff_zero, hG0, one_mul]
  · rw [Units.val_mul, map_mul, h.counit_twist i, hGε i, one_mul]
  · rw [hΦG]
    exact hΦ
  · rw [hconj]
    exact h.comul x
  · rw [hR]
    exact h.rMatrix

end Normalise

section Killing

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type u} [Field K] [Algebra ℚ K]
  {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] {𝔥 : LieSubalgebra K 𝔤}
  (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I) (hb : ∀ i j, b.A i j = C.cartan j i)
  {n : ℕ} (e : Module.Basis (Fin n) K 𝔤)
  (he : ∀ p q, killingForm K 𝔤 (e p) (e q) = if p = q then 1 else 0)

omit [Algebra ℚ K] in
include he in
/-- The tensor of an orthonormal basis of the Killing form is symmetric and invariant. -/
theorem isSymmInvariantTensor_sum_tmul_self [LieAlgebra.IsKilling K 𝔤] :
    LieAlgebra.IsSymmInvariantTensor K (∑ a, e a ⊗ₜ[K] e a) := by
  have hB := LieAlgebra.bijective_of_nondegenerate
    (LieAlgebra.IsKilling.killingForm_nondegenerate K 𝔤)
  rw [← LieAlgebra.casimirTensor_eq_sum_tmul (killingForm K 𝔤) hB e e he]
  exact LieAlgebra.isSymmInvariantTensor_casimirTensor_of_isSymm _
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K 𝔤 𝔤))
    (LieModule.traceForm_lieInvariant K 𝔤 𝔤)

include hb he in
/-- **The twist package for a Drinfeld associator.**  For Chevalley generators `b` of a Lie
algebra of finite dimension with an indecomposable Cartan datum of finite type, an orthonormal
basis `e` of its Killing form and a Drinfeld associator `Φ`, the algebra `U_h(𝔤)` at the Killing
parameter has a twist package that is the identity on the generators modulo `h` and whose twist
carries the value of `Φ` at `t₁₂`, `t₂₃` to `1`, for `t = ∑ e a ⊗ e a`. -/
theorem exists_isTwistPackageOp_killingParameter (hC : C.IsFiniteType)
    (hC' : C.IsIndecomposable) {w : List I} (hw : C.IsLongestWord w) (i : I)
    {Φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator 1 Φ) :
    ∃ (F : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K 𝔤))ˣ)
      (ψ : UhB K C (killingParameter b C i) ≃ₐ[K⟦X⟧]
        Hadic.FormalSeries (UniversalEnvelopingAlgebra K 𝔤)),
      IsTwistPackageOp K C (killingParameter b C i) 𝔤 hC (∑ a, e a ⊗ₜ[K] e a) w F ψ ∧
      twistedAssociator K 𝔤 F⁻¹ (Associator.eval Φ (legPair K 𝔤 3 0 1 (∑ a, e a ⊗ₜ[K] e a))
        (legPair K 𝔤 3 1 2 (∑ a, e a ⊗ₜ[K] e a))) = 1 ∧
      (∀ j, constantCoeff (Hadic.FormalSeries.toPowerSeries
        (ψ (UhB.E K C (killingParameter b C i) j))) = UniversalEnvelopingAlgebra.ι K (b.e j)) ∧
      (∀ j, constantCoeff (Hadic.FormalSeries.toPowerSeries
        (ψ (UhB.F K C (killingParameter b C i) j))) = UniversalEnvelopingAlgebra.ι K (b.f j)) ∧
      ∀ j, constantCoeff (Hadic.FormalSeries.toPowerSeries
        (ψ (UhB.H K C (killingParameter b C i) j))) = UniversalEnvelopingAlgebra.ι K (b.h j) := by
  have : CharZero K := algebraRat.charZero K
  have : LieAlgebra.IsKilling K 𝔤 := b.isKilling C hb hC
  have hB := LieAlgebra.bijective_of_nondegenerate
    (LieAlgebra.IsKilling.killingForm_nondegenerate K 𝔤)
  have hτ := isSymmInvariantTensor_sum_tmul_self e he
  obtain ⟨F, ψ, h, hE, hF, hH⟩ := exists_isTwistPackageOp_of_rat C hC b hb (killingForm K 𝔤) hB
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K 𝔤 𝔤))
    (LieModule.traceForm_lieInvariant K 𝔤 𝔤)
    (((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹)
    (fun j => KillingRibbon.killingForm_mul_inv_mul_d b C hb hC' i j)
    (isUnit_iff_ne_zero.mpr (KillingRibbon.inv_d_mul_killingForm_ne_zero b C i)) w hw
    (isUniversalRMatrix_quasi_mul_cartan_rat C hC hw)
  rw [LieAlgebra.casimirTensor_eq_sum_tmul (killingForm K 𝔤) hB e e he] at h
  obtain ⟨F', h', htw⟩ := h.exists_twistedAssociator_eq_one hτ
    (Associator.IsDrinfeldAssociator.isAlgAssociator_eval hΦ hτ)
  exact ⟨F', ψ, h', htw, hE, hF, hH⟩

end Killing

end UhB

end QuantumGroup
