import Canon.NumberTheory.ModularForms.ModularCurve.LevelN
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

open Matrix Filter Topology UpperHalfPlane
open scoped MatrixGroups CongruenceSubgroup

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.ModularCurve.LevelN

/-- The Klein `j`-invariant `j(z) = E₄(z)³ / Δ(z)`, with `E₄` the normalised Eisenstein series of
weight `4` and `Δ = η²⁴` the discriminant; `j = q⁻¹ + 744 + ⋯`. -/
def kleinJ (z : ℍ) : ℂ :=
  ModularForm.E₄ z ^ 3 / CuspForm.discriminant z

lemma kleinJ_smul (γ : SL(2, ℤ)) (z : ℍ) : kleinJ (γ • z) = kleinJ z := by
  have hγ : SpecialLinearGroup.mapGL ℝ γ ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have h4 := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hγ z
  have h12 := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ z
  have hd := denom_ne_zero (SpecialLinearGroup.mapGL ℝ γ) z
  unfold kleinJ
  change ModularForm.E₄ (SpecialLinearGroup.mapGL ℝ γ • z) ^ 3 /
      CuspForm.discriminant (SpecialLinearGroup.mapGL ℝ γ • z) = _
  have h43 : denom (SpecialLinearGroup.mapGL ℝ γ) z ^ (12 : ℤ) =
      (denom (SpecialLinearGroup.mapGL ℝ γ) z ^ (4 : ℤ)) ^ 3 := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
    norm_num
  rw [h4, h12, h43, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (zpow_ne_zero _ hd))

lemma meromorphicOn_kleinJ :
    MeromorphicOn (kleinJ ∘ ofComplex) {z : ℂ | 0 < z.im} := by
  have hE := (UpperHalfPlane.mdifferentiable_iff.mp
    (ModularFormClass.holo ModularForm.E₄)).analyticOnNhd isOpen_upperHalfPlaneSet
  have hΔ := (UpperHalfPlane.mdifferentiable_iff.mp
    (ModularFormClass.holo CuspForm.discriminant)).analyticOnNhd isOpen_upperHalfPlaneSet
  intro z hz
  exact ((hE z hz).meromorphicAt.pow 3).div (hΔ z hz).meromorphicAt

/-- The Klein `j`-invariant `E₄³ / Δ` is a modular function of level `1`: it is meromorphic
(indeed holomorphic) on `ℍ`, `SL(2, ℤ)`-invariant, and `j = q⁻¹ + 744 + ⋯` has a simple pole at
the cusp. Catalogue: nt-def-modular-function. -/
theorem kleinJ_isModularFunction : UpperHalfPlane.IsModularFunction 1 kleinJ where
  meromorphicOn := meromorphicOn_kleinJ
  smul_eq γ _ z := kleinJ_smul γ z
  meromorphicAt_cusp g := by
    have h1 : (1 : ℝ) ∈ (𝒮ℒ).strictPeriods := by simp
    have hE := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos h1
    have hΔ := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos h1
    refine ((hE.meromorphicAt.pow 3).div hΔ.meromorphicAt).congr ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp only [Nat.cast_one, kleinJ_smul, Pi.div_apply, Pi.pow_apply, cuspFunction,
      Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq, Function.comp_apply]
    rfl

end NT.Witnesses.NumberTheory.ModularForms.ModularCurve.LevelN
