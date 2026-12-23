import Canon.NumberTheory.ModularForms.SlashAction
import Canon.NumberTheory.ModularForms.SlashAction.Sanity
import Mathlib.NumberTheory.ModularForms.Discriminant

open UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm Manifold

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.SlashAction

/-- A level-one slash-invariant form of weight `k` is invariant under `∣[k] γ`. -/
theorem slash_SL {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [SlashInvariantFormClass F 𝒮ℒ k]
    (f : F) (γ : SL(2, ℤ)) : (f : ℍ → ℂ) ∣[k] γ = f :=
  SlashInvariantFormClass.slash_action_eq f (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩

/-- A level-one slash-invariant form of weight `k` satisfies
`f(γz) = (cz + d)^k f(z)` for every `γ ∈ SL(2, ℤ)`. -/
theorem apply_smul_SL {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [SlashInvariantFormClass F 𝒮ℒ k]
    (f : F) (γ : SL(2, ℤ)) (z : ℍ) : f (γ • z) = denom γ z ^ k * f z := by
  have hz := congrFun (slash_SL f γ) z
  rw [ModularForm.SL_slash_apply] at hz
  have hd : denom γ z ^ k ≠ 0 := zpow_ne_zero _ (denom_ne_zero γ z)
  rw [← hz, zpow_neg]
  field_simp

/-- A level-one modular form has a cusp function analytic at `0` (period `1`). -/
theorem analyticAt_cuspFunction {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}
    [ModularFormClass F 𝒮ℒ k] (f : F) : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL

/-- A level-one modular form is `1`-periodic. -/
theorem periodic {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [ModularFormClass F 𝒮ℒ k] (f : F) :
    Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) 1 :=
  SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL

/-- A level-one modular form, composed with `ofComplex`, is analytic on `Im z > 0`. -/
theorem analyticOnNhd {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [ModularFormClass F 𝒮ℒ k] (f : F) :
    AnalyticOnNhd ℂ ((f : ℍ → ℂ) ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).analyticOnNhd
    isOpen_upperHalfPlaneSet

/-- The Eisenstein series `E₄ = 1 + 240 Σ σ₃(n) qⁿ` of weight `4` and level one. -/
def E₄ : ModularForm 𝒮ℒ 4 := ModularForm.E (k := 4) (by norm_num)

/-- Klein's `j`-invariant `j = E₄³ / Δ`, a function on `ℍ` with a simple pole at `∞`. -/
def jInvariant (z : ℍ) : ℂ := E₄ z ^ 3 / ModularForm.discriminant z

/-- The Eisenstein series `E₄` is weakly modular of weight `4` for `SL(2, ℤ)` (Stein §1.1–1.2:
the Eisenstein series of weight `4` of level one). -/
theorem isWeaklyModular_top_E₄ : IsWeaklyModular ⊤ 4 E₄ :=
  ⟨fun z hz => (analyticOnNhd E₄ z hz).meromorphicAt, fun γ _ => slash_SL E₄ γ⟩

/-- The Eisenstein series `E₄` is weakly modular of weight `4` of level one in Stein's pointwise
form (Stein, Definition 1.4). -/
theorem isLevelOneWeaklyModular_E₄ : IsLevelOneWeaklyModular 4 E₄ :=
  (isLevelOneWeaklyModular_iff 4 E₄).mpr isWeaklyModular_top_E₄

/-- `E₄` is `1`-periodic with cusp function analytic at `0`. -/
theorem isMeromorphicAtImInfty_E₄ : IsMeromorphicAtImInfty 1 E₄ :=
  ⟨one_pos, periodic E₄, (analyticAt_cuspFunction E₄).meromorphicAt⟩

/-- The Eisenstein series `E₄` is holomorphic at `∞` for the period `1`: its cusp function is
analytic at `q = 0`, so its `q`-expansion has no negative powers. -/
theorem isHolomorphicAtImInfty_E₄ : IsHolomorphicAtImInfty 1 E₄ :=
  ⟨isMeromorphicAtImInfty_E₄, (analyticAt_cuspFunction E₄).meromorphicOrderAt_nonneg⟩

/-- `j = E₄³ / Δ` transforms with weight `0` under `SL(2, ℤ)`. -/
theorem jInvariant_smul (γ : SL(2, ℤ)) (z : ℍ) : jInvariant (γ • z) = jInvariant z := by
  have hE := apply_smul_SL E₄ γ z
  have hD := apply_smul_SL CuspForm.discriminant γ z
  simp only [CuspForm.coe_discriminant] at hD
  have hd : denom γ z ≠ 0 := denom_ne_zero γ z
  rw [jInvariant, jInvariant, hE, hD, mul_pow, ← zpow_natCast, ← zpow_mul,
    show (4 : ℤ) * ((3 : ℕ) : ℤ) = 12 by norm_num]
  exact mul_div_mul_left _ _ (zpow_ne_zero _ hd)

theorem jInvariant_comp_ofComplex : jInvariant ∘ ofComplex = fun w =>
    ((E₄ : ℍ → ℂ) ∘ ofComplex) w ^ 3 / ((CuspForm.discriminant : ℍ → ℂ) ∘ ofComplex) w :=
  rfl

/-- Klein's `j = E₄³ / Δ` is meromorphic at `∞` for the period `1`: it is `1`-periodic and its
function on the disc is `F(q)³ / D(q)` with `F, D` analytic at `0` (a simple pole at `q = 0`). -/
theorem isMeromorphicAtImInfty_jInvariant : IsMeromorphicAtImInfty 1 jInvariant := by
  refine ⟨one_pos, fun w => ?_, ?_⟩
  · rw [jInvariant_comp_ofComplex]
    exact congrArg₂ (· ^ 3 / ·) (periodic E₄ w) (periodic CuspForm.discriminant w)
  · have hm : MeromorphicAt (fun q => cuspFunction 1 E₄ q ^ 3 /
        cuspFunction 1 CuspForm.discriminant q) 0 :=
      ((analyticAt_cuspFunction E₄).pow 3).meromorphicAt.div
        (analyticAt_cuspFunction CuspForm.discriminant).meromorphicAt
    refine hm.congr ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp only [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero 1 _ hq,
      jInvariant_comp_ofComplex]

/-- Klein's `j = E₄³ / Δ` is a modular function of weight `0` of level one (Stein,
Definition 1.5; `j` is Stein's example of a modular function of weight `0`). -/
theorem isLevelOneModularFunction_jInvariant : IsLevelOneModularFunction 0 jInvariant := by
  refine ⟨⟨?_, fun γ z => ?_⟩, isMeromorphicAtImInfty_jInvariant⟩
  · rw [jInvariant_comp_ofComplex]
    intro z hz
    exact ((analyticOnNhd E₄ z hz).pow 3).meromorphicAt.div
      (analyticOnNhd CuspForm.discriminant z hz).meromorphicAt
  · rw [jInvariant_smul]
    simp

end NT.Witnesses.NumberTheory.ModularForms.SlashAction

