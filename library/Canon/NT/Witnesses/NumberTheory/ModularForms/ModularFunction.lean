import Canon.NumberTheory.ModularForms.ModularFunction
import Canon.NumberTheory.ModularForms.ModularFunction.Sanity
import Mathlib.NumberTheory.ModularForms.Discriminant

open UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm Manifold

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.ModularFunction

/-- A level-one slash-invariant form of weight `k` satisfies
`f(γz) = (cz + d)^k f(z)` for every `γ ∈ SL(2, ℤ)`. -/
theorem apply_smul_SL {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [SlashInvariantFormClass F 𝒮ℒ k]
    (f : F) (γ : SL(2, ℤ)) (z : ℍ) : f (γ • z) = denom γ z ^ k * f z := by
  have h : (f : ℍ → ℂ) ∣[k] γ = f :=
    SlashInvariantFormClass.slash_action_eq f (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩
  have hz := congrFun h z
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

/-- `E₄` is a modular form of weight `4` for `SL(2, ℤ)` (Milne, Definition 4.5; the Eisenstein
series of weight `4` in Milne's §4). -/
theorem isModularForm_E₄ : IsModularForm ⊤ 4 E₄ :=
  isModularForm_of_modularForm E₄

/-- `j = E₄³ / Δ` transforms with weight `0` under `SL(2, ℤ)`. -/
theorem jInvariant_smul (γ : SL(2, ℤ)) (z : ℍ) : jInvariant (γ • z) = jInvariant z := by
  have hE := apply_smul_SL E₄ γ z
  have hD := apply_smul_SL CuspForm.discriminant γ z
  simp only [CuspForm.coe_discriminant] at hD
  have hd : denom γ z ≠ 0 := denom_ne_zero γ z
  have hΔ : ModularForm.discriminant z ≠ 0 := discriminant_ne_zero z
  rw [jInvariant, jInvariant, hE, hD, mul_pow, ← zpow_natCast, ← zpow_mul,
    show (4 : ℤ) * ((3 : ℕ) : ℤ) = 12 by norm_num]
  exact mul_div_mul_left _ _ (zpow_ne_zero _ hd)

/-- `j = E₄³ / Δ` is a meromorphic modular form of weight `0` for `SL(2, ℤ)` which is not
holomorphic at `∞` (Milne §4: quotients of modular forms; `j` of p. 48ff). -/
theorem isMeromorphicModularForm_jInvariant : IsMeromorphicModularForm ⊤ 0 jInvariant := by
  have hj : jInvariant ∘ ofComplex = fun w =>
      ((E₄ : ℍ → ℂ) ∘ ofComplex) w ^ 3 /
        ((CuspForm.discriminant : ℍ → ℂ) ∘ ofComplex) w := rfl
  have hinv : ∀ γ : SL(2, ℤ), jInvariant ∣[(0 : ℤ)] γ = jInvariant := fun γ => by
    rw [slash_zero_SL]; exact funext (jInvariant_smul γ)
  refine ⟨?_, fun γ _ => hinv γ, fun α => ?_⟩
  · rw [hj]
    intro z hz
    exact ((analyticOnNhd E₄ z hz).pow 3).meromorphicAt.div
      (analyticOnNhd CuspForm.discriminant z hz).meromorphicAt
  · rw [hinv, cuspWidth_top, Nat.cast_one]
    have hper : Function.Periodic (jInvariant ∘ ofComplex) 1 := fun w => by
      rw [hj]; simp only [periodic E₄ w, periodic CuspForm.discriminant w]
    refine ⟨one_pos, hper, ?_⟩
    have hm : MeromorphicAt (fun q => cuspFunction 1 E₄ q ^ 3 /
        cuspFunction 1 CuspForm.discriminant q) 0 :=
      ((analyticAt_cuspFunction E₄).pow 3).meromorphicAt.div
        (analyticAt_cuspFunction CuspForm.discriminant).meromorphicAt
    refine hm.congr ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp only [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero 1 _ hq, hj]

/-- `j = E₄³ / Δ` is a modular function for `SL(2, ℤ)` (Milne p. 48, the modular function `j`
of level one), by Milne's characterisation of modular functions as weight-`0` meromorphic
modular forms. -/
theorem isModularFunction_jInvariant : IsModularFunction ⊤ jInvariant :=
  (isModularFunction_iff_isMeromorphicModularForm_zero ⊤ jInvariant).mpr
    isMeromorphicModularForm_jInvariant

end NT.Witnesses.NumberTheory.ModularForms.ModularFunction
