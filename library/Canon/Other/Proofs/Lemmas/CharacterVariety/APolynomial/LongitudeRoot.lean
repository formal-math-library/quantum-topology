import Canon.Other.Proofs.CharacterVariety.APolynomial
import Canon.Other.Proofs.Lemmas.CharacterVariety.UnknotPeriphery
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Order
import Mathlib.Algebra.Category.Grp.Injective

/-!
# The factor `L - 1` of the A-polynomial

The meridian of a knot has infinite order in first homology, so diagonal representations give it
every eigenvalue while they send a null-homologous longitude to the identity.
-/

noncomputable section

open scoped MatrixGroups
open Polynomial Matrix Canon.CharacterVariety Canon.UnknotPeriphery

namespace Canon.LongitudeRoot

/-- In a Seifert-framed tube about a knot `L - 1` divides each A-polynomial. -/
theorem sub_one_dvd {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hS : IsSeifertFramed τ)
    {A : ℂ[X][X]} (hA : IsAPolynomialOf hτ.meridianClass hτ.longitudeClass A) : X - 1 ∣ A := by
  have hp : Prime (X - 1 : ℂ[X][X]) := by simpa using prime_X_sub_C (1 : ℂ[X])
  have hn : ¬ (X - 1 : ℂ[X][X]) ∣ X * C X := fun hd => by
    have := evalEval_dvd (1 : ℂ) 1 hd
    simp [evalEval_C] at this
  refine (hA.2.2.2.1 _ hp.irreducible hn).2 fun x hx p hzero => hzero x ?_
  obtain ⟨l, m⟩ := x
  obtain ⟨-, hm, hl⟩ := hx
  have hl1 : l = 1 := by simpa [sub_eq_zero] using hl
  subst hl1
  let μ := hτ.meridianClass
  have hpow : ∀ k : ℤ,
      (torusBaseClass 1 0 : FundamentalGroup Torus 1) ^ k = torusBaseClass k 0 := by
    have h0 : (torusBaseClass 0 0 : FundamentalGroup Torus 1) = 1 :=
      mul_eq_left.1 (show torusBaseClass 0 0 * torusBaseClass 0 0 = _ from
        (torusBaseClass_mul 0 0 0 0).trans (by rw [add_zero]))
    intro k
    induction k using Int.induction_on with
    | zero => rw [zpow_zero, h0]
    | succ i ih => rw [zpow_add_one, ih, torusBaseClass_mul, add_zero]
    | pred i ih =>
      have hinv : (torusBaseClass 1 0 : FundamentalGroup Torus 1)⁻¹ = torusBaseClass (-1) 0 :=
        inv_eq_of_mul_eq_one_right (by rw [torusBaseClass_mul, ← h0]; rfl)
      rw [zpow_sub_one, ih, hinv, torusBaseClass_mul, add_zero, sub_eq_add_neg]
  have hne : ∀ k : ℤ, k ≠ 0 → abelianizedClass (μ ^ k) ≠ 0 := fun k hk e => by
    refine hτ.not_isNullHomologousCurve_meridianPower hk ?_
    have hb : hτ.torusToCompl 1 = hτ.meridianPower k 1 :=
      congrArg hτ.torusToCompl (show (1 : Torus) = (1, (1 : Circle) ^ k) by simp [Prod.ext_iff])
    have e1 := mapOfEq_torusBaseClass hτ.torusToCompl (hτ.meridianPower k) k 0
      (fun z => by simp [IsTube.meridianPower, torusCurve]) hb
    have e2 := mapOfEq_torusBaseClass hτ.torusToCompl hτ.meridianLoop 1 0
      (fun z => by simp [IsTube.meridianLoop, torusCurve]) rfl
    have key : ∀ y (hy : hτ.torusToCompl 1 = y),
        abelianizedClass (FundamentalGroup.mapOfEq hτ.torusToCompl hy (torusBaseClass k 0)) = 0 :=
          by
      rintro y rfl
      rw [← hpow k, map_zpow]
      exact (congrArg (fun g => abelianizedClass (g ^ k)) e2).trans e
    exact (congrArg abelianizedClass e1).symm.trans (key _ hb)
  let _ : DivisibleBy ℂ ℤ :=
    { div := fun a n => a / n
      div_zero := fun a => by simp
      div_cancel := fun {n} a hn => by
        rw [zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hn)] }
  let f := LinearMap.toSpanSingleton ℤ
    (AbelianizedFundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1))) (abelianizedClass μ)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun k hk => by
    by_contra hk0
    refine hne k hk0 ?_
    rw [abelianizedClass, map_zpow]
    exact hk
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible ℂ).extension_property f hf
    (LinearMap.toSpanSingleton ℤ ℂ 1)
  obtain ⟨D, hD⟩ := exists_hom_exp
  let ρ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* SL(2, ℂ) :=
    D.comp (MonoidHom.mk' (fun g => Multiplicative.ofAdd (Complex.log m * φ (abelianizedClass g)))
      fun a b => by
        rw [show abelianizedClass (a * b) = abelianizedClass a + abelianizedClass b from
          congrArg Additive.ofMul (map_mul _ a b), map_add, mul_add, ofAdd_add])
  have hμ : φ (abelianizedClass μ) = 1 := by simpa [f] using LinearMap.congr_fun hφ 1
  obtain ⟨_, hnull⟩ := hS
  have hlam : φ (abelianizedClass hτ.longitudeClass) = 0 :=
    (congrArg φ hnull).trans (map_zero φ)
  refine ⟨ρ, ![1, 0], by simp, ?_, ?_⟩
  · simp only [ρ, MonoidHom.comp_apply, MonoidHom.mk'_apply, hD, toAdd_ofAdd, hlam]
    ext i; fin_cases i <;> simp
  · simp only [ρ, MonoidHom.comp_apply, MonoidHom.mk'_apply, hD, toAdd_ofAdd,
      show φ (abelianizedClass hτ.meridianClass) = 1 from hμ]
    ext i; fin_cases i <;> simp [Complex.exp_log hm]

end Canon.LongitudeRoot

end
