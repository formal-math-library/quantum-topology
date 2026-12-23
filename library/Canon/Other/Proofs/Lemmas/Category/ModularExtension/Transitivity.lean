import Canon.Other.Proofs.Lemmas.Category.ModularExtension.ChargeInvariance
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingCharge
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingTorsor

/-!
# Sixteen extensions from the central charge

If the central charges of two unitary minimal modular extensions of a super-modular category
differ by a sixteenth root of unity and determine the extension, and unitary extensions can be
stacked with those of super vector spaces, then there are exactly sixteen classes of them as soon
as one exists.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u v' u'

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]
  {E : Type u'} [Category.{v'} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [IsFusionCategory ℂ E]

/-- Sixteen classes of unitary extensions from stacking, the ratios of central charges and their
completeness. -/
theorem MinimalModularExtension.card_unitaryMext_eq_sixteen_of_charge
    (hex : ∀ θ : ℂ, θ ^ 16 = 1 → ∃ N : MinimalModularExtension E, N.IsUnitaryExtension ∧
      (letI := N.ribbon; multiplicativeCentralCharge N.carrier) = θ)
    (hstack : ∀ (M : {M : MinimalModularExtension B // M.IsUnitaryExtension})
      (N : {M : MinimalModularExtension E // M.IsUnitaryExtension}),
      ∃ P : {M : MinimalModularExtension B // M.IsUnitaryExtension}, M.1.IsStacking N.1 P.1)
    (hratio : ∀ M M' : {M : MinimalModularExtension B // M.IsUnitaryExtension},
      letI := M.1.ribbon; letI := M'.1.ribbon
      ∃ θ : ℂ, θ ^ 16 = 1 ∧ multiplicativeCentralCharge M'.1.carrier =
        θ * multiplicativeCentralCharge M.1.carrier)
    (hcomplete : ∀ M M' : {M : MinimalModularExtension B // M.IsUnitaryExtension},
      (letI := M'.1.ribbon; multiplicativeCentralCharge M'.1.carrier) =
        (letI := M.1.ribbon; multiplicativeCentralCharge M.1.carrier) → M'.1.IsEquivalent M.1)
    (hext : ∃ M : MinimalModularExtension B, M.IsUnitaryExtension) :
    Nat.card (UnitaryMext B) = 16 := by
  classical
  obtain ⟨M₀, hM₀⟩ := hext
  let ξ : {M : MinimalModularExtension B // M.IsUnitaryExtension} → ℂ := fun M =>
    letI := M.1.ribbon
    multiplicativeCentralCharge M.1.carrier
  have hξ₀ : ξ ⟨M₀, hM₀⟩ ≠ 0 := M₀.multiplicativeCentralCharge_ne_zero hM₀.2
  let φ : {M : MinimalModularExtension B // M.IsUnitaryExtension} → rootsOfUnity 16 ℂ := fun M =>
    rootsOfUnity.mkOfPowEq (ξ M / ξ ⟨M₀, hM₀⟩) (by
      obtain ⟨θ, hθ, h⟩ := hratio ⟨M₀, hM₀⟩ M
      simp only [ξ, h, mul_div_assoc, div_self (show _ ≠ (0 : ℂ) from hξ₀), mul_one, hθ])
  have hφ : ∀ M, ((φ M : ℂˣ) : ℂ) = ξ M / ξ ⟨M₀, hM₀⟩ := fun M => rfl
  let Φ : UnitaryMext B → rootsOfUnity 16 ℂ := Quotient.lift φ fun M N h =>
    Subtype.ext (Units.ext (congrArg (· / ξ ⟨M₀, hM₀⟩)
      (MinimalModularExtension.IsEquivalent.multiplicativeCentralCharge_eq h M.2.2 N.2.2)))
  have hΦ : Function.Bijective Φ := by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨M⟩ ⟨N⟩ h
      refine Quotient.sound (hcomplete N M ?_)
      exact (div_left_inj' hξ₀).1 (congrArg (fun z : rootsOfUnity 16 ℂ => ((z : ℂˣ) : ℂ)) h)
    · obtain ⟨N, hN, hNz⟩ := hex ((z : ℂˣ) : ℂ) (by
        rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 z.2, Units.val_one])
      obtain ⟨P, hP⟩ := hstack ⟨M₀, hM₀⟩ ⟨N, hN⟩
      refine ⟨Quotient.mk _ P, Subtype.ext (Units.ext ?_)⟩
      change ξ P / ξ ⟨M₀, hM₀⟩ = _
      rw [div_eq_iff hξ₀, ← hNz, mul_comm]
      exact hP.multiplicativeCentralCharge_eq hM₀.2 hN.2 P.2.2
  rw [Nat.card_congr (Equiv.ofBijective Φ hΦ), HasEnoughRootsOfUnity.natCard_rootsOfUnity]

end Canon
