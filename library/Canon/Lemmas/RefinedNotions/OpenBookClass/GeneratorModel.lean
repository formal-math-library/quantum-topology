/-
The value of a map at the homogeneous generator of an infinite cyclic plus group.
-/
import Batteries.Tactic.OpenPrivate
import Canon.HeegaardFloer.ContactClass
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.RefinedNotions.OpenBookClass.GeneratorImage
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.HomogeneousGenerator

/-!
# The value at the homogeneous generator

The plus homology over the integers is infinite cyclic, and the hat differential is one of a stepped
pair.  Then a map that sends the leading cycle to a generator, up to sign and boundaries, sends the
homogeneous class over a generator of the plus homology to the class of that generator, up to sign.

## Main result

* `RefinedNotions.IsStepped.exists_isGeneratorClass`: the value.
-/

open Finsupp HeegaardFloer HeegaardFloer.AnalyticDiagram HeegaardFloer.PolynomialHomology
open FloerAnalysis FurtherProofs.ContactClass
open scoped Polynomial

open private FlavourLevels.commute_hat_plus
  from Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

noncomputable section

namespace RefinedNotions

variable {G Y : Type*} [Finite G] {κ : G → G → ℤ → ℤ} {κ' : Y → Y → ℤ → ℤ} {f : G → Y → ℤ → ℤ}
  {deg : G → ℤ} {s : ℤ} {p q : G × Flavour.hat.levels}
  {B : (G × Flavour.hat.levels →₀ ℤ) →ₗ[ℤ] (G × Flavour.hat.levels →₀ ℤ)} {y : Y} {η : ℤˣ}
  {r : G → G → Prop} {a : levelHomology κ Flavour.hat.levels}
  {m : levelHomology κ Flavour.hat.levels →ₗ[ℤ[X]] levelHomology κ' Flavour.hat.levels}

/-- **The value at the homogeneous generator.** -/
theorem IsStepped.exists_isGeneratorClass
    (h : IsStepped (levelDifferential κ Flavour.hat.levels) B (fun x => deg x.1) s p q) (hs : 3 ≤ s)
    (himg : ∀ x, levelDifferential κ Flavour.hat.levels x = 0 → IsLed (fun x => deg x.1) s p x →
      ∃ b, levelMap f Flavour.hat.levels x =
        single (y, ⟨0, rfl⟩) (η : ℤ) + levelDifferential κ' Flavour.hat.levels b)
    (hneg : ∀ x y n, n < 0 → κ x y n = 0)
    (hsq : levelDifferential κ Flavour.plus.levels ∘ₗ levelDifferential κ Flavour.plus.levels = 0)
    (hdeg : ∀ x y n, κ x y n ≠ 0 → deg y ≡ deg x + 2 * n - 1 [ZMOD s])
    (e : levelHomology κ Flavour.plus.levels ≃+ ℤ) (hr : ∀ x y, r x y → deg y ≡ deg x [ZMOD s])
    (ha : IsHomogeneousGenerator.model κ r a)
    (hm : InducesOnHomology (levelMap f Flavour.hat.levels) m)
    (hy : levelDifferential κ' Flavour.hat.levels (single (y, ⟨0, rfl⟩) 1) = 0) :
    ∃ b, IsGeneratorClass y b ∧ (m a = b ∨ m a = -b) := by
  have hcomm := FlavourLevels.commute_hat_plus (R := ℤ) hneg
  obtain ⟨g, hg⟩ := exists_isFreeGenerator hcomm.2 e
  obtain ⟨t, ht, rfl, hrt, u, b, hb⟩ := (model_iff hneg hg).1 ha
  obtain ⟨e₀, he₀⟩ : ∃ e₀, ∀ x, t x ≠ 0 → deg x.1 ≡ e₀ [ZMOD s] := by
    by_cases h0 : ∃ x, t x ≠ 0
    · obtain ⟨x, hx⟩ := h0
      exact ⟨deg x.1, fun z hz => hr _ _ (hrt x (mem_support_iff.2 hx) z (mem_support_iff.2 hz))⟩
    · exact ⟨0, fun x hx => (h0 ⟨x, hx⟩).elim⟩
  have hu : (u : ℤ) * u = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  obtain ⟨v, b', hb'⟩ := h.exists_unit_apply_eq hs (fun x => (LinearMap.congr_fun hm.1 x)) himg hneg
    (LinearMap.congr_fun hsq) hdeg ht he₀ (fun w hw => by
      obtain ⟨n, b₁, hb₁⟩ := hg.exists_eq w hw
      refine ⟨n * u, b₁ - (n * u : ℤ) • b, ?_⟩
      change w = (n * u : ℤ) • hatPlus G t +
        levelDifferential κ Flavour.plus.levels (b₁ - (n * u : ℤ) • b)
      rw [map_sub, map_zsmul, hb, hb₁, smul_sub, smul_smul, mul_assoc, hu, mul_one]
      abel) fun k b₁ hb₁ => by
      refine (mul_eq_zero.1 (hg.eq_zero (n := k * u) (b := b₁ - k • b) ?_)).resolve_right u.ne_zero
      replace hb₁ : k • hatPlus G t = levelDifferential κ Flavour.plus.levels b₁ := hb₁
      rw [map_sub, map_zsmul, hb, ← hb₁, smul_sub, smul_smul]
      abel
  -- its image
  have hc := ContactCurves.CobordismReduction.commute_lowerLevel_hat κ'
  obtain ⟨_, hmt⟩ := hm.2.2 t ((mem_stableCycles hcomm.1).2 ht)
  have hft : levelDifferential κ' Flavour.hat.levels (levelMap f Flavour.hat.levels t) = 0 := by
    rw [← LinearMap.comp_apply, ← hm.1, LinearMap.comp_apply, ht, map_zero]
  refine ⟨cycleClass hc _ hy, ⟨_, rfl⟩, ?_⟩
  replace hmt : m (cycleClass hcomm.1 t ht) = cycleClass hc _ hft := hmt
  rw [hmt]
  rcases Int.units_eq_one_or v with rfl | rfl
  · exact Or.inl (cycleClass_eq hc ⟨b', by rw [hb', Units.val_one, add_sub_cancel_left]⟩)
  · refine Or.inr (eq_neg_of_add_eq_zero_left ((FloerAnalysis.PolynomialHomology.cycleClass_add hc
      _ _ hft hy).symm.trans ((cycleClass_eq_zero hc).2 ⟨b', ?_⟩)))
    rw [hb', Units.val_neg, Units.val_one, single_neg]
    abel

end RefinedNotions

end
