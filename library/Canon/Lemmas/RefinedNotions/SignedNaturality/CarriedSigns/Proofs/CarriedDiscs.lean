/-
Signed numbers of discs of two pairs of families of circles that are carried to each other.
-/
import Canon.Lemmas.FurtherTheory.PathOverInterval
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.CarriedPairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule

/-!
# Carried numbers of discs

A biholomorphism of surfaces that carries two families of circles and a path of almost complex
structures to others carries the rigid discs.  Their signed numbers change by the carried signs of
the generators.

## Main results

* `RefinedNotions.SignedNaturality.HasCarriedSigns.discCount_eq`: the numbers of discs.
-/

open Set HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Sutured (unparametrizedModuli_classImage)
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Gen Disc)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Weights that correspond up to one sign have the same sums up to this sign. -/
theorem levelCount_eq_mul {T T' : Type*} (e : T ≃ T') {w : T → ℤ} {w' : T' → ℤ}
    {P : T → ℤ → Prop} {P' : T' → ℤ → Prop} {n : ℤ} (ε : ℤˣ)
    (hw : ∀ t, P t n → w' (e t) = ε * w t) (hP : ∀ t, P' (e t) n ↔ P t n) :
    levelCount w' P' n = ε * levelCount w P n := by
  have h : levelCount w' P' n = ∑ᶠ t : {t // P t n}, ε * w t.1 :=
    (finsum_eq_of_bijective (e.subtypeEquiv fun t => (hP t).symm) (Equiv.bijective _)
      fun t => (hw t.1 t.2).symm).symm
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [FloerTheory.SignedRectangles.levelCount] using h
  · simpa [FloerTheory.SignedRectangles.levelCount, finsum_neg_distrib] using h

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']

/-- The rigid discs and their images. -/
def CarriesCircles.discEquiv {d : ℕ} {τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Circle → S}
    {a' b' : Fin d → Circle → S'} (ha : CarriesCircles τ a a') (hb : CarriesCircles τ b b')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hJ : EqOn (pullbackPath (realDiffeomorph (Transport.symMap τ)) J') J (Icc 0 1))
    (x y : Gen a b) : Disc a b J x y ≃ Disc a' b' J' (ha.gen hb x) (ha.gen hb y) :=
  Equiv.sigmaCongr ((ha.cls hb x y).subtypeEquiv fun φ => by
    obtain ⟨π, h⟩ := ha
    obtain ⟨ρ, h'⟩ := hb
    exact (Transport.isMaslovIndex_classMap_iff h h' φ 1).symm)
    fun φ => (Equiv.Set.congr (compEquiv (realDiffeomorph (Transport.symMap τ)))).subtypeEquiv
      fun O => Iff.symm <| (iff_of_eq (congrArg (_ ∈ ·) (unparametrizedModuli_classImage
        ha.image_torus hb.image_torus (intertwines_pullbackPath _ J') φ.1))).trans <|
          (image_injective.2 (compEquiv _).injective).mem_set_image.trans <| iff_of_eq <|
            congrArg (O ∈ ·) (FurtherTheory.unparametrizedModuli_congr hJ _ _ _ _ _)

/-- **The numbers of discs** are carried with the signs. -/
theorem HasCarriedSigns.discCount_eq {d d' : ℕ} {a b : Fin d → Circle → S}
    {a' b' : Fin d' → Circle → S'} {χ : ClassCharacter S d} {χ' : ClassCharacter S' d'} {h : S → S'}
    {ε : Gen a b → ℤˣ} (H : HasCarriedSigns h a b χ ε a' b' χ')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')}
    (hJ : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    (hJ' : IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J') (hi : IntertwinesPaths h J J')
    {x y : Gen a b} {x' y' : Gen a' b'} (hx : Carries h x.1 x'.1) (hy : Carries h y.1 y'.1) {w : S}
    {w' : S'} (hw : h w = w') :
    ((absoluteRule S' d').twist χ').discCount w' J' x' y' =
      ε x * ε y * ((absoluteRule S d).twist χ).discCount w J x y := by
  obtain @⟨a', b', χ', τ, rfl, H₁, H₂, hα, hβ, hε⟩ := H
  subst hw
  have hcar : ∀ q q', Carries τ q q' → q' = Transport.symMap (d := d) τ q := fun q q' hq =>
    ((Conjugation.carries_iff_eq τ.toHomeomorph q q').1 hq).symm
  obtain rfl : x' = hα.gen hβ x := Subtype.ext (hcar _ _ hx)
  obtain rfl : y' = hα.gen hβ y := Subtype.ext (hcar _ _ hy)
  obtain ⟨F, hF, hFJ⟩ := hi
  obtain rfl : F = Transport.symMap (d := d) τ := funext fun q => hcar q _ (hF q)
  have hE : EqOn (pullbackPath (realDiffeomorph (Transport.symMap τ)) J') J (Icc 0 1) :=
    fun r hr => funext fun q => ContinuousLinearMap.ext fun v => mfderiv_injective _ q
      ((intertwines_pullbackPath _ J' r q v).trans (hFJ r hr q v).symm)
  rw [← Units.val_mul]
  refine levelCount_eq_mul (hα.discEquiv hβ hE x y) _ (fun t _ => ?_) fun t => ?_
  · have e := (hε t.1.1).diskSign_eq hJ hJ' hE (intertwines_pullbackPath _ J') t.2.1
    have e₁ : (absoluteRule S d).disc t = _ := dif_pos H₁
    have e₂ : (absoluteRule S' d).disc (hα.discEquiv hβ hE x y t) = _ := dif_pos H₂
    rw [SignRule.twist_disc, SignRule.twist_disc, e₁, e₂]
    refine (congrArg (_ * ·) e).trans ?_
    have alg : ∀ (p q r : ℤˣ) (z : ℤ), (r : ℤ) * ((p * (q * r) : ℤˣ) * z) = p * (q * z) :=
      fun p q r z => by
        push_cast
        linear_combination p * q * z * Int.units_coe_mul_self r
    exact alg _ _ _ _
  · obtain ⟨π, h⟩ := hα
    obtain ⟨ρ, h'⟩ := hβ
    exact Transport.isClassMultiplicity_classMap_iff h h' w t.1.1 0

end RefinedNotions.SignedNaturality
