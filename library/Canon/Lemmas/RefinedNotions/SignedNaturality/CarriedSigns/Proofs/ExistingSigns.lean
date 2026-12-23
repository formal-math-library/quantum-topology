/-
Existence of the signs of the generators of families of circles that are carried to others.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.CarriedPairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.SameCircles.DiscRatios

/-!
# Existence of carried signs

Let a biholomorphism of surfaces carry two families of circles to two others, and let two maps of
the surfaces to the circle have equal windings modulo two along the loops that the lower and the
upper circles have in common.  Then the absolute signs, twisted by these maps, are carried up to
signs of the generators.

## Main results

* `RefinedNotions.SignedNaturality.exists_hasCarriedSigns`: existence of the signs of the generators.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport
open FarFloer.Signs FarFloer.Sutured FloerAnalysis FloerAnalysis.Orientation Bruschlinsky
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ} [NeZero d]
  {τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Circle → S} {a' b' : Fin d → Circle → S'}

/-- Carried signs exist when the characters differ by signs of the ends. -/
theorem exists_hasCarriedSigns_of_disc (H : IsSmoothFamily a ∧ IsSmoothFamily b ∧ Crosses a b)
    (H' : IsSmoothFamily a' ∧ IsSmoothFamily b' ∧ Crosses a' b') (hα : CarriesCircles τ a a')
    (hβ : CarriesCircles τ b b') {χ : ClassCharacter S d} {χ' : ClassCharacter S' d}
    {δ : Gen a b → ℤˣ} (hδ : ∀ {x y : Gen a b} (φ : Cls a b x y),
      χ'.disc (hα.cls hβ x y φ) = δ x * δ y * χ.disc φ) :
    ∃ ε, HasCarriedSigns τ a b χ ε a' b' χ' := by
  have hA := hα.image_torus.symm.trans (image_torus_comp τ a)
  have hB := hβ.image_torus.symm.trans (image_torus_comp τ b)
  obtain ⟨ε, hε⟩ := exists_sign_eq_of_isCoordinateSystem (isSmoothFamily_comp τ H.1)
    (isSmoothFamily_comp τ H.2.1) (crosses_comp τ H.1.1 H.2.1.1 H.2.2) hA hB
    (isCoordinateSystem_discOrientation H'.1 H'.2.1 H'.2.2)
  refine ⟨fun x => ε (Transport.symMap τ x.1) * δ x, τ, rfl, H, H', hα, hβ, ?_⟩
  intro x y φ J J' hJ hJ' hi r hr β hb
  have e₁ := sign_discOrientation_comp τ H.1 H.2.1 H.2.2 hJ (by rwa [← hA, ← hB]) hi hr β
  have e₂ := hε (classImage (image_torus_comp τ a) (image_torus_comp τ b) rfl rfl φ)
    (x := intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) x)
    (y := intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) y)
    (x' := hα.gen hβ x) (y' := hα.gen hβ y) (hα.cls hβ x y φ) J' _ β hJ'
    (isOver_pushRep (image_torus_comp τ a) (image_torus_comp τ b) rfl rfl hr)
    (isOver_pushRep hα.image_torus hβ.image_torus rfl rfl hr) ((operator_pushRep hi r).symm ▸ hb)
  have alg : ∀ p q r s t : ℤˣ, p * r * (q * s) * (t * (r * s * t)) = p * q := by decide
  rw [hδ, alg, Units.val_mul, ← e₁]
  exact e₂

omit [NeZero d] in
/-- The character of a carried disc. -/
theorem disc_classTwist_cls {W : C(S', Circle)} {A : Set (Fin d → Circle → S)}
    {A' : Set (Fin d → Circle → S')} (hα : CarriesCircles τ a a') (hβ : CarriesCircles τ b b')
    (ha : a ∈ A ↔ a' ∈ A') (hb : b ∈ A ↔ b' ∈ A') {x y : Gen a b} (φ : Cls a b x y) :
    (classTwist W A').disc (hα.cls hβ x y φ) =
      (classTwist (W.comp ⟨τ, τ.continuous⟩) A).disc φ := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  exact disc_classTwist_comp (F := ⟨Transport.symMap τ, (Transport.symMap τ).continuous⟩)
    (productMap_symMap τ W) ha hb hu _

/-- **Carried signs exist** when the maps to the circle have equal windings modulo two along the
loops that the lower and the upper circles have in common. -/
theorem exists_hasCarriedSigns {d' : ℕ} (e : d' = d) {a' b' : Fin d' → Circle → S'} {κ : S ≃ₜ S'}
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (H : IsSmoothFamily a ∧ IsSmoothFamily b ∧ Crosses a b)
    (H' : IsSmoothFamily a' ∧ IsSmoothFamily b' ∧ Crosses a' b') {π ρ : Fin d' ≃ Fin d}
    (hπ : ∀ k, range (a' k) = κ '' range (a (π k)))
    (hρ : ∀ k, range (b' k) = κ '' range (b (ρ k))) {W : C(S, Circle)} {W' : C(S', Circle)}
    {A : Set (Fin d → Circle → S)} {A' : Set (Fin d' → Circle → S')} (ha : a ∈ A ↔ a' ∈ A')
    (hb : b ∈ A ↔ b' ∈ A') (hA : b ∈ A → a ∈ A)
    (hW : a ∈ A → b ∉ A → ∀ l ∈ windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ b)),
      l (cls (W'.comp (κ : C(S, S')))) ≡ l (cls W) [ZMOD 2]) :
    ∃ ε, HasCarriedSigns κ a b (classTwist W A) ε a' b' (classTwist W' A') := by
  subst e
  let τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' := ⟨κ.toEquiv, (Transport.contMDiff_omega hκ.1).of_le le_top,
    (Transport.contMDiff_omega hκ.2).of_le le_top⟩
  have hα : CarriesCircles τ a a' := ⟨π, hπ⟩
  have hβ : CarriesCircles τ b b' := ⟨ρ, hρ⟩
  by_cases h : a ∈ A ↔ b ∈ A
  · refine exists_hasCarriedSigns_of_disc H H' hα hβ (δ := 1) fun φ => ?_
    rw [disc_classTwist_cls hα hβ ha hb, disc_classTwist_eq_one h, disc_classTwist_eq_one h]
    rfl
  · have haA : a ∈ A := by tauto
    have hbA : b ∉ A := by tauto
    obtain ⟨δ, hδ⟩ := exists_disc_classTwist_eq H.1.1 H.2.1.1 (hW haA hbA) haA hbA
    exact exists_hasCarriedSigns_of_disc H H' hα hβ fun φ =>
      (disc_classTwist_cls hα hβ ha hb φ).trans (hδ φ)

end RefinedNotions.SignedNaturality
