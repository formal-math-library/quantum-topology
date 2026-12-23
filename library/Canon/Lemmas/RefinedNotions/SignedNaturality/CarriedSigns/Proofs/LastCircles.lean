/-
Carried signs of circles whose last ones get other parameters.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.Proofs.HolomorphicMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.CarriedPairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.LastCircles

/-!
# Carried circles with other parameters of the last ones

A biholomorphism carries two families of circles to two others, the last ones with other parameters.
All common points of the tori have one point on the last circles.  Then the signs of the carried
discs are the signs of the last angles, before and after.

## Main results

* `RefinedNotions.SignedNaturality.hasCarriedSigns_of_isLastChange`: **the signs**.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport
open FarFloer.Signs FarFloer.Sutured FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Degeneration (Gen Cls)
open RefinedNotions.SignedNecks
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin (d + 1) → Circle → S} {a' b' : Fin (d + 1) → Circle → S'}
  {p : S}

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The circles are carried to those with other parameters. -/
theorem carriesCircles_of_isLastChange (h : IsLastChange (fun k => τ ∘ a k) a') :
    CarriesCircles τ a a' :=
  ⟨1, fun k => by
    refine Fin.lastCases ?_ (fun k => ?_) k
    · exact h.range_last.trans (range_comp _ _)
    · exact (congrArg range (h.castSucc k)).trans (range_comp _ _)⟩

/-- **The carried signs** are those of the last angles, before and after. -/
theorem hasCarriedSigns_of_isLastChange (h : IsLastChange (fun k => τ ∘ a k) a')
    (k : IsLastChange (fun k => τ ∘ b k) b') (hp : HasLastPoint a b p)
    (H : IsSmoothFamily a ∧ IsSmoothFamily b ∧ Crosses a b)
    (H' : IsSmoothFamily a' ∧ IsSmoothFamily b' ∧ Crosses a' b') {χ : ClassCharacter S (d + 1)}
    {χ' : ClassCharacter S' (d + 1)} {δ : Gen a b → ℤˣ}
    (hδ : ∀ ⦃x y : Gen a b⦄ (φ : Cls a b x y), χ'.disc ((carriesCircles_of_isLastChange h).cls
      (carriesCircles_of_isLastChange k) x y φ) = δ x * δ y * χ.disc φ) :
    HasCarriedSigns τ a b χ (fun x => lastSign (crossingFrame a b x).1 *
      lastSign (crossingFrame a' b' (Transport.symMap τ x)).1 * δ x) a' b' χ' := by
  refine .intro τ rfl H H' (carriesCircles_of_isLastChange h) (carriesCircles_of_isLastChange k)
    fun x y φ J J' hJ hJ' hi r hr β hβ => ?_
  have hp' : HasLastPoint (fun k => τ ∘ a k) (fun k => τ ∘ b k) (τ p) := fun x' hx' => by
    obtain ⟨x, hx, rfl⟩ := exists_symMap_eq τ hx'
    rw [torusParam_comp τ H.1.1 hx.1, torusParam_comp τ H.2.1.1 hx.2]
    exact ⟨congrArg τ (hp x hx).1, congrArg τ (hp x hx).2⟩
  have hJ₁ : IsTamedPath (torus (range ∘ fun k => τ ∘ a k)) (torus (range ∘ fun k => τ ∘ b k))
      J' := by
    rwa [← h.torus_eq, ← k.torus_eq]
  have e := sign_discOrientation_lastChange h k hp' (isSmoothFamily_comp τ H.1)
    (isSmoothFamily_comp τ H.2.1) (crosses_comp τ H.1.1 H.2.1.1 H.2.2) H'.1 H'.2.1 H'.2.2
    (x := intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) x)
    (y := intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) y)
    (classImage (image_torus_comp τ a) (image_torus_comp τ b) rfl rfl φ)
    (x' := (carriesCircles_of_isLastChange h).gen (carriesCircles_of_isLastChange k) x)
    (y' := (carriesCircles_of_isLastChange h).gen (carriesCircles_of_isLastChange k) y)
    ((carriesCircles_of_isLastChange h).cls (carriesCircles_of_isLastChange k) x y φ) hJ₁
    (isOver_pushRep (image_torus_comp τ a) (image_torus_comp τ b) rfl rfl hr)
    (isOver_pushRep _ _ rfl rfl hr) ((operator_pushRep hi r).symm ▸ hβ)
  have hl (x : Gen a b) := congrArg Prod.fst (crossingFrame_comp τ H.1.1 H.2.1.1 x.2)
  have alg : ∀ p q r s t u v : ℤˣ,
      p * q * t * (r * s * u) * (v * (t * u * v)) = p * q * (r * s) := by decide
  rw [sign_discOrientation_comp τ H.1 H.2.1 H.2.2 hJ hJ₁ hi hr β] at e
  rw [hδ, alg]
  refine e.trans (congrArg (· * _) ?_)
  push_cast
  rw [← hl, ← hl]
  rfl

end RefinedNotions.SignedNaturality

end
