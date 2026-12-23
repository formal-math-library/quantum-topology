/-
The theory of surfaces of signed groups.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.SurfaceTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.PositiveTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CarriedChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CarriedCurves
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CarriedTransport
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SignedCircles

/-!
# The theory of surfaces with signs

For each surface and each class of degree one the signed groups of the paths of two families of
circles form a theory of circles, with signs that are twisted by a map to the circle of this class.
Diffeomorphisms carry the groups, their identifications and the changes of the circles along.  So
these theories together are a theory of surfaces for the flavour hat.

## Main definitions

* `RefinedNotions.SignedNaturality.classMap`: a map to the circle of a given class.
* `RefinedNotions.SignedNaturality.signedSurfaces`: the theory of surfaces.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {P Q : PointedDiagram}

/-- A map to the circle of a given class. -/
def classMap (κ : H1 P.Surface) : C(P.Surface, Circle) := (cls_surjective κ).choose

/-- The class of the map is the given one. -/
theorem cls_classMap (κ : H1 P.Surface) : cls (classMap κ) = κ := (cls_surjective κ).choose_spec

/-- The maps of two classes agree where the classes do. -/
theorem AgreeOn.classMap {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
    {L : Submodule ℤ (H1 P.Surface →ₗ[ℤ] ℤ)} {κ : H1 P.Surface} {κ' : H1 Q.Surface}
    (h : AgreeOn Φ L κ κ') : AgreeOn Φ L (cls (classMap κ)) (cls (classMap κ')) := by
  rwa [cls_classMap, cls_classMap]

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The theory of surfaces** of the signed groups. -/
def signedSurfaces : SurfaceTheory .hat SignedGroup.{0} where
  on _ m κ := circleTheory (classMap κ) m
  carry m m' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hκ := circleCarry m m' h hκ.classMap
  mono_carry _ _ := mono_circleCarry
  isIso_carry _ _ hS := isIso_circleCarry hS
  carry_comp _ _ _ _ _ _ := circleCarry_comp
  transport_comp_carry h h' _ := circleTransport_comp_circleCarry h h'
  upperHom_comp_carry h h' _ _ := circleUpperHom_comp_circleCarry h h'
  lowerHom_comp_carry h h' _ _ := circleLowerHom_comp_circleCarry h h'
  turnHom_comp_carry h h' hS hκ _ _ H H' :=
    circleTurnHom_comp_circleCarry h h' hS hκ.classMap (H _) (H' _)
  carry_eq_transport {_ _ _ _ _ _ ha hb hx _ _ _ _} h {_ hk _ hord} :=
    circleCarry_eq_circleTransport
      (isPositivelyContinuous_signedTheory (D := withCircles ha hb hx) _ hk _ hord) h _
  exists_carry_eq_transport {_ _ _ _ _ _ ha hb hx _} hΦ hw hl hu {_ _ _ _ _ _ _ _} h hk _ hord :=
    let ⟨r, q, h, e⟩ := exists_circleCarry_eq_circleTransport
      (isPositivelyContinuous_signedTheory (D := withCircles ha hb hx) _ hk _ hord) hΦ hw hl hu h
    ⟨r, q, h, fun _ => e _⟩

end RefinedNotions.SignedNaturality
