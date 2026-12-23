/-
Diffeomorphisms that fix the circles act on the signed groups like the identifications of paths.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.FixedCircles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.JoinedPaths

/-!
# Fixed circles and identifications

Let a diffeomorphism fix all points of two families of circles.  It carries a path over one marked
surface to a path over another one.  If the paths are joined by paths whose discs have positive
index, the morphism of the diffeomorphism is the identification of their signed groups.

## Main results

* `RefinedNotions.SignedNaturality.circleCarry_eq_circleTransport`: the identity of the surface.
* `RefinedNotions.SignedNaturality.exists_circleCarry_eq_circleTransport`: diffeomorphisms that fix the
  circles.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {P : PointedDiagram} {W : C(P.Surface, Circle)} {m : Fin P.k} {S : TupleSystem P}
  {a b : CircleFamily P} {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b}
  {hx : CurveFamily.Crosses a b} {hk : P.k = 1}
  {hS : IsClassClosed (withCircles ha hb hx) {x | x.1 ∈ S a b}}
  {hord : HasDomainOrder (withCircles ha hb hx) {x | x.1 ∈ S a b}}
  (hF : (signedTheory (D := withCircles ha hb hx) (hasTranslateIsos (D := withCircles ha hb hx) W
    hk m (hord.isDiscSetting hS)) hk (hord.isDiscSetting hS)).IsPositivelyContinuous)
  {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.Surface} {Y Z : MarkedSurface P.Surface}
  {r : CirclePath S ha hb hx Y} {q : CirclePath S ha hb hx Z}
include hF

/-- The morphism of a diffeomorphism that fixes the circles, between identified paths. -/
theorem IsCarried.circleCarry_eq_of_isIdentity (h : IsCarried Φ r q) (hl : ∀ i t, Φ (a i t) = a i t)
    (hu : ∀ i t, Φ (b i t) = b i t) (hI : hF.pathTheory.IsIdentity hk hS hord r q)
    (hW : AgreeOn Φ (circleSpan a ⊓ circleSpan b) (cls W) (cls W)) :
    circleCarry m m h hW = (circleTransport W m hk hS hord r q).hom := by
  obtain ⟨e, he⟩ := hI
  exact (h.circleCarry_eq_eqToHom hl hu W m hW).trans (congrArg Iso.hom he).symm

/-- **The identity of the surface** carries a path to another one by their identification. -/
theorem circleCarry_eq_circleTransport (h : IsCarried (.refl _ _ _) r q)
    (hW : AgreeOn (.refl _ _ _) (circleSpan a ⊓ circleSpan b) (cls W) (cls W)) :
    circleCarry m m h hW = (circleTransport W m hk hS hord r q).hom := by
  obtain ⟨κ, hκ, hm, hi⟩ := h.path
  exact h.circleCarry_eq_of_isIdentity hF (fun _ _ => rfl) (fun _ _ => rfl)
    (hF.isIdentity_of_intertwinesPaths hk hS hord hκ hm hi) hW

/-- **Diffeomorphisms that fix the circles.**  If a path over a marked surface is joined to itself
over the surface that is marked by the diffeomorphism first, the morphism of the diffeomorphism is
the identification of two paths. -/
theorem exists_circleCarry_eq_circleTransport (hΦ : IsOrientationPreservingOn Φ univ)
    (hw : ∀ j, Φ (P.w j) = P.w j) (hl : ∀ i t, Φ (a i t) = a i t) (hu : ∀ i t, Φ (b i t) = b i t)
    {A A' : AnalyticData (withCircles ha hb hx)}
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace Z.Carrier P.d)} {h₀ h₁ h₂ h₃}
    (h : PositiveDatum.IsJoined (D := withCircles ha hb hx) (S := {x | x.1 ∈ S a b})
      ⟨Z, A, J, h₀, h₁⟩ ⟨markedThrough ⟨P.Surface, Φ, hΦ⟩ Z, A', J, h₂, h₃⟩) :
    ∃ (r : CirclePath S ha hb hx Z)
      (q : CirclePath S ha hb hx (markedThrough ⟨P.Surface, Φ, hΦ⟩ Z)) (h : IsCarried Φ q r),
      ∀ hW, circleCarry m m h hW = (circleTransport W m hk hS hord q r).hom := by
  obtain ⟨r, q, e, hI⟩ := hF.exists_isIdentity hk hS hord hΦ hl hu hw h
  have hl' : ∀ i, Φ ∘ a i = a i := fun i => funext fun t => hl i t
  have hu' : ∀ i, Φ ∘ b i = b i := fun i => funext fun t => hu i t
  have : Subsingleton (Fin P.k) := hk ▸ inferInstance
  have hD : IsCarriedDiagram (withCircles ha hb hx) (withCircles ha hb hx) Φ := ⟨hk, hk, hΦ,
    fun j j' => (hw j).trans (congrArg P.w (Subsingleton.elim j j')),
    congrArg range (funext fun i => congrArg range (hl' i)),
    congrArg range (funext fun i => congrArg range (hu' i))⟩
  have hc : IsCarried Φ q r := ⟨hD, fun x hxS => by
      rwa [generatorEquiv_eq_self (D := withCircles ha hb hx) hl],
    hS, .refl _, ⟨mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl,
    e ▸ intertwinesPaths_id _⟩
  exact ⟨r, q, hc, hc.circleCarry_eq_of_isIdentity hF hl hu hI⟩

end RefinedNotions.SignedNaturality
