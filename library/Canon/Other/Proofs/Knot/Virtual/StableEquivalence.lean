import Canon.Other.Proofs.Knot.Virtual.SurfaceLink
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Skein.Curves

/-!
# Stable equivalence of links in thickened surfaces

Pairs of a closed oriented surface and a link in its thickening, every component of the surface
lying under some of the link, are compared by isotopy, orientation-preserving diffeomorphisms of
the surfaces and destabilisation: cutting along a circle away from the link and capping by discs.

Links are oriented throughout. Each relation on unoriented links is the oriented one taken up to
reversal of some of the components.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- A link in a thickened closed oriented surface, the surface not being fixed: every component
of the surface lies under part of the link.

-/
structure LinkInThickenedSurface : Type 1 where
  /-- The surface. -/
  surface : ClosedOrientedManifold 2
  /-- The link. -/
  link : SurfaceLink surface
  meets_component : ∀ x : surface.carrier, ∃ i t, link.shadow i t ∈ connectedComponent x

namespace SurfaceLink

variable {S S' : ClosedOrientedManifold 2}

/-- `L'` is the image of `L` under `f × id`, components renumbered and reparametrised with their
directions kept. -/
def IsImageUnder (f : S.carrier → S'.carrier) (L : SurfaceLink S) (L' : SurfaceLink S') : Prop :=
  ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (h : Fin L.numComponents → CircleReparam),
    ∀ i t, L'.curve (e i) ((h i).toFun t) = (f (L.curve i t).1, (L.curve i t).2)

/-- The same link in `S × I` with the components marked by `r` run backwards.

-/
def reverseComponents (L : SurfaceLink S) (r : Fin L.numComponents → Bool) : SurfaceLink S where
  numComponents := L.numComponents
  curve i t := if r i then L.curve i (-t) else L.curve i t
  isFamily :=
    { smooth := fun i => by
        cases r i
        · exact L.isFamily.smooth i
        · exact (L.isFamily.smooth i).comp contDiff_neg.contMDiff
      periodic := fun i t => by
        cases r i
        · exact L.isFamily.periodic i t
        · show L.curve i (-(t + 1)) = L.curve i (-t)
          rw [neg_add, ← sub_eq_add_neg]
          exact (L.isFamily.periodic i).sub_eq (-t)
      velocity_ne_zero := fun i t => by
        cases r i
        · exact L.isFamily.velocity_ne_zero i t
        · show curveVelocity thickenedModel (L.curve i ∘ Neg.neg) t ≠ 0
          rw [curveVelocity_comp ((L.isFamily.smooth i).mdifferentiableAt (by simp))
            differentiable_neg.differentiableAt]
          exact smul_ne_zero (by simp) (L.isFamily.velocity_ne_zero i (-t))
      eq_imp := fun i j s t hst => by
        obtain ⟨hij, k, hk⟩ := L.isFamily.eq_imp i j (if r i then -s else s)
          (if r j then -t else t) (by simpa [apply_ite] using hst)
        subst hij
        refine ⟨rfl, ?_⟩
        cases hr : r i <;> simp [hr] at hk
        · exact ⟨k, hk⟩
        · exact ⟨-k, by push_cast; linarith⟩ }

end SurfaceLink

namespace LinkInThickenedSurface

/-- The link in the same thickened surface with the components marked by `r` run backwards.
-/
def reverseComponents (L : LinkInThickenedSurface) (r : Fin L.link.numComponents → Bool) :
    LinkInThickenedSurface where
  surface := L.surface
  link := L.link.reverseComponents r
  meets_component x := by
    obtain ⟨i, t, h⟩ := L.meets_component x
    refine ⟨i, if r i then -t else t, ?_⟩
    cases hr : r i <;> simpa [SurfaceLink.reverseComponents, SurfaceLink.shadow, hr] using h

/-- An isomorphism of links in thickened surfaces: an orientation-preserving diffeomorphism `f`
of the surfaces such that `f × id` carries the first link onto one isotopic to the second.

-/
def IsIsomorphic (L L' : LinkInThickenedSurface) : Prop :=
  ∃ (f : Diffeomorph (𝓡 2) (𝓡 2) L.surface.carrier L'.surface.carrier ∞)
    (M : SurfaceLink L'.surface),
    IsOrientationPreserving L.surface.orientation L'.surface.orientation f ∧
    SurfaceLink.IsImageUnder f L.link M ∧ M.IsIsotopic L'.link

/-- `L'` is a destabilisation of `L`: a simple closed curve `C` in the surface of `L` misses the
projection, and the surface of `L'` is the first one cut along `C` and capped by two discs, that
is, off `C` it is carried by an orientation-preserving diffeomorphism onto the second surface less
two points, the centres of the discs, and the link goes with it.

-/
def IsDestabilisation (L L' : LinkInThickenedSurface) : Prop :=
  ∃ (C : SimpleClosedCurve (𝓡 2) L.surface.carrier) (p q : L'.surface.carrier)
    (f : L.surface.carrier → L'.surface.carrier) (g : L'.surface.carrier → L.surface.carrier),
    Disjoint C.range L.link.shadowImage ∧ p ≠ q ∧
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ f C.rangeᶜ ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ g {p, q}ᶜ ∧
    Set.MapsTo f C.rangeᶜ {p, q}ᶜ ∧ Set.MapsTo g {p, q}ᶜ C.rangeᶜ ∧
    Set.LeftInvOn g f C.rangeᶜ ∧ Set.RightInvOn g f {p, q}ᶜ ∧
    (∀ x ∈ C.rangeᶜ, PreservesOrientation (differential (𝓡 2) (𝓡 2) f x).toLinearMap
      (L.surface.orientation.orient x) (L'.surface.orientation.orient (f x))) ∧
    SurfaceLink.IsImageUnder f L.link L'.link

/-- `L'` has the same surface as `L`, and its link is isotopic to that of `L` in the thickened
surface. -/
def IsIsotopic (L L' : LinkInThickenedSurface) : Prop :=
  ∃ hS : L.surface = L'.surface, L.link.IsIsotopic (hS ▸ L'.link)

/-- Stable equivalence: the equivalence relation generated by isotopy in a thickened surface,
orientation-preserving diffeomorphisms of the surfaces, destabilisations and their inverses,
stabilisations.

-/
def IsStablyEquivalent : LinkInThickenedSurface → LinkInThickenedSurface → Prop :=
  Relation.EqvGen fun L L' => L.IsIsotopic L' ∨ L.IsIsomorphic L' ∨ L.IsDestabilisation L'

/-- An irreducible link in a thickened surface: no isomorphic one, so no isotopic one, can be
destabilised.

-/
def IsIrreducible (L : LinkInThickenedSurface) : Prop :=
  ∀ L₁ L₂ : LinkInThickenedSurface, L.IsIsomorphic L₁ → ¬ L₁.IsDestabilisation L₂

/-- An isomorphism of unoriented links in thickened surfaces: an isomorphism after some of the
components of the first link are reversed.

-/
def IsIsomorphicUnoriented (L L' : LinkInThickenedSurface) : Prop :=
  ∃ r : Fin L.link.numComponents → Bool, (L.reverseComponents r).IsIsomorphic L'

/-- Stable equivalence of unoriented links in thickened surfaces: stable equivalence after some of
the components of the first link are reversed.

-/
def IsStablyEquivalentUnoriented (L L' : LinkInThickenedSurface) : Prop :=
  ∃ r : Fin L.link.numComponents → Bool, (L.reverseComponents r).IsStablyEquivalent L'

end LinkInThickenedSurface

end Canon
