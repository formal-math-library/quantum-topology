/-
Fields of coordinates at the marks of framed curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Fields

/-!
# Fields of coordinates at the marks

A field of coordinates over a set of framed curves gives to every framed curve and mark a function
on the curve and a domain, both carried along isomorphisms.  Over the set the function is injective
on the domain, vanishes at the mark and has there the differential sending the vector to one, and
in the holomorphically framed families it is smooth in the vectors and the point of the total
space.  A field pins maps of a fixed surface to the curves near the marks without choosing charts
of the space of framed curves.

## Main definitions

* `StableMappingClass.Recon.MarkCoordinates d K`: the fields.

## Main results

* `StableMappingClass.Recon.MarkCoordinates.apply_eq_of_iso`: isomorphisms carry points with one
  reading to each other.
-/

open Set Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- A field of coordinates at the marks over a set of framed curves. -/
structure MarkCoordinates {g n : ℕ} (d : ℕ) (K : Set (FramedModuli g n)) where
  /-- The coordinates. -/
  coord : ∀ X : FramedCurve g n, Fin n → X.curve.carrier → ℂ
  /-- The domains. -/
  dom : ∀ X : FramedCurve g n, Fin n → Set X.curve.carrier
  coord_iso : ∀ {X Y : FramedCurve g n} {e}, IsFramedIso X Y e →
    ∀ j y, coord Y j (e.toEquiv y) = coord X j y
  mem_dom_iso : ∀ {X Y : FramedCurve g n} {e}, IsFramedIso X Y e →
    ∀ j y, e.toEquiv y ∈ dom Y j ↔ y ∈ dom X j
  mark_mem : ∀ X, FramedModuli.mk X ∈ K → ∀ j, X.curve.mark j ∈ dom X j
  coord_mark : ∀ X, FramedModuli.mk X ∈ K → ∀ j, coord X j (X.curve.mark j) = 0
  injOn : ∀ X, FramedModuli.mk X ∈ K → ∀ j, InjOn (coord X j) (dom X j)
  hasMFDerivAt : ∀ X, FramedModuli.mk X ∈ K → ∀ j, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (coord X j)
    (X.curve.mark j) (ContinuousLinearMap.mul ℝ ℂ (X.vector j)⁻¹)
  smooth : ∀ (B : BallFamilyData g n d) (v : Framing B), v.IsHolomorphic →
    ∀ (b : BallBase d) (t : Fin n → ℂˣ), t • v.classMap b ∈ K → ∀ j,
      ∃ (W : Set ((Fin n → ℂ) × B.total)) (ζ : (Fin n → ℂ) × B.total → ℂ), IsOpen W ∧
        ((fun i => (t i : ℂ)), B.incl b ((B.curve b).mark j)) ∈ W ∧
        ContMDiffOn (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) 𝓘(ℝ, ℂ) ∞ ζ W ∧
        ∀ (b' : BallBase d) (t' : Fin n → ℂˣ) (y : (B.curve b').carrier),
          ((fun i => (t' i : ℂ)), B.incl b' y) ∈ W →
            y ∈ dom ((v.scale t').framedCurve b') j ∧
              coord ((v.scale t').framedCurve b') j y = ζ ((fun i => (t' i : ℂ)), B.incl b' y)

namespace MarkCoordinates

variable {g n d : ℕ} {K : Set (FramedModuli g n)} (μ : MarkCoordinates d K)

/-- An isomorphism carries a point of the domain to the point of the other domain with the same
reading. -/
theorem apply_eq_of_iso {X Y : FramedCurve g n}
    {e : RiemannSurface.Biholomorph X.curve.carrier Y.curve.carrier} (he : IsFramedIso X Y e)
    (hY : FramedModuli.mk Y ∈ K) {j : Fin n} {y : X.curve.carrier} {y' : Y.curve.carrier}
    (hy : y ∈ μ.dom X j) (hy' : y' ∈ μ.dom Y j) (h : μ.coord X j y = μ.coord Y j y') :
    e.toEquiv y = y' :=
  μ.injOn Y hY j ((μ.mem_dom_iso he j y).2 hy) hy' ((μ.coord_iso he j y).trans h)

end MarkCoordinates

end StableMappingClass.Recon
