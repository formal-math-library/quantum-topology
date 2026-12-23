import Canon.Other.Proofs.FiniteType.ConnectSumAt
import Canon.Other.Proofs.FiniteType.Kontsevich.Integral
import Canon.Other.Proofs.FiniteType.UnframedCircleAlgebra

/-!
# The renormalised Kontsevich integral of links

Each component of a Morse link is corrected separately: if the height has `c` critical points on
it, the integral is divided there by the power of exponent `c / 2 - 1` of the integral of the
hump, the division being the inverse of connected sum at that component.
-/

noncomputable section

namespace Canon

open FiniteType Kontsevich

namespace FiniteType

/-- A series of diagrams on the circle acting on a series of diagrams on a skeleton by connected
sum at one component. -/
def UnframedCircleSeries.connectSumAt {R : Type*} [CommRing R] {X : Skeleton} (c : X.Component)
    (z : UnframedCircleSeries R) (Y : ∀ m, ChordSpace R X m) (m : ℕ) : ChordSpace R X m :=
  ∑ p ∈ (Finset.antidiagonal m).attach,
    ChordSpace.connectSumAt c (Finset.mem_antidiagonal.1 p.2) (Y p.1.1)
      (UnframedCircleSeries.component R p.1.2 z)

end FiniteType

/-- The number of critical points of the height on one component of a link, in one turn.

-/
def Link.numCriticalPoints (L : Link) (i : Fin L.numComponents) : ℕ :=
  {s ∈ Set.Ico (0 : ℝ) 1 | deriv (height ∘ L.curve i) s = 0}.ncard

/-- The product of the corrections of all components applied to a series `Y`: on the `i`-th
circle, connected sum with the `(c_i / 2 - 1)`-st power of the series `h`, where `c_i` is the
number of critical points on that component. -/
def Link.humpCorrection (L : Link) (h : UnframedCircleSeries ℂ)
    (Y : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m) :
    ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m :=
  (List.finRange L.numComponents).foldr
    (fun i => UnframedCircleSeries.connectSumAt (.inl i) (h ^ (L.numCriticalPoints i / 2 - 1))) Y

/-- `Zt` is the renormalised Kontsevich integral of the Morse link `L`: the preliminary integral
with the `i`-th circle divided, under connected sum, by the power of exponent `c_i / 2 - 1` of the
integral of the hump.

-/
def Link.IsRenormalizedKontsevichIntegral (L : Link)
    (Zt : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m) : Prop :=
  ∃ (Z : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m)
    (H : ∀ m, ChordSpace ℂ Skeleton.circle m),
    L.IsKontsevichIntegral Z ∧ hump.IsKontsevichIntegral H ∧
      L.humpCorrection (UnframedCircleSeries.mk H) Zt = Z

end Canon
