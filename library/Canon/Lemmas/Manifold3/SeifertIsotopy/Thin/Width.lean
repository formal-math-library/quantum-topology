/-
The number of minima below maxima of a height along a closed curve.
-/
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Data.Set.Finite.Basic

/-!
# The width of a height along a closed curve

A height along a closed curve is a function of period `1`. Its width is measured by the number of
pairs of a local minimum and a local maximum with the minimum not above the maximum. It does not
grow when minima are raised, maxima are lowered or both are removed, and it drops when one such
pair is lost.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.HasFiniteExtrema`
* `Manifold3.SeifertIsotopy.Thin.pairWidth`

## Main results

* `Manifold3.SeifertIsotopy.Thin.pairWidth_lt_of_injOn`
-/

open Set Filter Topology

namespace Manifold3.SeifertIsotopy.Thin

/-- The local minima in one period. -/
def periodMinima (g : ℝ → ℝ) : Set ℝ :=
  {θ ∈ Ico 0 1 | IsLocalMin g θ}

/-- The local maxima in one period. -/
def periodMaxima (g : ℝ → ℝ) : Set ℝ :=
  {θ ∈ Ico 0 1 | IsLocalMax g θ}

/-- There are finitely many local extrema in a period. -/
def HasFiniteExtrema (g : ℝ → ℝ) : Prop :=
  (periodMinima g).Finite ∧ (periodMaxima g).Finite

/-- The pairs of a minimum and a maximum in a period with the minimum not above the maximum. -/
def risingPairs (g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p ∈ periodMinima g ×ˢ periodMaxima g | g p.1 ≤ g p.2}

/-- The number of minima below maxima in a period. -/
noncomputable def pairWidth (g : ℝ → ℝ) : ℕ :=
  (risingPairs g).ncard

variable {g g' : ℝ → ℝ} {ι κ : ℝ → ℝ}

/-- Raised minima and lowered maxima send rising pairs to rising pairs. -/
theorem mapsTo_risingPairs (hι : MapsTo ι (periodMinima g') (periodMinima g))
    (hκ : MapsTo κ (periodMaxima g') (periodMaxima g))
    (hmin : ∀ θ ∈ periodMinima g', g (ι θ) ≤ g' θ)
    (hmax : ∀ θ ∈ periodMaxima g', g' θ ≤ g (κ θ)) :
    MapsTo (Prod.map ι κ) (risingPairs g') (risingPairs g) :=
  fun _ hp => ⟨⟨hι hp.1.1, hκ hp.1.2⟩, ((hmin _ hp.1.1).trans hp.2).trans (hmax _ hp.1.2)⟩

/-- **Losing one rising pair lowers the width.** -/
theorem pairWidth_lt_of_injOn (hg : HasFiniteExtrema g)
    (hι : MapsTo ι (periodMinima g') (periodMinima g)) (hιi : InjOn ι (periodMinima g'))
    (hκ : MapsTo κ (periodMaxima g') (periodMaxima g)) (hκi : InjOn κ (periodMaxima g'))
    (hmin : ∀ θ ∈ periodMinima g', g (ι θ) ≤ g' θ)
    (hmax : ∀ θ ∈ periodMaxima g', g' θ ≤ g (κ θ)) {a b : ℝ} (hab : (a, b) ∈ risingPairs g)
    (hlost : ∀ x ∈ periodMinima g', ∀ y ∈ periodMaxima g', ι x = a → κ y = b → g' y < g' x) :
    pairWidth g' < pairWidth g := by
  have hfin : (risingPairs g).Finite := (hg.1.prod hg.2).subset fun p hp => hp.1
  have hi : InjOn (Prod.map ι κ) (risingPairs g') := fun p hp q hq h => by
    simp only [Prod.map, Prod.mk.injEq] at h
    exact Prod.ext (hιi hp.1.1 hq.1.1 h.1) (hκi hp.1.2 hq.1.2 h.2)
  rw [pairWidth, pairWidth, ← hi.ncard_image]
  refine ncard_lt_ncard (ssubset_iff_exists.2
    ⟨(mapsTo_risingPairs hι hκ hmin hmax).image_subset, (a, b), hab, ?_⟩) hfin
  rintro ⟨⟨x, y⟩, hp, hxy⟩
  simp only [Prod.map, Prod.mk.injEq] at hxy
  exact absurd hp.2 (not_le.2 (hlost x hp.1.1 y hp.1.2 hxy.1 hxy.2))

end Manifold3.SeifertIsotopy.Thin
