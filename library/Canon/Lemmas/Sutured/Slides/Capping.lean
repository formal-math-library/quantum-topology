/-
A surface cut along circles and capped by discs.
-/
import Canon.Lemmas.Sutured.Slides.Systems
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Surfaces cut along circles and capped

Cut a surface along disjoint circles and glue a disc to each of the two sides of each of them.
In the new surface the old one without the circles is open, its complement consists of the
centres of the discs, and the rays from a centre are the lines across a band about the circle,
the polar coordinates of the disc being the coordinates of the band on that side.

## Main definitions

* `Sutured.Slides.capPolar`: polar coordinates, with the angle measured in turns.
* `Sutured.Slides.Capping γ`: a capped surface with the bands it is made with.
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

/-- The point at distance `q.2` from zero after `q.1` turns. -/
def capPolar (q : ℝ × ℝ) : ℂ :=
  (q.2 : ℂ) * Complex.exp ((2 * Real.pi * q.1 : ℝ) * Complex.I)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}

/-- The surface cut along the circles `γ` and capped by discs, with the bands whose sides are
the punctured discs. -/
structure Capping (γ : Fin n → Circle → X) where
  /-- The capped surface. -/
  Surface : Type
  [topology : TopologicalSpace Surface]
  [chartedSpace : ChartedSpace ℂ Surface]
  [isManifold : IsManifold 𝓘(ℝ, ℂ) ∞ Surface]
  [t2Space : T2Space Surface]
  [secondCountable : SecondCountableTopology Surface]
  /-- The bands about the circles. -/
  band : Fin n → ℝ × ℝ → X
  contMDiff_band : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (band i)
  injective_mfderiv_band : ∀ i q, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (band i) q)
  periodic_band : ∀ i t s, band i (t + 1, s) = band i (t, s)
  injective_mod_band : ∀ i p q, band i p = band i q → p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m
  disjoint_band : Pairwise fun i l => Disjoint (range (band i)) (range (band l))
  range_core : ∀ i, (range fun t => band i (t, 0)) = range (γ i)
  /-- The map of the surface without the circles into the capped one. -/
  incl : X → Surface
  /-- The disc on the side `b` of the circle `i`. -/
  cap : Fin n × Bool → ℂ → Surface
  contMDiffOn_incl : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ incl (⋃ i, range (γ i))ᶜ
  injective_mfderiv_incl : ∀ x ∈ (⋃ i, range (γ i))ᶜ,
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) incl x)
  injOn_incl : InjOn incl (⋃ i, range (γ i))ᶜ
  contMDiff_cap : ∀ p, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (cap p)
  injective_mfderiv_cap : ∀ p z, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (cap p) z)
  injective_cap : ∀ p, Injective (cap p)
  disjoint_cap : Pairwise fun p p' => Disjoint (range (cap p)) (range (cap p'))
  image_incl : incl '' (⋃ i, range (γ i))ᶜ = (range fun p => cap p 0)ᶜ
  incl_band : ∀ i (b : Bool) t r, 0 < r →
    incl (band i (t, bif b then r else -r)) = cap (i, b) (capPolar (t, r))

namespace Capping

variable {γ : Fin n → Circle → X} (C : Capping γ)

instance : TopologicalSpace C.Surface := C.topology

instance : ChartedSpace ℂ C.Surface := C.chartedSpace

instance : IsManifold 𝓘(ℝ, ℂ) ∞ C.Surface := C.isManifold

instance : T2Space C.Surface := C.t2Space

instance : SecondCountableTopology C.Surface := C.secondCountable

/-- The centre of the disc on the side `b` of the circle `i`. -/
def centre (p : Fin n × Bool) : C.Surface :=
  C.cap p 0

/-- Different sides have different centres. -/
theorem centre_injective : Injective C.centre := fun _ _ h => by_contra fun hne =>
  disjoint_left.1 (C.disjoint_cap hne) (mem_range_self 0) ⟨0, h.symm⟩

/-- A point of a band off the middle is off the circles. -/
theorem band_notMem (i : Fin n) {q : ℝ × ℝ} (hq : q.2 ≠ 0) :
    C.band i q ∉ ⋃ l, range (γ l) := by
  intro h
  obtain ⟨l, hl⟩ := mem_iUnion.1 h
  rw [← C.range_core l] at hl
  obtain ⟨t, ht⟩ := hl
  obtain rfl : l = i := by_contra fun hne =>
    disjoint_left.1 (C.disjoint_band hne) (ht ▸ mem_range_self _) (mem_range_self q)
  exact hq (C.injective_mod_band l _ _ ht).1.symm

end Capping

end Sutured.Slides

end
