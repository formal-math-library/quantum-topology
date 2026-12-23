import Canon.Lemmas.Port.Notions.Manifold.HeegaardSplitting
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Sets.Opens

/-!
# Open standard handlebodies in space

The standard handlebody of genus `g` is moved into Euclidean space by reading the first two
coordinates as a complex number, and only its interior is kept. It lies in space unknotted, as a
thickened plane region. A finite family of them is placed at heights two apart, to be bounded by a
possibly disconnected surface.
-/

noncomputable section

namespace Port

open Set TopologicalSpace

/-- A point of space as a pair of a complex number (first two coordinates) and a height. -/
def spaceToPlaneTimesLine (p : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ := (⟨p 0, p 1⟩, p 2)

lemma continuous_spaceToPlaneTimesLine : Continuous spaceToPlaneTimesLine := by
  have : spaceToPlaneTimesLine = fun p : EuclideanSpace ℝ (Fin 3) =>
      (((p 0 : ℝ) : ℂ) + ((p 1 : ℝ) : ℂ) * Complex.I, p 2) := by
    funext p
    simp [spaceToPlaneTimesLine, Complex.mk_eq_add_mul_I]
  rw [this]
  fun_prop

/-- The open standard handlebody of genus `g` in space: the interior of the product of a round
disc with `g` round holes and an interval.

-/
def standardHandlebodyInterior (g : ℕ) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨spaceToPlaneTimesLine ⁻¹' interior (standardHandlebody g),
    isOpen_interior.preimage continuous_spaceToPlaneTimesLine⟩

/-- The standard model of a disjoint union of handlebodies of the listed genera, such as a
possibly disconnected surface bounds: open standard handlebodies in space, the one in position
`k` lifted by `2k`.

-/
def standardHandlebodyUnion (genera : List ℕ) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨⋃ k : Fin genera.length, (fun p => p - (2 * k : ℝ) • EuclideanSpace.single 2 1) ⁻¹'
      (standardHandlebodyInterior (genera.get k) : Set (EuclideanSpace ℝ (Fin 3))),
    isOpen_iUnion fun _ => (standardHandlebodyInterior _).isOpen.preimage (by fun_prop)⟩

end Port
