/-
Sequences of solutions for the fields of a plug whose handles become thin.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Thinning

/-!
# Sequences of solutions on a manifold with a plug

The zeros of the solutions tend to holomorphic curves at all points that one sees from the lines
through the Heegaard surface. Nothing is asked of the paths in certain closed sets that contain the
handles and shrink with them.

## Main definitions

* `SeibergWitten.HeegaardPlug.PlugField.visible`: the points on the lines.
* `SeibergWitten.HeegaardPlug.PlugField.slice`, `SeibergWitten.HeegaardPlug.PlugField.slab`: closed
  pages.
* `SeibergWitten.HeegaardPlug.PlugField.screen`: a compact set that all lines meet.
* `SeibergWitten.HeegaardPlug.PlugField.pageMap`, `SeibergWitten.HeegaardPlug.PlugField.tubeMap`:
  holomorphic coordinates.
* `SeibergWitten.HeegaardPlug.IsPlugSequence`: these sequences.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

namespace PlugField

variable {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)

/-- The points on the lines through the surface and outside the plug, and near the short orbit. -/
def visible : Set M := F.page.target ∪ F.back.target ∪ F.short.image F.short.radius

/-- The closed page at the time `t`: it contains the short orbit. -/
def slice (t : ℝ) : Set M := {x | ∃ s : ℝ, 0 ≤ s ∧ F.winding x = s * exp (2 * π / T * (t * I))}

/-- The points of the closed pages at the times between `s` and `t`. -/
def slab (s t : ℝ) : Set M := ⋃ t' ∈ Icc s t, F.slice t'

/-- Some closed pages and a closed tube about the short orbit. -/
def screen : Set M := F.slab (11 / 8) (13 / 8) ∪ F.slab (11 / 4) (13 / 4) ∪
  F.short '' {p | ‖p.2‖ ≤ F.short.radius / 2}

/-- Holomorphic coordinates on the product of the line and the page region. -/
def pageMap : ℂ × S → ℝ × M := discMap F.height F.page

/-- Holomorphic coordinates on the product of the line and the region outside the plug. -/
def backMap : ℂ × ℂ → ℝ × M := discMap F.backHeight F.back

/-- Holomorphic coordinates on the product of the line and the tube about the short orbit. -/
def tubeMap (q : ℂ × ℂ) : ℝ × M :=
  (q.1.im, F.short (-q.1.re, exp (-(q.1.re * F.short.rotation 0) * I) * q.2))

end PlugField

variable [MeasurableSpace M] [BorelSpace M] {thin : ℕ → Set (S × ℝ)}

/-- The paths of the sequence `P` solve the equations of the fields `F n` of the plug off the closed
sets `A n`. These contain the handles, shrink with them, and their times tend to `1` and `2`. -/
structure IsPlugSequence (F : ∀ n, PlugField o ι a b c (thin n) T L) (A : ℕ → Set M) (D : ℝ)
    (P : PathSequence o) : Prop where
  isThinning : IsThinning F
  field_eq (n : ℕ) : P.field n = (F n).toExactField
  isClosed (n : ℕ) : IsClosed (A n)
  handles_subset (n : ℕ) : (F n).handles ⊆ A n
  eventually_notMem (x : M) (hx : x ∈ (F 0).visible) : ∀ᶠ p in atTop ×ˢ 𝓝 x, p.2 ∉ A p.1
  eventually_time (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x ∈ A n, ∃ t : ℝ,
    (|t - 1| < ε ∨ |t - 2| < ε) ∧ (F 0).winding x = exp (2 * π / T * (t * I))
  isPathOn (n : ℕ) (S : ℝ) : LargeField.IsPathOn (P.field n).isFrame
    (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S (A n)ᶜ
    (P.path n)

/-- The paths are smooth, for large `n`. -/
theorem IsPlugSequence.eventually_isSmoothFamily {F : ∀ n, PlugField o ι a b c (thin n) T L}
    {A : ℕ → Set M} {D : ℝ} {P : PathSequence o} (hP : IsPlugSequence F A D P) :
    ∀ᶠ n in atTop, MonopoleFloer.IsSmoothFamily (P.path n) := by
  have h1 : (F 0).short (0, 0) ∈ (F 0).visible :=
    .inr ⟨(0, 0), by simpa using (F 0).short.radius_pos, rfl⟩
  filter_upwards [(hP.eventually_notMem _ h1).curry] with n hn
  exact ((hP.isPathOn n 1).isPathAt 0 (by simp) _ hn.self_of_nhds).smooth

end SeibergWitten.HeegaardPlug
