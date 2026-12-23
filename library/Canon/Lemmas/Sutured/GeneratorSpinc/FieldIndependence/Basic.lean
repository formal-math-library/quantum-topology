/-
Diagrams with one surface and the same circles, and the classes they give to a set of crossings.
-/
import Canon.Sutured.GeneratorSpinc

/-!
# Diagrams with the same curves

Two balanced diagrams of one sutured manifold can have the same surface and the same circles but
different fields.  The class of a generator is then compared through the set of its crossings in
the manifold.  The diagrams are aligned if their heights agree near `R₋` and near `R₊` and their
fields near the part of the annuli between the extreme levels.

## Main definitions

* `Sutured.BalancedDiagram.SameCurves D D'`, `Sutured.BalancedDiagram.IsAligned D D' c`.
* `Sutured.BalancedDiagram.HasClassAt D P s`: the generator with the crossings `P` has class `s`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The two diagrams have one surface in the manifold and the same lower and upper circles. -/
structure SameCurves (D D' : BalancedDiagram γ) : Prop where
  /-- The surfaces agree. -/
  range_inclusion : range D'.inclusion = range D.inclusion
  /-- The lower circles agree. -/
  lower : D'.inclusion '' Manifold3.circleSet D'.lower = D.inclusion '' Manifold3.circleSet D.lower
  /-- The upper circles agree. -/
  upper : D'.inclusion '' Manifold3.circleSet D'.upper = D.inclusion '' Manifold3.circleSet D.upper

/-- The diagrams have the same curves, one height below `c` and above `-c`, and one field near the
boundary between these levels. -/
structure IsAligned (D D' : BalancedDiagram γ) (c : ℝ) : Prop where
  /-- The curves agree. -/
  sameCurves : SameCurves D D'
  /-- The level is not the bottom. -/
  neg_one_lt : -1 < c
  /-- The level is below the middle. -/
  neg : c < 0
  /-- The lower zeros lie above it. -/
  lt_lowerZero : (∀ i, c < D.height (D.lowerZero i)) ∧ ∀ i, c < D'.height (D'.lowerZero i)
  /-- The upper zeros lie below its negative. -/
  upperZero_lt : (∀ j, D.height (D.upperZero j) < -c) ∧ ∀ j, D'.height (D'.upperZero j) < -c
  /-- The heights agree at the bottom. -/
  bottom : ∀ q, D.height q ≤ c ∨ D'.height q ≤ c → D'.height q = D.height q
  /-- The heights agree at the top. -/
  top : ∀ q, -c ≤ D.height q ∨ -c ≤ D'.height q → D'.height q = D.height q
  /-- The fields agree near the boundary between the levels. -/
  boundary : ∃ W : Set M, IsOpen W ∧
    (𝓡∂ 3).boundary M ∩ {q | c ≤ D.height q ∧ D.height q ≤ -c} ⊆ W ∧
      ∀ q ∈ W, D'.field q = D.field q

/-- The generator whose crossings are the set `P` of points of the manifold has the class `s`. -/
def HasClassAt (D : BalancedDiagram γ) (P : Set M) (s : γ.Spinc) : Prop :=
  ∃ (x : D.Generator) (p : Fin D.size → D.Surface),
    SymmetricProductSpace.mk p = (x : D.SymProduct) ∧ range (D.inclusion ∘ p) = P ∧
      D.IsGeneratorSpinc x s

/-- Having the same curves is symmetric. -/
theorem SameCurves.symm {D D' : BalancedDiagram γ} (h : SameCurves D D') : SameCurves D' D :=
  ⟨h.range_inclusion.symm, h.lower.symm, h.upper.symm⟩

end Sutured.BalancedDiagram
