/-
Basic lemmas on isotopy of homeomorphisms.
-/
import Canon.Topology.Isotopy
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Lemmas on isotopy of homeomorphisms

`Homeomorph.IsotopicB` is an equivalence relation, it is compatible with composition, isotopic
homeomorphisms are homotopic, and in a topological group left translation by an element joined
to `1` by a path is isotopic to the identity.
-/

open scoped unitInterval

namespace Homeomorph

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Unfolding of `Homeomorph.IsotopicB`: a continuous map on `[0,1] × X` that starts at `f`, ends at
`g` and whose stages are all homeomorphisms. -/
theorem isotopic_iff {f g : X ≃ₜ Y} :
    f.IsotopicB g ↔ ∃ F : C(I × X, Y), (∀ x, F (0, x) = f x) ∧ (∀ x, F (1, x) = g x) ∧
      ∀ t : I, IsHomeomorph fun x => F (t, x) := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.toContinuousMap, F.map_zero_left, F.map_one_left, fun t => F.prop t⟩
  · rintro ⟨F, h0, h1, hF⟩
    exact ⟨⟨⟨F, h0, h1⟩, fun t => hF t⟩⟩

/-- Every homeomorphism is isotopic to itself. -/
theorem IsotopicB.refl (f : X ≃ₜ Y) : f.IsotopicB f :=
  ContinuousMap.HomotopicWith.refl _ f.isHomeomorph

/-- Isotopy of homeomorphisms is symmetric. -/
theorem IsotopicB.symm {f g : X ≃ₜ Y} (h : f.IsotopicB g) : g.IsotopicB f :=
  ContinuousMap.HomotopicWith.symm h

/-- Isotopy of homeomorphisms is transitive. -/
theorem IsotopicB.trans {f g k : X ≃ₜ Y} (h₁ : f.IsotopicB g) (h₂ : g.IsotopicB k) :
    f.IsotopicB k :=
  ContinuousMap.HomotopicWith.trans h₁ h₂

/-- Isotopy is an equivalence relation on the homeomorphisms from `X` to `Y`. -/
theorem isotopic_equivalence : Equivalence (IsotopicB (X := X) (Y := Y)) :=
  ⟨IsotopicB.refl, IsotopicB.symm, IsotopicB.trans⟩

/-- Isotopic homeomorphisms are homotopic as continuous maps. -/
theorem IsotopicB.homotopic {f g : X ≃ₜ Y} (h : f.IsotopicB g) :
    ContinuousMap.Homotopic (f : C(X, Y)) (g : C(X, Y)) :=
  h.map fun F => F.toHomotopy

/-- Composites of isotopic homeomorphisms are isotopic. -/
theorem IsotopicB.trans_homeomorph {f g : X ≃ₜ Y} {f' g' : Y ≃ₜ Z} (h : f.IsotopicB g)
    (h' : f'.IsotopicB g') : (f.trans f').IsotopicB (g.trans g') := by
  obtain ⟨F, h0, h1, hF⟩ := isotopic_iff.1 h
  obtain ⟨F', h0', h1', hF'⟩ := isotopic_iff.1 h'
  refine isotopic_iff.2 ⟨⟨fun p => F' (p.1, F p), by fun_prop⟩, ?_, ?_, ?_⟩
  · intro x
    simp [h0, h0']
  · intro x
    simp [h1, h1']
  · intro t
    exact (hF' t).comp (hF t)

/-- In a topological group, left translation by an element joined to `1` by a path is isotopic to
the identity. -/
theorem isotopic_refl_mulLeft {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    {a : G} (γ : Path (1 : G) a) : (Homeomorph.refl G).IsotopicB (Homeomorph.mulLeft a) := by
  refine isotopic_iff.2 ⟨⟨fun p => γ p.1 * p.2, by fun_prop⟩, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x
    simp
  · intro t
    exact (Homeomorph.mulLeft (γ t)).isHomeomorph

end Homeomorph
