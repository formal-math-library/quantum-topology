/-
The maps of moves between diagrams of genus zero.
-/
import Canon.Lemmas.FloerTheory.Naturality.System.EdgeValues
import Canon.Lemmas.FloerTheory.TriangleStepTests.GenusZeroMaps
import Canon.Lemmas.StatementNotions.StepMap.PointDiagram
import Canon.StatementNotions.StepMap

/-!
# Moves in genus zero

The map of every move between two diagrams of genus zero carries the generator at each level to the
generator at that level, and this determines it.

## Main results

* `StatementNotions.apply_generatorClass`: the value of the map of a move.
* `StatementNotions.eq_of_isStepMap_of_genus_eq_zero`: two diagrams of genus zero have one such map.
-/

open FloerTheory.StabilisationValue FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s} {m m' : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- The class of the generator `x` at the level `j` of a vertex of genus zero. -/
def generatorClass (n : FloerVertex X f s) (h0 : n.diagram.genus = 0)
    (x : n.diagram.spinGenerators s) (j : f.levels) : n.floerGroup :=
  singleClass (fun x y => levelCount_eq_zero_of_genus_eq_zero h0 n.path x.1 y.1) x j

/-- **The value of the map of a move in genus zero**: the generator keeps its level. -/
theorem apply_generatorClass (h : IsStepMap n n' m) (h0 : n.diagram.genus = 0)
    (h1 : n'.diagram.genus = 0) (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s)
    (j : f.levels) : m (generatorClass n h0 x j) = generatorClass n' h1 y j := by
  have key : ∀ {n n' : FloerVertex X f s} {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
      {h : n.diagram.Surface → n'.diagram.Surface} (h0 : n.diagram.genus = 0)
      (h1 : n'.diagram.genus = 0) (_ : InducesOnHomology (levelMap (pointCoefficient
        fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
          Carries h x.1.1 y.1.1) f.levels) m) (x : n.diagram.spinGenerators s)
      (y : n'.diagram.spinGenerators s), m (generatorClass n h0 x j) = generatorClass n' h1 y j :=
    fun {n n' m h} h0 h1 hm x y => by
      have := subsingleton_spinGenerators (s := s) h1
      exact apply_single _ _ hm (carries_of_eq_zero (by omega) (by omega) h _ _)
        (fun _ _ => Subsingleton.elim _ _) j
  induction h with
  | diffeomorphism d _ m hm =>
    obtain ⟨-, h, -, hi⟩ := hm
    exact key h0 h1 hi x y
  | @continuation n J hJ m hm =>
    have := subsingleton_spinGenerators (s := s) h0
    obtain rfl : n.path = J := FloerTheory.NaturalitySystem.path_eq_of_genus_eq_zero h0 _ _
    obtain rfl := (FloerTheory.NaturalitySystem.isMap_continuation_iff_of_genus_eq_zero n h0 m).1 hm
    rw [Subsingleton.elim x y]
    rfl
  | perturbation _ _ _ m hm => exact key h0 h1 hm x y
  | upper σ m hm =>
    exact key h0 h1 ((FloerTheory.TriangleStepTests.isMap_upper_iff σ h0 m).1 hm) x y
  | lower σ m hm =>
    exact key h0 h1 ((FloerTheory.TriangleStepTests.isMap_lower_iff σ h0 m).1 hm) x y
  | stabilisation K _ _ ε J' hst =>
    have := hst.1
    omega
  | symm e _ ih => exact e.symm_apply_eq.2 (ih h1 h0 y x).symm

/-- **Two vertices of genus zero have at most one map of a move.** -/
theorem eq_of_isStepMap_of_genus_eq_zero (h : IsStepMap n n' m) (h' : IsStepMap n n' m')
    (h0 : n.diagram.genus = 0) (h1 : n'.diagram.genus = 0) : m = m' := by
  rcases isEmpty_or_nonempty (n'.diagram.spinGenerators s) with h2 | ⟨⟨y⟩⟩
  · exact LinearMap.ext fun v => (subsingleton_levelHomology h2 _ _).elim _ _
  · exact linearMap_ext_singleClass _ fun x j =>
      (apply_generatorClass h h0 h1 x y j).trans (apply_generatorClass h' h0 h1 x y j).symm

end StatementNotions

end
