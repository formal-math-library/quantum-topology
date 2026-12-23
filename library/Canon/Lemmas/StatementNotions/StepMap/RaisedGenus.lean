/-
The maps of moves that raise the genus.
-/
import Canon.Lemmas.FloerTheory.Naturality.System.TorusEdge
import Canon.Lemmas.StatementNotions.StepMap.Genus
import Canon.Lemmas.StatementNotions.StepMap.PointDiagram
import Canon.StatementNotions.StepMap

/-!
# Moves that raise the genus

A move that raises the genus is a stabilisation, with the map of one.  On the three-sphere this
leaves one isomorphism from a diagram of genus zero to the standard one of genus one.

## Main results

* `StatementNotions.exists_isStabilisationEdgeMap`: moves that raise the genus.
* `StatementNotions.eq_of_isStepMap_torus`: one isomorphism is the map of a move to the standard
  diagram of genus one of the three-sphere.
-/

open FloerTheory FloerAnalysis HeegaardFloer

open StabilisationExample (baseSphere)

open scoped Manifold ContDiff Polynomial

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s} {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- **A move that raises the genus** is a stabilisation of a strongly admissible diagram in general
position with a long neck, and its map is the map of one. -/
theorem exists_isStabilisationEdgeMap (h : IsStepMap n n' m)
    (hg : n.diagram.genus < n'.diagram.genus) :
    ∃ (K : StabilisationDatum n.diagram n.path) (ε : ℝ) (J' : n'.diagram.StructurePath),
      n.diagram.IsAdmissibleFor Flavour.minus s ∧ K.IsGeneralPosition s ∧ IsLongNeck K ε s J' ∧
        IsStabilisationEdgeMap n n' K ε J' m := by
  let P (n n' : FloerVertex X f s) (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop :=
    ∃ (K : StabilisationDatum n.diagram n.path) (ε : ℝ) (J' : n'.diagram.StructurePath),
      n.diagram.IsAdmissibleFor Flavour.minus s ∧ K.IsGeneralPosition s ∧ IsLongNeck K ε s J' ∧
        IsStabilisationEdgeMap n n' K ε J' m
  suffices (n.diagram.genus < n'.diagram.genus → P n n' m) ∧
      (n'.diagram.genus < n.diagram.genus → ∃ e : n'.floerGroup ≃ₗ[(ZMod 2)[X]] n.floerGroup,
        P n' n e.toLinearMap ∧ m = e.symm.toLinearMap) from this.1 hg
  clear hg
  have same {n n' : FloerVertex X f s} {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
      (h : n'.diagram.genus = n.diagram.genus) : (n.diagram.genus < n'.diagram.genus → P n n' m) ∧
      (n'.diagram.genus < n.diagram.genus → ∃ e : n'.floerGroup ≃ₗ[(ZMod 2)[X]] n.floerGroup,
        P n' n e.toLinearMap ∧ m = e.symm.toLinearMap) :=
    ⟨fun h' => absurd h h'.ne', fun h' => absurd h h'.ne⟩
  induction h with
  | diffeomorphism d _ m hm => exact same hm.2.choose_spec.1.1.1
  | continuation m hm => exact same rfl
  | perturbation _ _ hh => exact same hh.1
  | upper σ m hm => exact same (genus_eq_of_upperStep σ)
  | lower σ m hm => exact same (genus_eq_of_lowerStep σ)
  | stabilisation K hs hK ε J' hst hl m hm =>
    exact ⟨fun _ => ⟨K, ε, J', hs, hK, hl, hm⟩, fun h => absurd hst.1 (by omega)⟩
  | symm e _ ih =>
    refine ⟨fun h => ?_, fun h => ⟨e, ih.1 h, rfl⟩⟩
    obtain ⟨e', he', h'⟩ := ih.2 h
    obtain rfl := LinearEquiv.toLinearMap_injective h'
    exact he'

/-- **The one isomorphism of a move to genus one**: from a diagram of genus zero of the three-sphere
to its standard diagram of genus one, at most one bijective map is the map of a move. -/
theorem eq_of_isStepMap_torus {s : baseSphere.SpinClass} {n : FloerVertex baseSphere f s}
    (h0 : n.diagram.genus = 0)
    {m m' : n.floerGroup →ₗ[(ZMod 2)[X]] (StabilisedVertexValues.vertex f s).floerGroup}
    (h : IsStepMap n (StabilisedVertexValues.vertex f s) m)
    (h' : IsStepMap n (StabilisedVertexValues.vertex f s) m') (hb : Function.Bijective m)
    (hb' : Function.Bijective m') : m = m' := by
  have hg : n.diagram.genus < (StabilisedVertexValues.vertex f s).diagram.genus :=
    h0.trans_lt one_pos
  have := subsingleton_spinGenerators (s := s) h0
  obtain ⟨_, _, _, -, -, -, h⟩ := exists_isStabilisationEdgeMap h hg
  obtain ⟨_, _, _, -, -, -, h'⟩ := exists_isStabilisationEdgeMap h' hg
  exact NaturalitySystem.eq_of_isStabilisationEdgeMap_stabilisedBase h h' hb hb'

end StatementNotions
