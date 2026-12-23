import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.HemisphereSplitting

/-!
# The sphere with one base point and no curves

The one-pointed diagram of the three-sphere of genus zero: its homology has rank one.
-/

noncomputable section

open Metric Set Function Module
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.Examples

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- The empty curve system on the sphere with the base point at `(0, 0, 1)`. -/
def emptySystem : CurveSystem S2 0 1 :=
  ⟨Fin.elim0, Fin.elim0, fun _ => ⟨EuclideanSpace.single 2 1, by simp⟩⟩

theorem alphaUnion_emptySystem : emptySystem.alphaUnion = ∅ := iUnion_of_empty _

theorem betaUnion_emptySystem : emptySystem.betaUnion = ∅ := iUnion_of_empty _

theorem crossings_emptySystem : emptySystem.crossings = ∅ := by
  rw [CurveSystem.crossings, alphaUnion_emptySystem, empty_inter]

theorem mem_complement_emptySystem (z : S2) : z ∈ emptySystem.complement := by
  simp [CurveSystem.complement, alphaUnion_emptySystem, betaUnion_emptySystem]

instance : PreconnectedSpace S2 :=
  Subtype.preconnectedSpace (isPreconnected_sphere (by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)

theorem existsUnique_base_emptySystem {U : Set S2} (hU : U = univ) (z : S2) :
    ∃! i, emptySystem.base i ∈ connectedComponentIn U z := by
  subst hU
  refine ⟨0, ?_, fun j _ => Subsingleton.elim _ _⟩
  simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]

/-- The sphere with one base point and no curves, as a pointed Heegaard diagram. -/
def emptyDiagram : PointedHeegaardDiagram where
  surface := S2
  orientation := roundSphere
  genus := 0
  numBasepoints := 1
  isSurfaceOfGenus := isSurfaceOfType_sphere
  numBasepoints_pos := one_pos
  curves := emptySystem
  alpha_circle i := i.elim0
  beta_circle i := i.elim0
  alpha_disjoint i := i.elim0
  beta_disjoint i := i.elim0
  isTransverse p hp := absurd hp (crossings_emptySystem ▸ notMem_empty p)
  base_mem_complement i := mem_complement_emptySystem _
  existsUnique_base_alpha z _ :=
    existsUnique_base_emptySystem (by rw [alphaUnion_emptySystem, compl_empty]) z
  existsUnique_base_beta z _ :=
    existsUnique_base_emptySystem (by rw [betaUnion_emptySystem, compl_empty]) z

theorem subsingleton_region_emptySystem : Subsingleton emptySystem.Region :=
  have : PreconnectedSpace emptySystem.complement := Subtype.preconnectedSpace (by
    rw [eq_univ_of_forall mem_complement_emptySystem]; exact isPreconnected_univ)
  inferInstance

theorem eq_zero_of_base_emptySystem {φ : emptySystem.Chain}
    (h : ∀ i, emptySystem.mult φ (emptySystem.base i) = 0) : φ = 0 := funext fun R => by
  have := subsingleton_region_emptySystem
  have h0 := h 0
  rw [CurveSystem.mult, dif_pos (mem_complement_emptySystem _)] at h0
  exact Subsingleton.elim R _ ▸ h0

/-- The empty diagram is nice: its only region holds the base point. -/
theorem isNice_emptyDiagram : emptyDiagram.IsNice := fun R hR => by
  refine absurd ?_ (hR (0 : Fin 1))
  have := subsingleton_region_emptySystem
  exact ⟨⟨_, mem_complement_emptySystem _⟩, Subsingleton.elim (α := emptySystem.Region) _ _, rfl⟩

/-- The empty diagram is admissible. -/
theorem isAdmissible_emptyDiagram : emptyDiagram.IsAdmissible :=
  fun _ hφ _ => eq_zero_of_base_emptySystem hφ.2

/-- The empty diagram has one generator. -/
theorem card_generator_emptyDiagram : Nat.card emptyDiagram.curves.Generator = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨⟨fun _ _ => CurveSystem.Generator.ext (funext fun i => i.elim0)⟩,
    ⟨⟨fun i => i.elim0, Equiv.refl _, fun i => i.elim0⟩⟩⟩

/-- The homology of the empty diagram has rank one. -/
theorem finrank_combinatorialHFHat_emptyDiagram : finrank (ZMod 2)
    (emptyDiagram.combinatorialHFHat isNice_emptyDiagram isAdmissible_emptyDiagram) = 1 := by
  have hc : ∀ x y, emptyDiagram.curves.boundaryCoeff emptyDiagram.orientation x y = 0 := by
    intro x y
    rw [CurveSystem.boundaryCoeff]
    have key : ∀ n φ, 0 < n →
        ¬ emptyDiagram.curves.IsEmptyEmbeddedPolygon emptyDiagram.orientation n x y φ := by
      intro n φ hn h
      have := h.card_vertices
      rw [show emptyDiagram.curves.vertices emptyDiagram.orientation φ = ∅ from
        eq_empty_of_forall_notMem fun p hp =>
          (crossings_emptySystem ▸ notMem_empty p) hp.1, ncard_empty] at this
      omega
    have : IsEmpty {φ : emptyDiagram.curves.Chain //
        emptyDiagram.curves.IsEmptyEmbeddedPolygon emptyDiagram.orientation 1 x y φ ∨
          emptyDiagram.curves.IsEmptyEmbeddedPolygon emptyDiagram.orientation 2 x y φ} :=
      ⟨fun φ => φ.2.elim (key 1 _ one_pos) (key 2 _ two_pos)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
  rw [emptyDiagram.finrank_combinatorialHFHat_of_boundaryCoeff_eq_zero isNice_emptyDiagram
    isAdmissible_emptyDiagram hc, card_generator_emptyDiagram]

theorem boundsDiscSystem_hemi_empty (s : Bool) (c : Fin 0 → Set SphereThree) :
    BoundsDiscSystem (hemi s) (hemi true ∩ hemi false) c :=
  boundsDiscSystem_of_ball (isClosed_le continuous_const (continuous_const.mul (by fun_prop)))
    ⟨hemiHomeomorph s⟩

/-- The empty diagram is a diagram of the three-sphere. -/
theorem definesManifold_emptyDiagram : emptyDiagram.DefinesManifold SphereThree :=
  ⟨equatorEmbedding, hemi true, hemi false, isEmbedding_equatorEmbedding,
    isHeegaardSplitting_hemi, range_equatorEmbedding,
    boundsDiscSystem_hemi_empty true _, boundsDiscSystem_hemi_empty false _⟩

end Canon.Floer.Heegaard.Examples

end
