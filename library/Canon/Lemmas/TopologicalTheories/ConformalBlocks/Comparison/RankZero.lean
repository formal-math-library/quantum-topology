/-
Connected marked surfaces of rank zero.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutExistence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Homogeneity
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Lemmas.Surface.SmoothClassification

/-!
# Connected surfaces of rank zero

A connected surface of positive genus has a map to the circle without lift, so a non-separating
cut, and then a class which is not zero.  So a connected surface of rank zero is a sphere, and
marked spheres are standard.

## Main results

* `FarTopology.ConformalBlocks.genus_eq_zero_of_hasRankLE`: rank zero is genus zero.
* `FarTopology.ConformalBlocks.exists_markedDiffeo_standardSphere`: standard spheres.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Set Module
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **Rank zero is genus zero.** -/
theorem genus_eq_zero_of_hasRankLE {Y : MarkedSurface} [ConnectedSpace Y.surface.carrier]
    (hY : HasRankLE 0 Y) {g : ℕ} (hg : Surface.IsOfType Y.surface.carrier g 0 0) : g = 0 := by
  by_contra hne
  obtain ⟨f, hf⟩ : ∃ f : C(Y.surface.carrier, Circle),
      ¬∃ θ : C(Y.surface.carrier, ℝ), ∀ x, Circle.exp (θ x) = f x := by
    by_contra! h
    have : Subsingleton (Bruschlinsky.H1 Y.surface.carrier) := by
      refine subsingleton_of_forall_eq 0 fun a => ?_
      obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
      obtain ⟨θ, hθ⟩ := h u
      exact Bruschlinsky.cls_eq_zero_iff.2 ⟨θ, fun x => (hθ x).symm⟩
    have h2 := hg.finrank_H1.2.2 rfl
    rw [finrank_zero_of_subsingleton] at h2
    omega
  obtain ⟨D, hD⟩ := exists_surfaceCut_of_no_lift f hf
  have := connectedSpace_of_glueing D.glueing
  obtain ⟨b, -, hb⟩ := exists_class_crossing_seam D.glueing
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) D.target.surface.carrier
  have := isTorsionFree_singularCohomologyB_one D.target.surface.carrier
  have h3 := (hasRankLE_iff D.diffeo 0).1 hY (D.glueing.seam (D.source.ray D.fst))
  rw [componentClasses_eq_top_of_connected, finrank_top] at h3
  have : Nontrivial (singularCohomologyB ℤ D.target.surface.carrier ℤ 1) := ⟨⟨_, 0, hb⟩⟩
  have hpos : 0 < finrank ℤ (singularCohomologyB ℤ D.target.surface.carrier ℤ 1) :=
    Module.finrank_pos
  exact h3.not_gt hpos

/-- A connected marked surface has a genus: read it over the half-plane, without boundary. -/
theorem exists_isOfType_of_connected (Y : MarkedSurface) [ConnectedSpace Y.surface.carrier] :
    ∃ g : ℕ, Surface.IsOfType Y.surface.carrier g 0 0 := by
  let Φ := Manifold.OverHalfSpace.diffeomorph 2 Y.surface.carrier ∞
  obtain ⟨oK, -⟩ := (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    Y.surface.orientation Φ).exists
  have e := Φ.toHomeomorph
  have := e.t2Space
  have := e.compactSpace
  have : ConnectedSpace (Manifold.OverHalfSpace 2 Y.surface.carrier) :=
    e.surjective.connectedSpace e.continuous
  obtain ⟨x⟩ : Nonempty Y.surface.carrier := inferInstance
  obtain ⟨g, hg⟩ := Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty oK
    ModelWithCorners.Boundaryless.boundary_eq_empty (e x)
  exact ⟨g, hg.of_homeomorph (((Homeomorph.setCongr
    (PreconnectedSpace.connectedComponent_eq_univ (e x))).trans (Homeomorph.Set.univ _)).trans
      e.symm)⟩

/-- **A connected surface of rank zero is a standard sphere**, with any numbering. -/
theorem exists_markedDiffeo_standardSphere {Y : MarkedSurface}
    [ConnectedSpace Y.surface.carrier] (hY : HasRankLE 0 Y) (n : ℕ) (e : Fin n ≃ Y.points) :
    ∃ f : Morphism.MarkedDiffeo Y (standardSphere n),
      ∀ j, f.1 (e j) = (standardNumbering n j).1 := by
  classical
  obtain ⟨g, hg'⟩ := exists_isOfType_of_connected Y
  obtain rfl := genus_eq_zero_of_hasRankLE hY hg'
  have hs : Surface.IsOfType (BordismB.ClosedOrientedManifold.sphere 2).carrier 0 0 0 :=
    Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)
  obtain ⟨φ, hφ⟩ := Surface.exists_diffeomorph_of_isOfType Y.surface.orientation
    (BordismB.ClosedOrientedManifold.sphere 2).orientation hg' hs
  let P := Y.points.map φ.toEquiv.toEmbedding
  have hmem : ∀ q : P, φ.symm q ∈ Y.points := fun q => by
    obtain ⟨y, hy, hq⟩ := Finset.mem_map.1 q.2
    rw [← hq]
    exact (φ.symm_apply_apply y).symm ▸ hy
  let r : ∀ q : P, Module.RaySpace (TangentSpace (𝓡 2)
      (q : (BordismB.ClosedOrientedManifold.sphere 2).carrier)) := fun q =>
    Module.Ray.map (φ.mfderivToContinuousLinearEquiv (by simp) (φ.symm q)).toLinearEquiv
      (Y.ray ⟨φ.symm q, hmem q⟩)
  have hmk : Morphism.IsMarkedDiffeo Y (markedSphere P r) φ := by
    refine ⟨hφ, ?_, fun p hp => ?_⟩
    · exact (Finset.coe_map φ.toEquiv.toEmbedding Y.points).symm
    · have key : ∀ (y : Y.surface.carrier) (hy : y ∈ Y.points), y = (p : Y.surface.carrier) →
          (Module.Ray.map (φ.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv
            (Y.ray ⟨y, hy⟩) : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) =
          Module.Ray.map (φ.mfderivToContinuousLinearEquiv (by simp)
            (p : Y.surface.carrier)).toLinearEquiv (Y.ray p) := by
        rintro y hy rfl
        rfl
      exact key _ (hmem ⟨φ p, hp⟩) (φ.symm_apply_apply _)
  let e' : Fin n ≃ P := e.trans
    { toFun := fun y => ⟨φ y, Finset.mem_map_of_mem _ y.2⟩
      invFun := fun q => ⟨φ.symm q, hmem q⟩
      left_inv := fun y => Subtype.ext (φ.symm_apply_apply y)
      right_inv := fun q => Subtype.ext (φ.apply_symm_apply q) }
  obtain ⟨f, hf⟩ := BordismB.MarkedSurface.exists_markedDiffeo_standardSphere P r e'
  exact ⟨Morphism.MarkedDiffeo.trans (⟨φ, hmk⟩ : Morphism.MarkedDiffeo Y (markedSphere P r)) f,
    fun j => hf j⟩

end FarTopology.ConformalBlocks
