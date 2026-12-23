/-
The strata of dimension zero.
-/
import Canon.Lemmas.OrientedStratified.TopStratum

/-!
# Point strata

* `OrientedStratified.Stratification.IsFrontierFinite.finite_stratum_zero`: a stratified manifold
  with finitely many strata has finitely many point strata.
-/

open Set Topology

universe u

namespace OrientedStratified.Stratification

variable {X : Type u} [TopologicalSpace X] {n : ℕ} (S : Stratification fullSpace n X)

/-- The points of the strata of dimension zero are isolated from one another. -/
theorem discreteTopology_stratum_zero : DiscreteTopology (S.stratum 0) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  obtain ⟨φ, hφ⟩ := exists_euclideanChart (S.strataAtlas 0) x
  convert φ.open_source
  exact ext fun y => ⟨fun h => h ▸ hφ, fun h => φ.injOn h hφ (Subsingleton.elim _ _)⟩

variable {S} in
/-- A stratified manifold with finitely many strata has finitely many point strata. -/
theorem IsFrontierFinite.finite_stratum_zero (h : S.IsFrontierFinite univ) :
    (S.stratum 0).Finite := by
  have := S.discreteTopology_stratum_zero
  have h0 (x : X) (hx : x ∈ S.stratum 0) : connectedComponentIn (S.stratum 0 ∩ univ) x = {x} := by
    rw [inter_univ, connectedComponentIn_eq_image hx, connectedComponent_eq_singleton,
      image_singleton]
  refine Finite.of_finite_image (f := fun x => connectedComponentIn (S.stratum 0 ∩ univ) x)
    (h.2.subset ?_) fun x hx y hy hxy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨0, x, ⟨hx, mem_univ x⟩, rfl⟩
  · exact singleton_injective ((h0 x hx).symm.trans (hxy.trans (h0 y hy)))

end OrientedStratified.Stratification
