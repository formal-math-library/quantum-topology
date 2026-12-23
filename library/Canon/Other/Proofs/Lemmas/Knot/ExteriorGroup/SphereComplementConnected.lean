import Canon.Other.Proofs.Knot.Sphere.KnotGroup
import Canon.Other.Proofs.Lemmas.Knot.ComplementConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The complement of a link in the sphere is path connected

More generally so is the complement of a compact set of space whose complement in space is.
-/

noncomputable section

open Set

namespace Canon

/-- The complement in the three-sphere of a compact subset of space with path-connected complement
is path connected: the added point is not isolated. -/
theorem pathConnectedSpace_compl_image_toSphereThree {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsCompact C) (h : IsPathConnected Cᶜ) :
    PathConnectedSpace ↥(toSphereThree '' C)ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have hop : IsOpen (toSphereThree '' C)ᶜ :=
    (hC.image continuous_toSphereThree).isClosed.isOpen_compl
  rw [← isPathConnected_iff_pathConnectedSpace, ← hop.isConnected_iff_isPathConnected]
  have hc : IsConnected (toSphereThree '' Cᶜ) :=
    h.isConnected.image _ continuous_toSphereThree.continuousOn
  refine hc.subset_closure ?_ fun q hq => ?_
  · rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
    exact hp (toSphereThree_injective e ▸ hp')
  have hsub : (toSphereThree '' C)ᶜ ∩ {SphereThree.northPole}ᶜ ⊆ toSphereThree '' Cᶜ :=
    fun z ⟨hz, hz'⟩ => ⟨ofSphereThree z,
      fun h => hz ⟨_, h, toSphereThree_ofSphereThree hz'⟩, toSphereThree_ofSphereThree hz'⟩
  refine closure_mono hsub ?_
  have hd : Dense ({SphereThree.northPole}ᶜ : Set SphereThree) := by
    refine dense_compl_singleton_iff_not_open.2 fun ho => ?_
    have : ConnectedSpace SphereThree := Subtype.connectedSpace
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
    have h := IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ (singleton_nonempty _)
    exact toSphereThree_ne_northPole 0 ((Set.ext_iff.1 h (toSphereThree 0)).2 (mem_univ _))
  exact hd.open_subset_closure_inter hop hq

namespace Link

variable (L : Link)

/-- The complement of the image of a link in the three-sphere is path connected. -/
theorem pathConnectedSpace_compl_sphereImage : PathConnectedSpace ↥(L.sphereImage)ᶜ :=
  pathConnectedSpace_compl_image_toSphereThree L.isCompact_image L.isPathConnected_complement

end Link

end Canon

end
