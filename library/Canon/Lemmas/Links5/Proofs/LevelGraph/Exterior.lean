/-
The common exterior of the two knots of a gluing.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Setting
import Canon.Lemmas.Published5.TubeExterior

/-!
# The common exterior of two knots

The tubes of radius one half about the two knots of a `Canon.SpherePair.Gluing` have exteriors that
the map of the complements identifies. On the boundary it turns the longitudes of one knot into
curves that wind about the other.

## Main definitions and results

* `Links5.LevelGraph.halfTube`: a tube with the discs of radius one half as its unit discs.
* `Links5.LevelGraph.exteriorMap`: the identification of the exteriors.
* `Links5.LevelGraph.exteriorMap_torus`: the identification on the boundary.
-/

open Set Topology
open Canon (coreCircle)
open Canon.SpherePair (Gluing)
open Published5 (IsTube)

noncomputable section

namespace Links5.LevelGraph

section Tube

variable {M : Type*} [TopologicalSpace M] {f : Circle × ℂ → M}

/-- A tube with the discs of radius one half as its unit discs. -/
def halfTube (f : Circle × ℂ → M) (p : Circle × ℂ) : M := f (p.1, p.2 / 2)

/-- It is an open embedding too. -/
theorem isOpenEmbedding_halfTube (hf : IsOpenEmbedding f) : IsOpenEmbedding (halfTube f) := by
  refine hf.comp (f := fun p : Circle × ℂ => (p.1, p.2 / 2)) ?_
  simp only [div_eq_mul_inv]
  exact ((Homeomorph.refl Circle).prodCongr
    (Homeomorph.mulRight₀ (2 : ℂ)⁻¹ (by simp))).isOpenEmbedding

/-- An open embedding of the product of the circle and the plane is a tube. -/
theorem isTube_halfTube (hf : IsOpenEmbedding f) : IsTube (halfTube f) 2 :=
  .of_isOpenEmbedding (isOpenEmbedding_halfTube hf)

omit [TopologicalSpace M] in
/-- The points of the open tube of radius one half. -/
theorem mem_openTube_halfTube {x : M} :
    x ∈ IsTube.openTube (halfTube f) ↔ ∃ z w, ‖w‖ < 1 / 2 ∧ f (z, w) = x := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.1, p.2 / 2, ?_, rfl⟩
    rw [norm_div, Complex.norm_ofNat]
    exact div_lt_div_of_pos_right hp two_pos
  · rintro ⟨z, w, hw, rfl⟩
    refine ⟨(z, w * 2), ?_, by simp [halfTube]⟩
    show ‖w * 2‖ < 1
    rw [norm_mul, Complex.norm_ofNat]
    linarith

omit [TopologicalSpace M] in
/-- The core lies in the open tube. -/
theorem coreCircle_subset : coreCircle f ⊆ IsTube.openTube (halfTube f) := by
  rintro _ ⟨z, rfl⟩
  exact mem_openTube_halfTube.2 ⟨z, 0, by simp, rfl⟩

end Tube

variable (S : Gluing)

/-- The map of the complements keeps the open tube of radius one half. -/
theorem map_mem_openTube {x : S.source.carrier} (hx : x ∉ coreCircle S.tube) :
    S.map x ∈ IsTube.openTube (halfTube S.dualTube) ↔ x ∈ IsTube.openTube (halfTube S.tube) := by
  have key : ∀ (S : Gluing) {x : S.source.carrier}, x ∉ coreCircle S.tube →
      x ∈ IsTube.openTube (halfTube S.tube) → S.map x ∈ IsTube.openTube (halfTube S.dualTube) := by
    intro S x hx h
    obtain ⟨z, w, hw, rfl⟩ := mem_openTube_halfTube.1 h
    have hw0 : w ≠ 0 := fun h => hx ⟨z, by rw [h]⟩
    exact mem_openTube_halfTube.2 ⟨_, w, hw, (S.map_tube z w hw0).symm⟩
  refine ⟨fun h => ?_, key S hx⟩
  have hx' : S.map x ∉ coreCircle S.dualTube := S.image_map.subset ⟨x, hx, rfl⟩
  have h' := key S.symm hx' h
  rwa [show S.symm.map (S.map x) = x from S.invMap_map hx] at h'

/-- The knot is not in the exterior. -/
theorem notMem_coreCircle {M : Type*} [TopologicalSpace M] {f : Circle × ℂ → M}
    (x : IsTube.Exterior (halfTube f)) : (x : M) ∉ coreCircle f := fun h =>
  x.2 (coreCircle_subset h)

/-- **The exteriors of the two knots are the same space.** -/
def exteriorMap : IsTube.Exterior (halfTube S.tube) ≃ₜ IsTube.Exterior (halfTube S.dualTube) where
  toFun x := ⟨S.map x, fun h => x.2 ((map_mem_openTube S (notMem_coreCircle x)).1 h)⟩
  invFun y := ⟨S.invMap y, fun h => y.2 ((map_mem_openTube S.symm (notMem_coreCircle y)).1 h)⟩
  left_inv x := Subtype.ext (S.invMap_map (notMem_coreCircle x))
  right_inv y := Subtype.ext (S.map_invMap (notMem_coreCircle y))
  continuous_toFun := Continuous.subtype_mk (S.contMDiffOn_map.continuousOn.comp_continuous
    continuous_subtype_val notMem_coreCircle) _
  continuous_invFun := Continuous.subtype_mk (S.symm.contMDiffOn_map.continuousOn.comp_continuous
    continuous_subtype_val notMem_coreCircle) _

/-- The identification turns the boundary tori into each other. -/
theorem exteriorMap_torus (z w : Circle) :
    exteriorMap S ((isTube_halfTube S.tube_isOpenEmbedding).torus (z, w)) =
      (isTube_halfTube S.dualTube_isOpenEmbedding).torus (z * w ^ (-S.framing), w) := by
  refine Subtype.ext ?_
  show S.map (S.tube (z, w / 2)) = S.dualTube (z * w ^ (-S.framing), w / 2)
  have h := S.map_tube_exp z (w : ℂ).arg (r := 1 / 2) (by norm_num)
  rw [Circle.exp_arg] at h
  convert h using 3 <;> push_cast <;> ring_nf

end Links5.LevelGraph

end
