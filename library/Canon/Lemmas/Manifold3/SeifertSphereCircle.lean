/-
The product of a circle and a sphere is Seifert fibred.
-/
import Canon.Lemmas.Manifold3.DiscNhds
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeModels
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Sphere

/-!
# The product Seifert fibration of `S¹ × S²`

* `Manifold3.nonempty_seifertFibration_circle_prod_sphere`: the product of the circle and the
  2-sphere is Seifert fibred by the circles `S¹ × {v}`.
* `Manifold3.locallyConnectedSpace_circle_prod_sphere`: it is locally connected.
-/

open Set Metric Topology
open scoped Manifold

namespace Manifold3

/-- The product of the circle and the 2-sphere is locally connected. -/
theorem locallyConnectedSpace_circle_prod_sphere :
    LocallyConnectedSpace (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  infer_instance

/-- The product of the circle and the 2-sphere admits a Seifert fibration, by the circles
`S¹ × {v}`. -/
theorem nonempty_seifertFibration_circle_prod_sphere :
    Nonempty (SeifertFibration (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  set S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hS : HasDiscNhds S := by
    intro x
    set φ := stereographic' 2 (-x)
    have ht : φ.target = univ := stereographic'_target _
    have hx : x ∈ φ.source := by
      rw [stereographic'_source]
      exact fun h => ne_neg_of_mem_unit_sphere ℝ x h
    let c : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
    let g : closedBall (0 : ℂ) 1 → S := fun z => φ.symm (c (z + c.symm (φ x)))
    have hg : Continuous g :=
      φ.continuousOn_symm.comp_continuous (by fun_prop) fun z => ht ▸ mem_univ _
    refine ⟨g, hg.isClosedEmbedding (fun z w h => Subtype.ext (add_right_cancel (c.injective
      (φ.symm.injOn (by simp [ht]) (by simp [ht]) h)))) |>.isEmbedding, ?_⟩
    have h1 : φ.source ∩ φ ⁻¹' (c '' ball (c.symm (φ x)) 1) ∈ 𝓝 x :=
      (φ.isOpen_inter_preimage (c.isOpenMap _ isOpen_ball)).mem_nhds
        ⟨hx, ⟨c.symm (φ x), mem_ball_self one_pos, c.apply_symm_apply _⟩⟩
    refine Filter.mem_of_superset h1 ?_
    rintro y ⟨hy, w, hw, hwy⟩
    refine ⟨⟨w - c.symm (φ x), by simpa [mem_closedBall, dist_eq_norm] using
      (mem_ball_iff_norm.1 hw).le⟩, ?_⟩
    show φ.symm (c (w - c.symm (φ x) + c.symm (φ x))) = y
    rw [sub_add_cancel, hwy, φ.left_inv hy]
  have ho : IsOrientableManifold (Circle × Manifold.OverHalfSpace 2 S) :=
    isOrientableManifold_circle_prod
      ⟨Manifold.OverHalfSpace.orientation 2 (Manifold.sphereOrientation 2)⟩
  have ho' : IsOrientableManifold (S × Circle) :=
    ho.of_homeomorph ((Homeomorph.prodComm _ _).trans
      ((Manifold.OverHalfSpace.diffeomorph 2 S 1).toHomeomorph.symm.prodCongr
        (Homeomorph.refl Circle)))
  exact ⟨(SeifertFibration.prodCircle hS ho').map (Homeomorph.prodComm _ _)⟩

end Manifold3
