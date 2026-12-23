import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.NotHomeomorph

/-!
# The level sphere of the thickened sphere

In the thickened sphere `S² × [0, 1]`, a compact 3-manifold with two boundary spheres, the middle
level `S² × {1 / 2}` is a 2-sphere that bounds no ball: the thickened sphere retracts onto it,
and a ball that it bounded would give a retraction of the closed 3-ball onto its boundary sphere.

## Main statements

* `Manifold3.ThickSphere.not_exists_isEmbedding_closedBall`: the level sphere is not the
  boundary sphere of a topologically embedded closed 3-ball.
* `Manifold3.ThickSphere.isTopologicalManifold`, `isTopologicalManifold_level`, `boundary_level`,
  `isClosed_level`, `isConnected_level`: the level sphere is a closed connected surface without
  boundary in a 3-manifold.
* `Manifold3.ThickSphere.not_exists_antipodal_quotient`,
  `Manifold3.ThickSphere.not_nonempty_homeomorph_closedBall`: it is neither a projective plane
  nor a disc.
-/

open Metric Set Topology unitInterval

namespace Manifold3

namespace ThickSphere

/-- The middle level `S² × {1 / 2}` of the thickened sphere `S² × [0, 1]`. -/
def level : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × I) := {p | (p.2 : ℝ) = 1 / 2}

/-- The level sphere is a 2-sphere, by the first projection. -/
noncomputable def levelHomeomorph : level ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun p := p.1.1
  invFun q := ⟨(q, ⟨1 / 2, by norm_num, by norm_num⟩), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext (Eq.symm p.2)))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The thickened sphere `S² × [0, 1]` is a 3-manifold. -/
theorem isTopologicalManifold :
    TopManifold.IsTopologicalManifold 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × I) :=
  TopManifold.isTopologicalManifold_sphere.prod_one TopManifold.isTopologicalManifold_unitInterval

/-- The level sphere is a surface. -/
theorem isTopologicalManifold_level : TopManifold.IsTopologicalManifold 2 level :=
  TopManifold.isTopologicalManifold_sphere.of_homeomorph levelHomeomorph.symm

/-- The level sphere has no boundary. -/
theorem boundary_level : TopManifold.boundary 2 level = ∅ := by
  rw [← TopManifold.preimage_boundary levelHomeomorph,
    TopManifold.boundary_eq_empty_of_chartedSpace, preimage_empty]

/-- The level sphere is closed in the thickened sphere. -/
theorem isClosed_level : IsClosed level :=
  isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const

/-- The level sphere is connected. -/
theorem isConnected_level : IsConnected level := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hconn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  exact isConnected_iff_connectedSpace.2
    (levelHomeomorph.symm.surjective.connectedSpace levelHomeomorph.symm.continuous)

/-- The level sphere is not a projective plane. -/
theorem not_exists_antipodal_quotient :
    ¬ ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → level,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w := fun h => by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  exact Surface.not_exists_antipodal_quotient_of_simplyConnectedSpace
    ((Surface.exists_antipodal_quotient_congr levelHomeomorph).1 h)

/-- The level sphere is not a disc. -/
theorem not_nonempty_homeomorph_closedBall : ¬ Nonempty (level ≃ₜ closedBall (0 : ℂ) 1) :=
  fun ⟨f⟩ => Metric.isEmpty_homeomorph_closedBall_sphere.false (f.symm.trans levelHomeomorph)

/-- The level sphere bounds no ball: it is not the image of the boundary sphere under a
topological embedding of the closed 3-ball into the thickened sphere.  The first projection of
such an embedding, followed by the inverse of its restriction to the boundary sphere, would
retract the ball onto its boundary. -/
theorem not_exists_isEmbedding_closedBall :
    ¬ ∃ b : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × I,
      IsEmbedding b ∧ b '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = level := by
  rintro ⟨b, hb, himg⟩
  -- the boundary sphere, inside the ball
  let j : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun v => ⟨v, sphere_subset_closedBall v.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hjn : ∀ v, ‖(j v : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun v => mem_sphere_zero_iff_norm.1 v.2
  have hlev : ∀ v, b (j v) ∈ level := fun v => himg ▸ mem_image_of_mem b (hjn v)
  -- the restriction of the embedding to the boundary sphere, projected to the sphere
  let φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun v => (b (j v)).1
  have hφ : Continuous φ := continuous_fst.comp (hb.continuous.comp hj)
  have hinj : Function.Injective φ := fun v w hvw => by
    have h2 : (b (j v)).2 = (b (j w)).2 := Subtype.ext ((hlev v).trans (hlev w).symm)
    have := hb.injective (Prod.ext hvw h2)
    exact Subtype.ext (congrArg (fun x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3))) this)
  have hsurj : Function.Surjective φ := fun q => by
    have hq : (q, (⟨1 / 2, by norm_num, by norm_num⟩ : I)) ∈ level := rfl
    rw [← himg] at hq
    obtain ⟨x, hx, hbx⟩ := hq
    refine ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, ?_⟩
    change (b x).1 = q
    rw [hbx]
  let ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    hφ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩)
  have hψ : ∀ v, ψ.symm (b (j v)).1 = v := fun v => ψ.symm_apply_apply v
  -- the retraction
  let r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    if h : ‖x‖ ≤ 1 then ((ψ.symm (b ⟨x, mem_closedBall_zero_iff.2 h⟩).1 :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) else x
  have hr : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      r x = ((ψ.symm (b x).1 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) := fun x => dif_pos (mem_closedBall_zero_iff.1 x.2)
  refine Brouwer.not_exists_retraction (r := r) ?_ (fun x hx => ?_) (fun x hx => ?_)
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).domRestrict r = fun x =>
        ((ψ.symm (b x).1 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) := funext hr
    rw [this]
    exact continuous_subtype_val.comp
      (ψ.symm.continuous.comp (continuous_fst.comp hb.continuous))
  · rw [hr ⟨x, mem_closedBall_zero_iff.2 hx⟩]
    exact mem_sphere_zero_iff_norm.1 (ψ.symm _).2
  · have := hr ⟨x, mem_closedBall_zero_iff.2 hx.le⟩
    rw [show (⟨x, mem_closedBall_zero_iff.2 hx.le⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) = j ⟨x, mem_sphere_zero_iff_norm.2 hx⟩ from rfl,
      hψ] at this
    exact this

end ThickSphere

end Manifold3
