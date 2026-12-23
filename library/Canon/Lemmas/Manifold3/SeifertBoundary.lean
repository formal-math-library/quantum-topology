/-
Seifert fibrations and the boundary: spaces whose boundary is a plane have none.
-/
import Canon.Manifold3.SeifertFibred
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Jordan.CirclePartition

/-!
# Seifert fibrations and the boundary

The fibre of a Seifert fibration through a boundary point lies in the boundary, so the boundary
of a Seifert fibred space is a union of fibres, which are circles. The plane is not a disjoint
union of circles, by the Jordan curve theorem; hence a space whose boundary is homeomorphic to
the plane admits no Seifert fibration.

* `Manifold3.SeifertFibration.mem_boundary_of_rel`: the fibre through a boundary point consists
  of boundary points.
* `Manifold3.isEmpty_seifertFibration_of_homeomorph_boundary`: a space whose boundary is
  homeomorphic to the plane has no Seifert fibration.
-/

open Set Topology Metric

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The fibre of a Seifert fibration through a boundary point consists of boundary points: in a
fibred solid torus neighbourhood of the fibre the boundary points are those of the boundary
torus, which is a union of fibres. -/
theorem SeifertFibration.mem_boundary_of_rel (S : SeifertFibration M) {x y : M}
    (hx : x ∈ TopManifold.boundary 3 M) (hxy : S.fibres y x) : y ∈ TopManifold.boundary 3 M := by
  obtain ⟨N, p, q, e, hN, -, -, -, hcomap⟩ :=
    S.exists_fibredSolidTorus {z | S.fibres z x} (S.fibres.mem_classes x)
  obtain ⟨U, hU, hcU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
  have hxU : x ∈ U := hcU (S.fibres.refl x)
  have hyU : y ∈ U := hcU hxy
  have hι : IsOpenEmbedding (Set.inclusion hUN) := by
    refine ⟨IsEmbedding.inclusion hUN, ?_⟩
    rw [Set.range_inclusion]
    exact hU.preimage continuous_subtype_val
  have hb : ∀ z (hz : z ∈ U), z ∈ TopManifold.boundary 3 M ↔
      e ⟨z, hUN hz⟩ ∈ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) := by
    intro z hz
    rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding]
    have h1 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hι ⟨z, hz⟩
    have h2 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
      hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩
    exact h2.trans h1.symm
  rw [hb y hyU]
  rw [hb x hxU] at hx
  rw [TopManifold.boundary_solidTorus] at hx ⊢
  have hrel : (Setoid.comap Subtype.val S.fibres) ⟨y, hUN hyU⟩ ⟨x, hUN hxU⟩ := hxy
  rw [hcomap] at hrel
  obtain ⟨θ, h1, -⟩ := hrel
  have hx' : ‖((e ⟨x, hUN hxU⟩).1 : ℂ)‖ = 1 := hx
  show ‖((e ⟨y, hUN hyU⟩).1 : ℂ)‖ = 1
  rw [h1, norm_mul, Circle.norm_coe, one_mul] at hx'
  exact hx'

/-- A space whose boundary is homeomorphic to the plane has no Seifert fibration: the boundary
would be a union of fibres, and the plane is not a disjoint union of circles. -/
theorem isEmpty_seifertFibration_of_homeomorph_boundary
    (e : ↥(TopManifold.boundary 3 M) ≃ₜ ℂ) : IsEmpty (SeifertFibration M) := by
  refine ⟨fun S => ?_⟩
  refine Jordan.not_forall_classes_nonempty_homeomorph_circle e
    (Setoid.comap Subtype.val S.fibres) ?_
  rintro c ⟨x, rfl⟩
  obtain ⟨f⟩ := S.isCircle {z | S.fibres z x.1} (S.fibres.mem_classes x.1)
  refine ⟨Homeomorph.trans ?_ f⟩
  exact
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun z => ⟨⟨z.1, S.mem_boundary_of_rel x.2 z.2⟩, z.2⟩
      left_inv := fun y => rfl
      right_inv := fun z => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

end Manifold3
