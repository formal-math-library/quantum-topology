/-
Quotients of the boundary of the cross polytope by groups of unit quaternions.
-/
import Canon.Lemmas.Manifold3.SphereQuotient
import Canon.Lemmas.Ptolemy.SixteenCellGluing
import Canon.Manifold.ModelChangeEuclidean
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation

/-!
# Gluings covered by the sixteen-cell

The boundary of the cross polytope in the quaternions is projected to the unit sphere. A finite
group of unit quaternions that permutes the tetrahedra and keeps the labels of their vertices acts
on the sphere by left multiplication, and the quotient is glued from one tetrahedron of each orbit:
a triangulation of a closed spherical manifold.

## Main definitions

* `SixteenCell.direction`: the unit quaternion in the direction of a point of the sixteen-cell.
* `SixteenCell.Covering π G K`: the gluing `K` is the quotient of the sixteen-cell by `G`.
* `SixteenCell.Covering.triangulation`: `K` triangulates the orbit space of the sphere.
-/

noncomputable section

open Metric Set Topology
open scoped Quaternion Manifold

namespace SixteenCell

/-- The quaternion with the given coordinates. -/
def toQuaternion (v : Fin 4 → ℝ) : ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 v)

@[simp]
lemma toQuaternion_re (v : Fin 4 → ℝ) : (toQuaternion v).re = v 0 :=
  rfl

@[simp]
lemma toQuaternion_imI (v : Fin 4 → ℝ) : (toQuaternion v).imI = v 1 :=
  rfl

@[simp]
lemma toQuaternion_imJ (v : Fin 4 → ℝ) : (toQuaternion v).imJ = v 2 :=
  rfl

@[simp]
lemma toQuaternion_imK (v : Fin 4 → ℝ) : (toQuaternion v).imK = v 3 :=
  rfl

lemma toQuaternion_smul (r : ℝ) (v : Fin 4 → ℝ) : toQuaternion (r • v) = r • toQuaternion v :=
  rfl

lemma toQuaternion_injective : Function.Injective toQuaternion :=
  Quaternion.linearIsometryEquivTuple.symm.injective.comp (WithLp.toLp_injective 2)

lemma continuous_toQuaternion : Continuous toQuaternion :=
  Quaternion.linearIsometryEquivTuple.symm.continuous.comp (PiLp.continuous_toLp 2 _)

variable (π : Cell → Equiv.Perm (Fin 4))

lemma norm_toFour_ne_zero (z : (gluing π).space) : ‖toQuaternion (toFour π z)‖ ≠ 0 := fun h => by
  have h0 : toFour π z = 0 := toQuaternion_injective (norm_eq_zero.1 h)
  simpa [h0] using sum_abs_toFour π z

/-- The unit quaternion in the direction of a point of the sixteen-cell. -/
def direction (z : (gluing π).space) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨‖toQuaternion (toFour π z)‖⁻¹ • toQuaternion (toFour π z), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_toFour_ne_zero π z)]⟩

lemma continuous_direction : Continuous (direction π) := by
  have hc := continuous_toQuaternion.comp (continuous_toFour π)
  exact ((hc.norm.inv₀ (norm_toFour_ne_zero π)).smul hc).subtype_mk _

/-- Points of the sixteen-cell in one direction are equal. -/
lemma direction_injective : Function.Injective (direction π) := by
  intro z w h
  set a := ‖toQuaternion (toFour π z)‖⁻¹
  set b := ‖toQuaternion (toFour π w)‖⁻¹
  have hi : a • toFour π z = b • toFour π w := toQuaternion_injective (congrArg Subtype.val h)
  have ha : 0 < a := inv_pos.2 ((norm_nonneg _).lt_of_ne' (norm_toFour_ne_zero π z))
  have hb : 0 < b := inv_pos.2 ((norm_nonneg _).lt_of_ne' (norm_toFour_ne_zero π w))
  have hab : a = b := by
    have e : ∑ i, |a * toFour π z i| = ∑ i, |b * toFour π w i| := by
      simpa using congrArg (fun v : Fin 4 → ℝ => ∑ i, |v i|) hi
    simpa only [abs_mul, ← Finset.mul_sum, sum_abs_toFour, mul_one, abs_of_pos ha,
      abs_of_pos hb] using e
  rw [← hab] at hi
  exact toFour_injective π (smul_right_injective _ ha.ne' hi)

/-- Every direction is that of a point of the sixteen-cell. -/
lemma direction_surjective : Function.Surjective (direction π) := by
  intro q
  obtain ⟨v, hv⟩ : ∃ v : Fin 4 → ℝ, toQuaternion v = q :=
    ⟨(Quaternion.linearIsometryEquivTuple q.1).ofLp,
      Quaternion.linearIsometryEquivTuple.symm_apply_apply q.1⟩
  have hq : ‖toQuaternion v‖ = 1 := by rw [hv]; exact mem_sphere_zero_iff_norm.1 q.2
  have hs : 0 < ∑ i, |v i| := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => abs_nonneg _) fun h => ?_
    have h0 : v = 0 := funext fun i => abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (v i)).1 h.symm i
        (Finset.mem_univ _))
    rw [h0, show toQuaternion 0 = 0 from rfl, norm_zero] at hq
    exact zero_ne_one hq
  let T : Cell := fun i => decide (0 ≤ v i)
  let x : stdSimplex ℝ (Fin 4) := ⟨fun k => |v (π T k)| / ∑ j, |v j|,
    fun i => div_nonneg (abs_nonneg _) hs.le, by
      rw [← Finset.sum_div, Equiv.sum_comp (π T) fun i => |v i|, div_self hs.ne']⟩
  have e : toFour π (Quot.mk _ ⟨T, x⟩) = (∑ j, |v j|)⁻¹ • v := by
    funext i
    show sgn (decide (0 ≤ v i)) * (|v (π T ((π T).symm i))| / ∑ j, |v j|) = (∑ j, |v j|)⁻¹ * v i
    rw [Equiv.apply_symm_apply]
    rcases le_or_gt 0 (v i) with h | h
    · rw [decide_eq_true h, sgn, if_pos rfl, abs_of_nonneg h]
      ring
    · rw [decide_eq_false (not_le.2 h), sgn, if_neg Bool.false_ne_true, abs_of_neg h]
      ring
  refine ⟨Quot.mk _ ⟨T, x⟩, Subtype.ext ?_⟩
  show ‖toQuaternion (toFour π _)‖⁻¹ • toQuaternion (toFour π _) = q.1
  rw [e, toQuaternion_smul, norm_smul, hq, mul_one, norm_inv, inv_inv, Real.norm_eq_abs,
    abs_of_pos hs, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, hv]

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A manifold without boundary is its own collapse. -/
def collapseHomeo : Manifold.OverHalfSpace 3 M ≃ₜ BoundaryCollapse (Manifold.OverHalfSpace 3 M) where
  toFun := Quot.mk _
  invFun := Quot.lift id fun x y h => absurd h.1 (by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  left_inv _ := rfl
  right_inv q := Quot.inductionOn q fun _ => rfl
  continuous_toFun := continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_id

lemma conePoints_eq_empty : BoundaryCollapse.conePoints (Manifold.OverHalfSpace 3 M) = ∅ := by
  simp [BoundaryCollapse.conePoints, ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- The gluing `K` is the quotient of the sixteen-cell by the group `G` of unit quaternions: `G`
permutes the tetrahedra with their labels, the tetrahedra of `K` are the orbits, and their faces
are glued as above. -/
structure Covering (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) {τ : Type} (K : TetrahedralGluing τ) where
  /-- The orbit of a tetrahedron. -/
  orbit : Cell → τ
  /-- A tetrahedron of an orbit. -/
  lift : τ → Cell
  orbit_lift (t : τ) : orbit (lift t) = t
  exists_turn {q : sphere (0 : ℍ[ℝ]) 1} (hq : q ∈ G) (T : Cell) : ∃ T', orbit T' = orbit T ∧
    ∀ x, toQuaternion (point π ⟨T', x⟩) = q * toQuaternion (point π ⟨T, x⟩)
  exists_lift (T : Cell) : ∃ q ∈ G,
    ∀ x, toQuaternion (point π ⟨lift (orbit T), x⟩) = q * toQuaternion (point π ⟨T, x⟩)
  partner_orbit (T : Cell) (a : Fin 4) : K.partner (orbit T, a) =
    (orbit ((gluing π).partner (T, a)).1, ((gluing π).partner (T, a)).2)
  vertexMap_orbit (T : Cell) (a : Fin 4) : K.vertexMap (orbit T, a) = (gluing π).vertexMap (T, a)

namespace Covering

variable {π} {G : Subgroup (sphere (0 : ℍ[ℝ]) 1)} {τ : Type} {K : TetrahedralGluing τ}
  (c : Covering π G K)

/-- The projection of the sixteen-cell. -/
def project : (gluing π).space → K.space :=
  Quot.map (fun x => ⟨c.orbit x.1, x.2⟩) fun x y ⟨a, ha, ht, hc⟩ =>
    ⟨a, ha, by rw [c.partner_orbit]; exact congrArg c.orbit ht, fun k => by
      rw [c.vertexMap_orbit]; exact hc k⟩

omit c in
lemma direction_eq_mul {q : sphere (0 : ℍ[ℝ]) 1} {T T' : Cell} {x : stdSimplex ℝ (Fin 4)}
    (h : toQuaternion (point π ⟨T', x⟩) = q * toQuaternion (point π ⟨T, x⟩)) :
    direction π (Quot.mk _ ⟨T', x⟩) = q * direction π (Quot.mk _ ⟨T, x⟩) := by
  refine Subtype.ext ?_
  show ‖toQuaternion (point π ⟨T', x⟩)‖⁻¹ • toQuaternion (point π ⟨T', x⟩) =
    q.1 * (‖toQuaternion (point π ⟨T, x⟩)‖⁻¹ • toQuaternion (point π ⟨T, x⟩))
  rw [h, norm_mul, mem_sphere_zero_iff_norm.1 q.2, one_mul, mul_smul_comm]

lemma mk_direction_lift (T : Cell) (x : stdSimplex ℝ (Fin 4)) :
    Manifold3.SphereQuotient.mk G (direction π (Quot.mk _ ⟨c.lift (c.orbit T), x⟩)) =
      Manifold3.SphereQuotient.mk G (direction π (Quot.mk _ ⟨T, x⟩)) := by
  obtain ⟨q, hq, h⟩ := c.exists_lift T
  exact ((Manifold3.SphereQuotient.mk_eq_mk_iff G).2 ⟨q, hq, direction_eq_mul (h x)⟩).symm

/-- The direction of a point of the gluing, up to the group. -/
def toSphereQuotient : K.space → Manifold3.SphereQuotient G :=
  Quot.lift (fun x => Manifold3.SphereQuotient.mk G (direction π (Quot.mk _ ⟨c.lift x.1, x.2⟩)))
    fun x y ⟨a, ha, ht, hc⟩ => by
      have hp := c.partner_orbit (c.lift x.1) a
      have hm := c.vertexMap_orbit (c.lift x.1) a
      rw [c.orbit_lift] at hp hm
      have e : c.orbit ((gluing π).partner (c.lift x.1, a)).1 = y.1 :=
        (congrArg Prod.fst hp).symm.trans ht
      have hg : (gluing π).Glued ⟨c.lift x.1, x.2⟩
          ⟨((gluing π).partner (c.lift x.1, a)).1, y.2⟩ :=
        ⟨a, ha, rfl, fun k => by rw [← hm]; exact hc k⟩
      show Manifold3.SphereQuotient.mk G _ = Manifold3.SphereQuotient.mk G _
      rw [← e, c.mk_direction_lift]
      exact congrArg (Manifold3.SphereQuotient.mk G ∘ direction π) (Quot.sound hg)

lemma toSphereQuotient_mk (t : τ) (x : stdSimplex ℝ (Fin 4)) : c.toSphereQuotient (Quot.mk _ ⟨t, x⟩) =
    Manifold3.SphereQuotient.mk G (direction π (Quot.mk _ ⟨c.lift t, x⟩)) :=
  rfl

lemma continuous_toSphereQuotient : Continuous c.toSphereQuotient :=
  continuous_quot_lift _ ((Manifold3.SphereQuotient.continuous_mk G).comp
    ((continuous_direction π).comp (continuous_quot_mk.comp (continuous_sigma fun t =>
      continuous_sigmaMk (σ := fun _ : Cell => stdSimplex ℝ (Fin 4)) (i := c.lift t)))))

lemma toSphereQuotient_bijective : Function.Bijective c.toSphereQuotient := by
  refine ⟨fun z w h => ?_, fun q => ?_⟩
  · induction z using Quot.ind with | _ x => ?_
    induction w using Quot.ind with | _ y => ?_
    obtain ⟨q, hq, e⟩ := (Manifold3.SphereQuotient.mk_eq_mk_iff G).1 h
    obtain ⟨T', hT', e'⟩ := c.exists_turn hq (c.lift x.1)
    have := congrArg c.project (direction_injective π (e.trans (direction_eq_mul (e' x.2)).symm))
    change Quot.mk K.Glued ⟨c.orbit (c.lift y.1), y.2⟩ = Quot.mk K.Glued ⟨c.orbit T', x.2⟩ at this
    rw [hT', c.orbit_lift, c.orbit_lift] at this
    exact this.symm
  · obtain ⟨q, rfl⟩ := Manifold3.SphereQuotient.mk_surjective G q
    obtain ⟨z, rfl⟩ := direction_surjective π q
    induction z using Quot.ind with | _ x => ?_
    exact ⟨Quot.mk _ ⟨c.orbit x.1, x.2⟩, c.mk_direction_lift x.1 x.2⟩

variable [Finite G]

/-- The glued space is the orbit space of the sphere. -/
def homeomorph [Finite τ] : K.space ≃ₜ Manifold3.SphereQuotient G :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ c.toSphereQuotient_bijective)
    c.continuous_toSphereQuotient

/-- The gluing triangulates the orbit space, charted over the half-space and so its own
collapse. -/
def triangulation [Finite τ] :
    K.space ≃ₜ BoundaryCollapse (Manifold.OverHalfSpace 3 (Manifold3.SphereQuotient G)) :=
  (c.homeomorph.trans (Manifold.ModelChange.homeomorph _ _ _)).trans (collapseHomeo _)

end Covering

end SixteenCell

end
