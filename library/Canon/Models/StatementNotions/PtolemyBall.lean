/-
The closed ball as two tetrahedra, its collapsed boundary at a barycentre.
-/
import Canon.Models.DoubledTetrahedron
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation
import Canon.Manifold.Models.ClosedBallOrientation
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The closed ball as two tetrahedra

The closed 3-ball with its boundary sphere collapsed is the 3-sphere, and so the space of the
doubled tetrahedron.  There are homeomorphisms that send the barycentre of either tetrahedron to
the cone point, so the cone point is no vertex, and near the other barycentre they are explicit.

## Main definitions

* `PtolemyBall.collapseHomeo`: the collapsed ball is the 3-sphere.
* `PtolemyBall.southHomeo`, `PtolemyBall.northHomeo`: the barycentre of the tetrahedron `1`,
  respectively `0`, goes to the cone point.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold

namespace Canon.Models.PtolemyBall

open Canon.Models.DoubledTetrahedron
open Manifold (ClosedBall)

/-- Euclidean three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of four-space. -/
abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The squares of the coordinates of a point of the sphere sum to one. -/
lemma sum_sq (p : S3) : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq p.1
  rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_four] at h
  linarith

/-- The squares of the coordinates of a point of space sum to the square of its norm. -/
lemma sum_sq_space (x : Space) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The unnormalised image of a point of the ball in four-space. -/
def toFour (x : Space) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![2 * √(1 - ‖x‖ ^ 2) * x 0, 2 * √(1 - ‖x‖ ^ 2) * x 1,
    2 * √(1 - ‖x‖ ^ 2) * x 2, 1 - 2 * ‖x‖ ^ 2]

/-- The ball onto the sphere: the centre goes to the north pole, the boundary to the south. -/
def toS3 (x : ClosedBall 3) : S3 :=
  ⟨toFour x.val, mem_sphere_zero_iff_norm.2 <| by
    have h1 : (0 : ℝ) ≤ 1 - ‖x.val‖ ^ 2 := by nlinarith [x.norm_val_le, norm_nonneg x.val]
    have h : ‖toFour x.val‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      simp only [toFour, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination 4 * (1 - ‖x.val‖ ^ 2) * sum_sq_space x.val +
        4 * (x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2) * Real.sq_sqrt h1
    nlinarith [norm_nonneg (toFour x.val)]⟩

/-- A point of the sphere read in the ball, the south pole at the centre. -/
def fromS3Val (p : EuclideanSpace ℝ (Fin 4)) : Space :=
  (√(2 * (1 + p 3)))⁻¹ • WithLp.toLp 2 ![p 0, p 1, p 2]

/-- The last coordinate of a point of the sphere is at least `-1`. -/
lemma neg_one_le (p : S3) : -1 ≤ p.1 3 := by
  nlinarith [sum_sq p, sq_nonneg (p.1 0), sq_nonneg (p.1 1), sq_nonneg (p.1 2)]

/-- The square of the norm of the point read in the ball. -/
lemma norm_fromS3Val_sq {p : S3} (hp : p.1 3 ≠ -1) :
    ‖fromS3Val p.1‖ ^ 2 = (1 - p.1 3) / 2 := by
  have hpos : 0 < 1 + p.1 3 := by
    rcases (neg_one_le p).lt_or_eq with h | h
    · linarith
    · exact absurd h.symm hp
  rw [fromS3Val, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by linarith), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  nlinarith [sum_sq p]

/-- The point read in the ball lies in it. -/
lemma norm_fromS3Val_le (p : S3) : ‖fromS3Val p.1‖ ≤ 1 := by
  rcases eq_or_ne (p.1 3) (-1) with h | h
  · simp [fromS3Val, h]
  · have := norm_fromS3Val_sq h
    nlinarith [norm_nonneg (fromS3Val p.1), neg_one_le p]

/-- The inverse off the south pole. -/
def fromS3 (p : S3) : ClosedBall 3 := ClosedBall.mk (fromS3Val p.1) (norm_fromS3Val_le p)

/-- Off the south pole a point is the image of the point read in the ball. -/
lemma toS3_fromS3 {p : S3} (hp : p.1 3 ≠ -1) : toS3 (fromS3 p) = p := by
  have hpos : 0 < 1 + p.1 3 := by
    rcases (neg_one_le p).lt_or_eq with h | h
    · linarith
    · exact absurd h.symm hp
  refine Subtype.ext ?_
  show toFour (fromS3Val p.1) = p.1
  have hn := norm_fromS3Val_sq hp
  have hs : √(1 - ‖fromS3Val p.1‖ ^ 2) = √(2 * (1 + p.1 3)) / 2 := by
    rw [hn, show 1 - (1 - p.1 3) / 2 = 2 * (1 + p.1 3) / 2 ^ 2 by ring,
      Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  have hne : √(2 * (1 + p.1 3)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have key : ∀ r : ℝ, 2 * √(1 - ‖fromS3Val p.1‖ ^ 2) * ((√(2 * (1 + p.1 3)))⁻¹ * r) = r := by
    intro r
    rw [hs]
    field_simp
  ext i
  fin_cases i
  · exact key (p.1 0)
  · exact key (p.1 1)
  · exact key (p.1 2)
  · show 1 - 2 * ‖fromS3Val p.1‖ ^ 2 = p.1 3
    rw [hn]
    ring

/-- A boundary point goes to the south pole. -/
lemma toS3_of_norm_eq_one {x : ClosedBall 3} (hx : ‖x.val‖ = 1) :
    (toS3 x).1 = WithLp.toLp 2 ![0, 0, 0, -1] := by
  ext i
  fin_cases i <;> simp [toS3, toFour, hx]
  all_goals norm_num

/-- An interior point is recovered from its image. -/
lemma fromS3_toS3 {x : ClosedBall 3} (hx : ‖x.val‖ < 1) : fromS3 (toS3 x) = x := by
  have h1 : 0 < 1 - ‖x.val‖ ^ 2 := by nlinarith [norm_nonneg x.val]
  refine Manifold.ClosedBall.ext ?_
  show fromS3Val (toFour x.val) = x.val
  have h3 : toFour x.val 3 = 1 - 2 * ‖x.val‖ ^ 2 := rfl
  have hs : √(2 * (1 + toFour x.val 3)) = 2 * √(1 - ‖x.val‖ ^ 2) := by
    rw [h3, show 2 * (1 + (1 - 2 * ‖x.val‖ ^ 2)) = 2 ^ 2 * (1 - ‖x.val‖ ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hne : √(1 - ‖x.val‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  ext i
  rw [fromS3Val, hs]
  fin_cases i
  all_goals simp [toFour]
  all_goals field_simp

/-- Only boundary points go to the south pole. -/
lemma norm_eq_one_of_toS3 {x : ClosedBall 3} (hx : (toS3 x).1 3 = -1) : ‖x.val‖ = 1 := by
  have h : 1 - 2 * ‖x.val‖ ^ 2 = -1 := hx
  nlinarith [norm_nonneg x.val]

/-- The map onto the sphere is continuous. -/
lemma continuous_toS3 : Continuous toS3 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have hv : Continuous (fun x : ClosedBall 3 => x.val) := Manifold.ClosedBall.continuous_val
  have hk : ∀ k, Continuous (fun x : ClosedBall 3 => x.val k) := fun k =>
    (PiLp.continuous_apply 2 _ k).comp hv
  have hs : Continuous (fun x : ClosedBall 3 => 2 * √(1 - ‖x.val‖ ^ 2)) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (hv.norm.pow 2)))
  fin_cases i
  · exact hs.mul (hk 0)
  · exact hs.mul (hk 1)
  · exact hs.mul (hk 2)
  · exact continuous_const.sub (continuous_const.mul (hv.norm.pow 2))

/-- The boundary sphere is connected. -/
lemma isPreconnected_boundary : IsPreconnected ((𝓡∂ 3).boundary (ClosedBall 3)) := by
  rw [Manifold.ClosedBall.boundary_eq, ← Manifold.ClosedBall.isEmbedding_val.isInducing.isPreconnected_image]
  have himg : ClosedBall.val '' {x : ClosedBall 3 | ‖x.val‖ = 1} = sphere (0 : Space) 1 := by
    ext v
    refine ⟨fun ⟨x, hx, e⟩ => mem_sphere_zero_iff_norm.2 (e ▸ hx), fun hv => ?_⟩
    have hv' := mem_sphere_zero_iff_norm.1 hv
    exact ⟨ClosedBall.mk v hv'.le, hv', rfl⟩
  rw [himg]
  exact isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _

/-- The map of the collapsed ball onto the sphere. -/
def collapseMap : BoundaryCollapse (ClosedBall 3) → S3 :=
  Quot.lift toS3 fun x y ⟨hx, hy⟩ => by
    have hy' := connectedComponentIn_subset _ _ hy
    rw [Manifold.ClosedBall.boundary_eq] at hx hy'
    exact Subtype.ext ((toS3_of_norm_eq_one hx).trans (toS3_of_norm_eq_one hy').symm)

/-- Points with one image are one point of the collapsed ball. -/
lemma collapseMap_injective : Injective collapseMap := by
  rintro ⟨x⟩ ⟨y⟩ (e : toS3 x = toS3 y)
  rcases eq_or_ne ((toS3 x).1 3) (-1) with h | h
  · have hx := norm_eq_one_of_toS3 h
    have hy := norm_eq_one_of_toS3 (e ▸ h)
    have hx' : x ∈ (𝓡∂ 3).boundary (ClosedBall 3) := by rwa [Manifold.ClosedBall.boundary_eq]
    refine Quot.sound ⟨hx', isPreconnected_boundary.subset_connectedComponentIn hx' subset_rfl ?_⟩
    rwa [Manifold.ClosedBall.boundary_eq]
  · have key : ∀ z : ClosedBall 3, (toS3 z).1 3 ≠ -1 → fromS3 (toS3 z) = z := fun z hz =>
      fromS3_toS3 (lt_of_le_of_ne z.norm_val_le fun hn => hz (by
        rw [toS3_of_norm_eq_one hn]; rfl))
    exact congrArg (Quot.mk _) ((key x h).symm.trans
      ((congrArg fromS3 e).trans (key y (e ▸ h))))

/-- Every point of the sphere is reached. -/
lemma collapseMap_surjective : Surjective collapseMap := by
  intro p
  rcases eq_or_ne (p.1 3) (-1) with h | h
  · obtain ⟨e, he⟩ : ∃ e : Space, ‖e‖ = 1 := exists_norm_eq Space zero_le_one
    refine ⟨Quot.mk _ (ClosedBall.mk e he.le), ?_⟩
    refine Subtype.ext ?_
    refine Eq.trans (toS3_of_norm_eq_one (x := ClosedBall.mk e he.le) ?_) ?_
    · rw [Manifold.ClosedBall.val_mk]; exact he
    have hp := sum_sq p
    rw [h] at hp
    have hz : ∀ r : ℝ, r ^ 2 = 0 → r = 0 := fun r hr => pow_eq_zero_iff two_ne_zero |>.1 hr
    have h0 := hz (p.1 0) (by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1), sq_nonneg (p.1 2)])
    have h1 := hz (p.1 1) (by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1), sq_nonneg (p.1 2)])
    have h2 := hz (p.1 2) (by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1), sq_nonneg (p.1 2)])
    ext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h.symm
  · exact ⟨Quot.mk _ (fromS3 p), toS3_fromS3 h⟩

/-- The collapsed ball is the sphere. -/
def collapseHomeo : BoundaryCollapse (ClosedBall 3) ≃ₜ S3 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective collapseMap ⟨collapseMap_injective, collapseMap_surjective⟩)
    (continuous_quot_lift _ continuous_toS3)

/-- The barycentre of tetrahedron `1` goes to the cone point. -/
def southHomeo : doubleGluing.space ≃ₜ BoundaryCollapse (ClosedBall 3) :=
  kHomeoSphere.trans collapseHomeo.symm

/-- The barycentre of tetrahedron `0` goes to the cone point. -/
def northHomeo : doubleGluing.space ≃ₜ BoundaryCollapse (ClosedBall 3) :=
  (kHomeoSphere.trans (Homeomorph.neg _)).trans collapseHomeo.symm

/-- Off the south pole the inverse of the collapse is the point read in the ball. -/
lemma collapseHomeo_symm_apply {p : S3} (hp : p.1 3 ≠ -1) :
    collapseHomeo.symm p = Quot.mk _ (fromS3 p) :=
  collapseHomeo.symm_apply_eq.2 (toS3_fromS3 hp).symm

/-- A point sent to the south pole lies over the cone point. -/
lemma collapseHomeo_symm_mem {p : S3} (hp : p.1 3 = -1) :
    collapseHomeo.symm p ∈ BoundaryCollapse.conePoints (ClosedBall 3) := by
  obtain ⟨x, hx⟩ := Quot.exists_rep (collapseHomeo.symm p)
  have e : toS3 x = p :=
    (congrArg collapseHomeo hx).trans (collapseHomeo.apply_symm_apply p)
  refine ⟨x, ?_, hx⟩
  rw [Manifold.ClosedBall.boundary_eq]
  exact norm_eq_one_of_toS3 (e ▸ hp)

/-- The barycentre of tetrahedron `1` in four-space. -/
lemma lift_one_barycentre : DoubledTetrahedron.lift 1 barycentre =
    WithLp.toLp 2 ![0, 0, 0, -(1 / 4)] := by
  simp [DoubledTetrahedron.lift, barycentre, minCoord, sgn]

/-- The barycentre of tetrahedron `1` goes to the south pole. -/
lemma toSphere_one_barycentre :
    ((toSphere ⟨1, barycentre, barycentre_mem⟩ : S3) : EuclideanSpace ℝ (Fin 4)) =
      WithLp.toLp 2 ![0, 0, 0, -1] := by
  have hn : ‖DoubledTetrahedron.lift 1 barycentre‖ = 1 / 4 := by
    rw [lift_one_barycentre, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp
  change ‖DoubledTetrahedron.lift 1 barycentre‖⁻¹ • DoubledTetrahedron.lift 1 barycentre = _
  rw [hn, lift_one_barycentre]
  ext i; fin_cases i <;> simp

/-- The cone point is no vertex: it is the barycentre of tetrahedron `1`. -/
theorem southHomeo_barycentre :
    southHomeo (Quot.mk _ ⟨1, barycentre, barycentre_mem⟩) ∈
      BoundaryCollapse.conePoints (ClosedBall 3) :=
  collapseHomeo_symm_mem (p := toSphere ⟨1, barycentre, barycentre_mem⟩) <| by
    rw [toSphere_one_barycentre]; rfl

/-- The cone point is no vertex: it is the barycentre of tetrahedron `0`. -/
theorem northHomeo_barycentre :
    northHomeo (Quot.mk _ ⟨0, barycentre, barycentre_mem⟩) ∈
      BoundaryCollapse.conePoints (ClosedBall 3) :=
  collapseHomeo_symm_mem (p := -toSphere ⟨0, barycentre, barycentre_mem⟩) <| by
    rw [coe_neg_sphere, toSphere_barycentre]; rfl

end Canon.Models.PtolemyBall

end
