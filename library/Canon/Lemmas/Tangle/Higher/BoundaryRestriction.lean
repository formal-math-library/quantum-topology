import Canon.Lemmas.Tangle.Higher.HalfSpaceFraming
import Canon.Lemmas.Tangle.Higher.WallSlice

/-!
# The boundary of a framed submanifold of a half-space

A framed submanifold `M₀` of the half-space `{0 ≤ y_0}` of `ℝ^n`, framed by `ℝ^n`, meets the
boundary hyperplane `y_0 = 0` transversely: this is part of what a framing is.  Its part in the
boundary is then a submanifold of the boundary of the same codimension, and the cylinder over
it, the set of the points of `ℝ^n` whose coordinates other than `y_0` are those of a boundary
point of `M₀`, is a framed submanifold of `ℝ^n` with the same base plane.  In the first half of
the time the normal plane of the cylinder is turned into the Gauss plane of `M₀` at the boundary
point, and the second half is the framing of `M₀` there.  In this way a framed submanifold of
`V × [0, 1]` restricts to framed submanifolds of the faces `V × {i}`.

This is the counterpart for a manifold with boundary of the wall slices of
`Canon.Lemmas.Tangle.Higher.WallSlice`, with the same turning operators `HigherTangle.slideProj`.

## Main definitions

* `HigherTangle.boundaryPoint y`: the point of the boundary of the half-space under `y`.
* `HigherTangle.Framing.boundaryTurn`: the first half of the framing of a boundary cylinder.
* `HigherTangle.Framing.boundaryCylinder`: the framing of the cylinder over the part of a framed
  submanifold of the half-space in the boundary.

## Main statements

* `HigherTangle.isLocalEquation_boundaryCylinder`: a local equation and the tangent spaces of a
  boundary cylinder.
* `HigherTangle.exists_mem_ker_fderiv_apply_zero_ne`: at a boundary point some tangent vector of
  a transverse submanifold points out of the boundary.
* `HigherTangle.Framing.boundaryCylinder_toFun`: the second half of the framing of a boundary
  cylinder is the given framing.
* `HigherTangle.Framing.exists_boundaryCylinder`: a framed submanifold of the half-space
  restricts to the boundary.
-/

open scoped Manifold ContDiff Topology

open Set Module

namespace HigherTangle

open HigherBord

variable {n : ℕ} [NeZero n]

/-- The unit vector of the coordinate `0` has norm one. -/
theorem norm_single_zero_one :
    ‖(EuclideanSpace.single (0 : Fin n) (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp

/-- The orthogonal projection onto the hyperplane `{y_0 = 0}` of `ℝ^n`. -/
theorem normalProj_single_zero (y : EuclideanSpace ℝ (Fin n)) :
    normalProj (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) y =
      y - y 0 • EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
  rw [normalProj_apply_of_norm_eq_one norm_single_zero_one, EuclideanSpace.inner_single_left]
  simp

/-- The projection onto the hyperplane `{y_0 = 0}` kills the coordinate `0`. -/
theorem normalProj_single_zero_apply_zero (y : EuclideanSpace ℝ (Fin n)) :
    normalProj (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) y 0 = 0 := by
  rw [normalProj_single_zero]
  simp

/-- The projection onto the hyperplane `{y_0 = 0}` keeps the other coordinates. -/
theorem normalProj_single_zero_apply_of_ne (y : EuclideanSpace ℝ (Fin n)) {j : Fin n}
    (hj : j ≠ 0) : normalProj (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) y j = y j := by
  rw [normalProj_single_zero]
  simp [hj]

/-- The projection onto the hyperplane `{y_0 = 0}` fixes its vectors. -/
theorem normalProj_single_zero_of_apply_zero {v : EuclideanSpace ℝ (Fin n)} (hv : v 0 = 0) :
    normalProj (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) v = v := by
  rw [normalProj_single_zero, hv, zero_smul, sub_zero]

/-- The point of the boundary of the half-space under a point `y` of `ℝ^n`: the coordinate `0`
is replaced by zero. -/
noncomputable def boundaryPoint (y : EuclideanSpace ℝ (Fin n)) : EuclideanHalfSpace n :=
  ⟨normalProj (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) y,
    (normalProj_single_zero_apply_zero y).ge⟩

/-- The boundary point under `y` depends continuously on `y`. -/
theorem continuous_boundaryPoint : Continuous (boundaryPoint (n := n)) :=
  Continuous.subtype_mk (normalProj _).continuous _

/-- The cylinder over the part of a subset `M₀` of the half-space in the boundary, the set of
the points of `ℝ^n` whose coordinates other than the coordinate `0` are those of a boundary point
of `M₀`, is the preimage of `M₀` under the map to the boundary point. -/
theorem setOf_exists_boundary_eq (M₀ : Set (EuclideanHalfSpace n)) :
    {y : EuclideanSpace ℝ (Fin n) | ∃ x ∈ M₀, x.1 0 = 0 ∧ ∀ j, j ≠ 0 → x.1 j = y j} =
      boundaryPoint ⁻¹' M₀ := by
  ext y
  constructor
  · rintro ⟨x, hx, hx0, hxj⟩
    have h : boundaryPoint y = x := by
      refine Subtype.ext ?_
      ext j
      by_cases hj : j = 0
      · subst hj
        exact (normalProj_single_zero_apply_zero y).trans hx0.symm
      · exact (normalProj_single_zero_apply_of_ne y hj).trans (hxj j hj).symm
    show boundaryPoint y ∈ M₀
    rw [h]
    exact hx
  · intro hy
    exact ⟨boundaryPoint y, hy, normalProj_single_zero_apply_zero y,
      fun j hj => normalProj_single_zero_apply_of_ne y hj⟩

section Cylinder

variable {c : ℕ} {M₀ : Set (EuclideanHalfSpace n)}

/-- A vector `v` such that `v` and `-v` lie in the tangent cone of the half-space at a boundary
point is tangent to the boundary. -/
theorem apply_zero_eq_zero_of_mem_posTangentConeAt {p v : EuclideanSpace ℝ (Fin n)}
    (hp : p 0 = 0) (hv : v ∈ posTangentConeAt (range (𝓡∂ n)) p)
    (hnv : -v ∈ posTangentConeAt (range (𝓡∂ n)) p) : v 0 = 0 := by
  have h1 := apply_zero_nonneg_of_mem_posTangentConeAt hp hv
  have h2 := apply_zero_nonneg_of_mem_posTangentConeAt hp hnv
  have h3 : (-v) 0 = -(v 0) := rfl
  rw [h3] at h2
  linarith

/-- A local equation and the tangent space of the cylinder over the part of `M₀` in the boundary
of the half-space.  A transverse local equation `G` of `M₀` at the boundary point under `y`
gives the local equation `G ∘ π` of the cylinder at `y`, with `π` the projection onto the
boundary hyperplane, and the tangent space of the cylinder at `y` consists of the vectors whose
projection is killed by the derivative of `G` at the boundary point, that is, is tangent to `M₀`
there. -/
theorem isLocalEquation_boundaryCylinder {y : EuclideanSpace ℝ (Fin n)}
    (hy : boundaryPoint y ∈ M₀) {G : EuclideanSpace ℝ (Fin n) → Fin c → ℝ}
    (hG : IsLocalEquationAt (𝓡∂ n) M₀ (boundaryPoint y) G) :
    IsLocalEquation (boundaryPoint ⁻¹' M₀) y
        (G ∘ normalProj (EuclideanSpace.single (0 : Fin n) (1 : ℝ))) ∧
      tangentSpace (boundaryPoint ⁻¹' M₀) y =
        (LinearMap.ker (fderiv ℝ G (boundaryPoint y).1 :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Fin c → ℝ)).comap
          (normalProj (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  set π := normalProj (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) with hπ
  have hflat : IsLocalEquation (G ⁻¹' {0}) (π y) G := hG.isLocalEquation_preimage
  have hsurj : ∀ z : Fin c → ℝ, ∃ e' : EuclideanSpace ℝ (Fin n),
      fderiv ℝ G (π y) (π e') = z := fun z => by
    obtain ⟨v, hv, hnv, hvz⟩ := hG.2.1 z
    have hv0 : v 0 = 0 :=
      apply_zero_eq_zero_of_mem_posTangentConeAt (normalProj_single_zero_apply_zero y) hv hnv
    exact ⟨v, by rw [hπ, normalProj_single_zero_of_apply_zero hv0]; exact hvz⟩
  have hcomp := hflat.comp_linear π hsurj
  obtain ⟨U, hU, hpU, hUeq⟩ := hG.2.2
  have hloc : IsLocalEquation (boundaryPoint ⁻¹' M₀) y (G ∘ π) := by
    refine hcomp.congr_inter (hU.preimage π.continuous) hpU ?_
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    refine and_congr_left fun hz => ?_
    have hnn : 0 ≤ (π z) 0 := (normalProj_single_zero_apply_zero z).ge
    have htz : π z ∈ (extChartAt (𝓡∂ n) (boundaryPoint y)).target := by
      rw [extChartAt_halfSpace_target]
      exact hnn
    have hsymm : (extChartAt (𝓡∂ n) (boundaryPoint y)).symm (π z) = boundaryPoint z :=
      Subtype.ext (extChartAt_halfSpace_symm_apply (boundaryPoint y) hnn)
    have key := Set.ext_iff.mp hUeq (π z)
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, htz, hz, and_true, hsymm] at key
    exact key.symm
  refine ⟨hloc, ?_⟩
  have : CompleteSpace (EuclideanSpace ℝ (Fin n)) := FiniteDimensional.complete ℝ _
  rw [tangentSpace_eq_ker hloc hy, fderiv_comp_linear hG.1 π y]
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_comap]
  rfl

variable {P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}

/-- For the framing of the half-space by `ℝ^n`, the Gauss plane of a subset `M₀` at one of its
points is the orthogonal complement of the kernel of the derivative of a transverse local
equation of `M₀` at the point. -/
theorem gaussPlane_halfSpace_eq_ker {x : EuclideanHalfSpace n} (hx : x ∈ M₀)
    {G : EuclideanSpace ℝ (Fin n) → Fin c → ℝ} (hG : IsLocalEquationAt (𝓡∂ n) M₀ x G) :
    (StableFraming.const (𝓡∂ n)
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))).gaussPlane
        M₀ x =
      (LinearMap.ker (fderiv ℝ G x.1 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Fin c → ℝ))ᗮ := by
  have : CompleteSpace (EuclideanSpace ℝ (Fin n)) := FiniteDimensional.complete ℝ _
  rw [StableFraming.gaussPlane, StableFraming.map_tangentSpaceAt_prod_top _ hx hG]
  rfl

/-- Transversality to the boundary: at a boundary point of a subset `M₀` of the half-space, the
derivative of a transverse local equation of `M₀` kills some vector that points out of the
boundary hyperplane. -/
theorem exists_mem_ker_fderiv_apply_zero_ne {x : EuclideanHalfSpace n} (hx0 : x.1 0 = 0)
    {G : EuclideanSpace ℝ (Fin n) → Fin c → ℝ} (hG : IsLocalEquationAt (𝓡∂ n) M₀ x G) :
    ∃ w : EuclideanSpace ℝ (Fin n), fderiv ℝ G x.1 w = 0 ∧ w 0 ≠ 0 := by
  obtain ⟨v, hv, hnv, hvz⟩ := hG.2.1
    (fderiv ℝ G x.1 (EuclideanSpace.single (0 : Fin n) (1 : ℝ)))
  have hv0 : v 0 = 0 := apply_zero_eq_zero_of_mem_posTangentConeAt hx0 hv hnv
  have hvz' : fderiv ℝ G x.1 v = fderiv ℝ G x.1 (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) :=
    hvz
  refine ⟨EuclideanSpace.single (0 : Fin n) (1 : ℝ) - v, ?_, ?_⟩
  · rw [map_sub, hvz', sub_self]
  · have h1 : (EuclideanSpace.single (0 : Fin n) (1 : ℝ) - v) 0 = 1 - v 0 := by simp
    rw [h1, hv0]
    norm_num

/-- The plane of a framing of `M₀` at time zero at a boundary point does not contain the unit
vector normal to the boundary. -/
theorem Framing.toFun_zero_apply_single_ne
    (F : Framing (StableFraming.const (𝓡∂ n)
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) c M₀ P₀)
    (x : M₀) (hx0 : x.1.1 0 = 0) :
    (F.toFun x 0).1 (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) ≠
      EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
  intro h
  obtain ⟨G, hG⟩ := F.isSubmanifold x.1 x.2
  obtain ⟨w, hw, hw0⟩ := exists_mem_ker_fderiv_apply_zero_ne hx0 hG
  have hu : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈ (F.toFun x 0).toSubmodule := ⟨_, h⟩
  rw [F.map_zero x, gaussPlane_halfSpace_eq_ker x.2 hG] at hu
  have h1 := Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_ker.2 hw) hu
  rw [EuclideanSpace.inner_single_left] at h1
  simp at h1
  exact hw0 h1

/-- The first half of the framing of a boundary cylinder: the plane at time `t` at the point `y`
of the cylinder over the part of `M₀` in the boundary of the half-space.  It turns the normal
plane of the cylinder at `y`, at time `0`, into the Gauss plane of `M₀` at the boundary point
under `y`, at time `1`. -/
noncomputable def Framing.boundaryTurn
    (F : Framing (StableFraming.const (𝓡∂ n)
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) c M₀ P₀)
    (y : ↥(boundaryPoint ⁻¹' M₀)) (t : ℝ) : RealGrassmannian c (EuclideanSpace ℝ (Fin n)) :=
  ⟨slideProj (F.toFun ⟨boundaryPoint y, y.2⟩ 0).1 (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) t,
    isStarProjection_slideProj (F.toFun ⟨boundaryPoint y, y.2⟩ 0).2.1
      (F.toFun_zero_apply_single_ne ⟨boundaryPoint y, y.2⟩
        (normalProj_single_zero_apply_zero y.1)) t,
    (finrank_range_slideProj (F.toFun ⟨boundaryPoint y, y.2⟩ 0).2.1
      (F.toFun_zero_apply_single_ne ⟨boundaryPoint y, y.2⟩
        (normalProj_single_zero_apply_zero y.1)) t).trans (F.toFun ⟨boundaryPoint y, y.2⟩ 0).2.2⟩

/-- The first half of the framing of a boundary cylinder is continuous in the point and the
time. -/
theorem Framing.continuous_boundaryTurn
    (F : Framing (StableFraming.const (𝓡∂ n)
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) c M₀ P₀) :
    Continuous fun p : unitInterval × ↥(boundaryPoint ⁻¹' M₀) =>
      F.boundaryTurn p.2 (p.1 : ℝ) := by
  have h1 : Continuous fun p : unitInterval × ↥(boundaryPoint ⁻¹' M₀) =>
      ((⟨boundaryPoint p.2, p.2.2⟩ : M₀), (0 : unitInterval)) :=
    (Continuous.subtype_mk
      (continuous_boundaryPoint.comp (continuous_subtype_val.comp continuous_snd)) _).prodMk
      continuous_const
  have h2 : Continuous fun p : unitInterval × ↥(boundaryPoint ⁻¹' M₀) =>
      (F.toFun ⟨boundaryPoint p.2, p.2.2⟩ 0).1 :=
    continuous_subtype_val.comp (F.continuous_toFun.comp h1)
  exact Continuous.subtype_mk (continuous_slideProj h2
    (fun p => (F.toFun ⟨boundaryPoint p.2, p.2.2⟩ 0).2.1)
    (fun p => F.toFun_zero_apply_single_ne ⟨boundaryPoint p.2, p.2.2⟩
      (normalProj_single_zero_apply_zero p.2.1))
    (continuous_subtype_val.comp continuous_fst)) _

/-- The planes of the framing of a boundary cylinder: at the point `y` of the cylinder over the
part of `M₀` in the boundary of the half-space, the first half of the time turns the normal plane
of the cylinder into the Gauss plane of `M₀` at the boundary point `x` under `y`, and the second
half is the given framing at `x`. -/
noncomputable def Framing.boundaryCylinderFun
    (F : Framing (StableFraming.const (𝓡∂ n)
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) c M₀ P₀)
    (y : ↥(boundaryPoint ⁻¹' M₀)) (t : unitInterval) :
    RealGrassmannian c (EuclideanSpace ℝ (Fin n)) :=
  if ht : (t : ℝ) ≤ 1 / 2 then F.boundaryTurn y (2 * t)
  else F.toFun ⟨boundaryPoint y, y.2⟩
    ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩

/-- The planes of the framing of a boundary cylinder depend continuously on the point and the
time. -/
theorem Framing.continuous_boundaryCylinderFun
    (F : Framing (StableFraming.const (𝓡∂ n)
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) c M₀ P₀) :
    Continuous fun p : ↥(boundaryPoint ⁻¹' M₀) × unitInterval =>
      F.boundaryCylinderFun p.1 p.2 := by
  have h1 : Continuous fun p : unitInterval × ↥(boundaryPoint ⁻¹' M₀) =>
      F.toFun ⟨boundaryPoint p.2, p.2.2⟩ p.1 :=
    F.continuous_toFun.comp ((Continuous.subtype_mk
      (continuous_boundaryPoint.comp (continuous_subtype_val.comp continuous_snd)) _).prodMk
      continuous_fst)
  have h2 : ∀ s : unitInterval, Continuous fun y : ↥(boundaryPoint ⁻¹' M₀) =>
      F.toFun ⟨boundaryPoint y, y.2⟩ s := fun s =>
    h1.comp (continuous_const.prodMk continuous_id)
  have h3 : Continuous fun y : ↥(boundaryPoint ⁻¹' M₀) =>
      F.boundaryTurn y ((0 : unitInterval) : ℝ) :=
    Continuous.comp
      (g := fun p : unitInterval × ↥(boundaryPoint ⁻¹' M₀) => F.boundaryTurn p.2 (p.1 : ℝ))
      (f := fun y => ((0 : unitInterval), y)) F.continuous_boundaryTurn
      (continuous_const.prodMk continuous_id)
  let H₁ : ContinuousMap.Homotopy
      (⟨fun y => F.boundaryTurn y ((0 : unitInterval) : ℝ), h3⟩ :
        C(↥(boundaryPoint ⁻¹' M₀), RealGrassmannian c (EuclideanSpace ℝ (Fin n))))
      ⟨fun y => F.toFun ⟨boundaryPoint y, y.2⟩ 0, h2 0⟩ :=
    { toFun := fun p => F.boundaryTurn p.2 (p.1 : ℝ)
      continuous_toFun := F.continuous_boundaryTurn
      map_zero_left := fun y => rfl
      map_one_left := fun y => Subtype.ext (slideProj_one _ _) }
  let H₂ : ContinuousMap.Homotopy
      (⟨fun y => F.toFun ⟨boundaryPoint y, y.2⟩ 0, h2 0⟩ :
        C(↥(boundaryPoint ⁻¹' M₀), RealGrassmannian c (EuclideanSpace ℝ (Fin n))))
      ⟨fun y => F.toFun ⟨boundaryPoint y, y.2⟩ 1, h2 1⟩ :=
    { toFun := fun p => F.toFun ⟨boundaryPoint p.2, p.2.2⟩ p.1
      continuous_toFun := h1
      map_zero_left := fun y => rfl
      map_one_left := fun y => rfl }
  refine ((H₁.trans H₂).continuous.comp (continuous_snd.prodMk continuous_fst)).congr
    fun p => ?_
  rw [Function.comp_apply, ContinuousMap.Homotopy.trans_apply]
  rfl

/-- At time zero the plane of the framing of a boundary cylinder is the normal plane of the
cylinder. -/
theorem Framing.boundaryCylinderFun_zero
    (F : Framing (StableFraming.const (𝓡∂ n)
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) c M₀ P₀)
    (y : ↥(boundaryPoint ⁻¹' M₀)) :
    (F.boundaryCylinderFun y 0).toSubmodule =
      (tangentSpace (boundaryPoint ⁻¹' M₀) (y : EuclideanSpace ℝ (Fin n)))ᗮ := by
  obtain ⟨G, hG⟩ := F.isSubmanifold (boundaryPoint y) y.2
  obtain ⟨hG', ht⟩ := isLocalEquation_boundaryCylinder (M₀ := M₀) y.2 hG
  have hn := norm_single_zero_one (n := n)
  have hne := F.toFun_zero_apply_single_ne ⟨boundaryPoint y, y.2⟩
    (normalProj_single_zero_apply_zero y.1)
  have hP := (F.toFun ⟨boundaryPoint y, y.2⟩ 0).2.1
  rw [Framing.boundaryCylinderFun, dif_pos (by simp : (((0 : unitInterval) : ℝ)) ≤ 1 / 2)]
  change (slideProj (F.toFun ⟨boundaryPoint y, y.2⟩ 0).1
    (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) (2 * ((0 : unitInterval) : ℝ))).range = _
  have h0 : (2 : ℝ) * ((0 : unitInterval) : ℝ) = 0 := by simp
  rw [h0]
  have hA := isStarProjection_slideProj hP hne 0
  have hker : ∀ s ∈ tangentSpace (boundaryPoint ⁻¹' M₀) (y : EuclideanSpace ℝ (Fin n)),
      slideProj (F.toFun ⟨boundaryPoint y, y.2⟩ 0).1
        (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0 s = 0 := by
    intro s hs
    rw [ht] at hs
    refine slideProj_zero_apply hP hn hne ?_
    rw [← mem_orthogonal_range_iff hP]
    have hmz := (F.map_zero ⟨boundaryPoint y, y.2⟩).trans (gaussPlane_halfSpace_eq_ker y.2 hG)
    change (F.toFun ⟨boundaryPoint y, y.2⟩ 0).1.range = _ at hmz
    rw [hmz, Submodule.orthogonal_orthogonal]
    exact hs
  have hle : (slideProj (F.toFun ⟨boundaryPoint y, y.2⟩ 0).1
      (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0).range ≤
      (tangentSpace (boundaryPoint ⁻¹' M₀) (y : EuclideanSpace ℝ (Fin n)))ᗮ := by
    rintro _ ⟨z, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro s hs
    change inner ℝ s (slideProj (F.toFun ⟨boundaryPoint y, y.2⟩ 0).1
      (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0 z) = 0
    rw [← starProjection_inner_left hA, hker s hs, inner_zero_left]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hf1 := hG'.finrank_ker_add
  rw [← tangentSpace_eq_ker hG' y.2] at hf1
  have hf2 := Submodule.finrank_add_finrank_orthogonal
    (tangentSpace (boundaryPoint ⁻¹' M₀) (y : EuclideanSpace ℝ (Fin n)))
  have hf3 := (finrank_range_slideProj hP hne 0).trans
    (F.toFun ⟨boundaryPoint y, y.2⟩ 0).2.2
  omega

/-- At time one the plane of the framing of a boundary cylinder is the base plane. -/
theorem Framing.boundaryCylinderFun_one
    (F : Framing (StableFraming.const (𝓡∂ n)
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) c M₀ P₀)
    (y : ↥(boundaryPoint ⁻¹' M₀)) : (F.boundaryCylinderFun y 1).toSubmodule = P₀ := by
  rw [Framing.boundaryCylinderFun,
    dif_neg (by norm_num : ¬ (((1 : unitInterval) : ℝ)) ≤ 1 / 2)]
  have h1 : (⟨2 * ((1 : unitInterval) : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2
      ⟨(not_le.1 (by norm_num : ¬ (((1 : unitInterval) : ℝ)) ≤ 1 / 2)).le,
        (1 : unitInterval).2.2⟩⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
  rw [h1]
  exact F.map_one ⟨boundaryPoint y, y.2⟩

/-- The boundary of a framed submanifold of the half-space is framed.  A framing of a subset
`M₀` of the half-space `{0 ≤ y_0}` of `ℝ^n`, for the framing of the half-space by `ℝ^n`, gives a
framing, with the same codimension and base plane, of the cylinder over the part of `M₀` in the
boundary: the set of the points of `ℝ^n` whose boundary point lies in `M₀`.  In the first half
of the time the normal plane of the cylinder at `y` is turned into the Gauss plane of `M₀` at the
boundary point `x` under `y`; the second half is the given framing at `x`. -/
noncomputable def Framing.boundaryCylinder
    (F : Framing (StableFraming.const (𝓡∂ n)
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) c M₀ P₀) :
    Framing (StableFraming.self (EuclideanSpace ℝ (Fin n))) c (boundaryPoint ⁻¹' M₀) P₀ :=
  Framing.ofEuclidean
    (isSubmanifold := fun y hy => by
      obtain ⟨G, hG⟩ := F.isSubmanifold (boundaryPoint y) hy
      exact ⟨_, (isLocalEquation_boundaryCylinder hy hG).1⟩)
    (toFun := F.boundaryCylinderFun)
    (continuous_toFun := F.continuous_boundaryCylinderFun)
    (map_zero := F.boundaryCylinderFun_zero)
    (map_one := F.boundaryCylinderFun_one)

/-- The second half of the framing of a boundary cylinder is the given framing at the boundary
point. -/
theorem Framing.boundaryCylinder_toFun
    (F : Framing (StableFraming.const (𝓡∂ n)
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) c M₀ P₀)
    (y : ↥(boundaryPoint ⁻¹' M₀)) (t : unitInterval) :
    F.boundaryCylinder.toFun y ⟨(1 + t) / 2, half_add_mem t⟩ =
      F.toFun ⟨boundaryPoint y, y.2⟩ t := by
  by_cases ht : (1 + (t : ℝ)) / 2 ≤ 1 / 2
  · have h0 : t = 0 := Subtype.ext (le_antisymm (by change (t : ℝ) ≤ 0; linarith) t.2.1)
    subst h0
    refine (dif_pos ht).trans (Subtype.ext ?_)
    change slideProj _ (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
      (2 * ((1 + ((0 : unitInterval) : ℝ)) / 2)) = _
    rw [show (2 : ℝ) * ((1 + ((0 : unitInterval) : ℝ)) / 2) = 1 by simp, slideProj_one]
  · refine (dif_neg ht).trans ?_
    congr 1
    exact Subtype.ext (by change 2 * ((1 + (t : ℝ)) / 2) - 1 = t; ring)

/-- **A framed submanifold of the half-space restricts to the boundary.**  Let `M₀` be a framed
submanifold of codimension `c` of the half-space `{0 ≤ y_0}` of `ℝ^n`, for the framing of the
half-space by `ℝ^n`.  Then the cylinder over the part of `M₀` in the boundary hyperplane
`y_0 = 0`, the set of the points `y` of `ℝ^n` whose coordinates other than `y_0` are those of a
boundary point of `M₀`, is a framed submanifold of `ℝ^n` of the same codimension and base plane,
and in the second half of the time its framing is the given one at that boundary point. -/
theorem Framing.exists_boundaryCylinder
    (F : Framing (StableFraming.const (𝓡∂ n)
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) c M₀ P₀) :
    ∃ G : Framing (StableFraming.self (EuclideanSpace ℝ (Fin n))) c
        {y : EuclideanSpace ℝ (Fin n) | ∃ x ∈ M₀, x.1 0 = 0 ∧ ∀ j, j ≠ 0 → x.1 j = y j} P₀,
      ∀ (y : ↥{y : EuclideanSpace ℝ (Fin n) | ∃ x ∈ M₀, x.1 0 = 0 ∧ ∀ j, j ≠ 0 → x.1 j = y j})
        (x : M₀), x.1.1 0 = 0 → (∀ j, j ≠ 0 → x.1.1 j = y.1 j) → ∀ t : unitInterval,
        G.toFun y ⟨(1 + t) / 2, half_add_mem t⟩ = F.toFun x t := by
  have key : ∀ S : Set (EuclideanSpace ℝ (Fin n)), S = boundaryPoint ⁻¹' M₀ →
      ∃ G : Framing (StableFraming.self (EuclideanSpace ℝ (Fin n))) c S P₀,
        ∀ (y : ↥S) (x : M₀), x.1.1 0 = 0 → (∀ j, j ≠ 0 → x.1.1 j = y.1 j) →
          ∀ t : unitInterval, G.toFun y ⟨(1 + t) / 2, half_add_mem t⟩ = F.toFun x t := by
    rintro S rfl
    refine ⟨F.boundaryCylinder, fun y x hx0 hxj t => ?_⟩
    have hx : (⟨boundaryPoint y, y.2⟩ : M₀) = x := by
      refine Subtype.ext (Subtype.ext ?_)
      ext j
      by_cases hj : j = 0
      · subst hj
        exact (normalProj_single_zero_apply_zero y.1).trans hx0.symm
      · exact (normalProj_single_zero_apply_of_ne y.1 hj).trans (hxj j hj).symm
    rw [F.boundaryCylinder_toFun, hx]
  exact key _ (setOf_exists_boundary_eq M₀)

end Cylinder

end HigherTangle
