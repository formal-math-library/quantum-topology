/-
The half twist of two of three standard points as a turn of the standard curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TurnEigenvalue

/-!
# The half twist on the sphere with three points

The rotation by a half turn about the middle of the first two of three standard points is
holomorphic, exchanges them and negates the coordinates.  Followed by the half twist it is the end
of a family which fixes the three points and turns the coordinates at the first two by `-π` and at
the third by `π`.

## Main definitions and results

* `BordismB.MarkedSurface.middleHalfTurn`: the rotation.
* `BordismB.MarkedSurface.halfTurnFamily`: the family.
* `FarTopology.ConformalBlocks.apply_image_halfTurn`: covariantly constant sections at the image
  of the standard curve under the half twist.
-/

open Set Filter Metric Function Topology BordismB FarTopology FarTopology.RoundSphere CFT
open scoped Manifold ContDiff TensorProduct RealInnerProductSpace

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ RoundSphere.chartedSpace

noncomputable section

namespace BordismB.MarkedSurface

/-- The middle between the first two of three standard points. -/
def middleAngle : ℝ :=
  standardAngle 3 0 + Real.pi / (3 : ℕ)

/-- The reflection of the angles at the middle exchanges the first two standard angles. -/
theorem two_mul_middleAngle_sub (l : Fin 3) :
    ((2 * middleAngle - standardAngle 3 l : ℝ) : Real.Angle) =
      standardAngle 3 (Equiv.swap 0 1 l) := by
  refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ?_
  fin_cases l
  · exact ⟨0, by simp [middleAngle, standardAngle]; ring⟩
  · exact ⟨0, by simp [middleAngle, standardAngle]; ring⟩
  · exact ⟨-1, by simp [middleAngle, standardAngle, Equiv.swap_apply_def]; ring⟩

/-- The third standard point is the antipode of the middle of the other two. -/
theorem middleAngle_add_pi : ((middleAngle + Real.pi : ℝ) : Real.Angle) = standardAngle 3 2 := by
  refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨0, ?_⟩
  simp [middleAngle, standardAngle]
  ring

/-- The coordinates at congruent angles agree. -/
theorem sphereCoord_congr_angle {α β : ℝ} (h : (α : Real.Angle) = β) :
    (sphereCoord α : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ) = sphereCoord β := by
  have hc : Real.cos α = Real.cos β := by rw [← Real.Angle.cos_coe, h, Real.Angle.cos_coe]
  have hs : Real.sin α = Real.sin β := by rw [← Real.Angle.sin_coe, h, Real.Angle.sin_coe]
  funext p
  rw [sphereCoord_apply, sphereCoord_apply, equatorCoord_apply, equatorCoord_apply, hc, hs]

/-- The rotation by a half turn about the middle. -/
def middleHalfTurn :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier :=
  Manifold.sphereEquatorTurn middleAngle (fun _ => Real.pi) contDiff_const

/-- The rotation on a point of three-space. -/
theorem middleHalfTurn_val (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (middleHalfTurn x).1 = Surface.equatorHalfTurn middleAngle x.1 :=
  Surface.equatorTurn_of_cos_eq_neg_one Real.cos_pi

/-- **The half turn negates the coordinates**, read at the reflected centres. -/
theorem sphereCoord_middleHalfTurn (α : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    sphereCoord (2 * middleAngle - α) (middleHalfTurn x) = -sphereCoord α x := by
  show -Complex.I * equatorCoord _ (middleHalfTurn x).1 = -(-Complex.I * equatorCoord α x.1)
  rw [middleHalfTurn_val, ← mul_neg (-Complex.I)]
  congr 1
  have key : ∀ β (q : EuclideanSpace ℝ (Fin 3)), equatorCoord β q =
      ⟨Surface.equatorFrame β q 1 / (1 + Surface.equatorFrame β q 0),
        Surface.equatorFrame β q 2 / (1 + Surface.equatorFrame β q 0)⟩ := fun β q => by
    rw [equatorCoord_apply, Surface.equatorFrame_apply]
    rfl
  rw [key, key, Surface.equatorFrame_equatorHalfTurn]
  apply Complex.ext <;> simp [neg_div]

/-- The half turn exchanges the first two points and fixes the third. -/
theorem middleHalfTurn_standardPoint (l : Fin 3) :
    middleHalfTurn (standardPoint 3 l) = standardPoint 3 (Equiv.swap 0 1 l) := by
  refine Subtype.ext ((middleHalfTurn_val _).trans ?_)
  rw [standardPoint_val, standardPoint_val]
  have hc := congrArg Real.Angle.cos (two_mul_middleAngle_sub l)
  have hs := congrArg Real.Angle.sin (two_mul_middleAngle_sub l)
  rw [Real.Angle.cos_coe, Real.Angle.cos_coe, Real.cos_sub] at hc
  rw [Real.Angle.sin_coe, Real.Angle.sin_coe, Real.sin_sub] at hs
  ext i
  fin_cases i <;> simp [Surface.equatorHalfTurn, Surface.equatorPoint]
  · exact hc
  · exact hs

/-- **The half turn is holomorphic on the Riemann sphere.** -/
theorem mdifferentiable_middleHalfTurn :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (M' := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) middleHalfTurn := by
  have := RoundSphere.isManifold
  intro p
  obtain ⟨α, hα⟩ : ∃ α, p ∈ (sphereCoord α).source := by
    by_contra! h
    have h0 := h 0
    have h1 := h Real.pi
    simp only [mem_sphereCoord_source, ne_eq, not_not] at h0 h1
    have he : Surface.equatorPoint Real.pi = -Surface.equatorPoint 0 := by
      ext i
      fin_cases i <;> simp [Surface.equatorPoint]
    rw [he, inner_neg_left] at h1
    linarith
  have hR : middleHalfTurn p ∈ (sphereCoord (2 * middleAngle - α)).source := by
    show ⟪Surface.equatorPoint (2 * middleAngle - α), (middleHalfTurn p).1⟫ ≠ -1
    rw [show (middleHalfTurn p).1 = _ from middleHalfTurn_val p,
      Surface.inner_reflect_equatorHalfTurn]
    exact hα
  have h1 := ((contMDiffOn_symm_of_mem_maximalAtlas
    (sphereCoord_mem_maximalAtlas (2 * middleAngle - α))).contMDiffAt
      ((sphereCoord (2 * middleAngle - α)).open_target.mem_nhds (mem_univ _))).comp p
    ((contDiff_neg.contMDiff.contMDiffAt).comp p ((contMDiffOn_of_mem_maximalAtlas
      (sphereCoord_mem_maximalAtlas α)).contMDiffAt ((sphereCoord α).open_source.mem_nhds hα)))
  refine (h1.mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [middleHalfTurn.continuous.continuousAt.preimage_mem_nhds
    ((sphereCoord (2 * middleAngle - α)).open_source.mem_nhds hR)] with q hq
  refine ((sphereCoord (2 * middleAngle - α)).left_inv hq).symm.trans ?_
  exact congrArg _ (sphereCoord_middleHalfTurn α q)

/-- The cap of the pair turned by `π τ` against the rotation by `π τ`. -/
def collarTurn (τ : ℝ) :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier :=
  Manifold.sphereEquatorTurn middleAngle
    (fun t => capAngle (3 * Real.pi / (2 * (3 : ℕ))) (7 * Real.pi / (4 * (3 : ℕ))) (Real.pi * τ) t -
      Real.pi * τ) ((contDiff_capAngle _ _ _).sub contDiff_const)

/-- The collar is fixed near the first two points. -/
theorem eventually_collarTurn_eq_self (τ : ℝ) {l : Fin 3} (h : l ≠ 2) :
    ∀ᶠ y in 𝓝 (standardPoint 3 l : (ClosedOrientedManifold.sphere 2).carrier),
      collarTurn τ y = y := by
  have hl : l = 0 ∨ l = 0 + 1 := by fin_cases l <;> simp_all
  have hc : Continuous fun y : (ClosedOrientedManifold.sphere 2).carrier =>
      ⟪Surface.equatorPoint (standardAngle 3 l), y.1⟫ := by fun_prop
  have hlt : Real.cos (Real.pi / (2 * (3 : ℕ))) <
      ⟪Surface.equatorPoint (standardAngle 3 l), (standardPoint 3 l).1⟫ := by
    rw [standardPoint_val, Surface.inner_equatorPoint, sub_self]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by norm_num; linarith [Real.pi_pos])
      (by positivity)
  filter_upwards [(hc.tendsto _).eventually (lt_mem_nhds hlt)] with y hy
  refine Subtype.ext (Surface.equatorTurn_of_cos_eq_one ?_)
  rw [capAngle_of_le (cos_pairRadius (by norm_num))
    (show _ ≤ ⟪Surface.equatorPoint middleAngle, y.1⟫ from
      le_inner_middle (n := 3) (by norm_num) hl (norm_sphere_val y) hy), sub_self, Real.cos_zero]

/-- The collar turns the coordinate at the third point. -/
theorem eventually_sphereCoord_collarTurn (τ : ℝ) :
    ∀ᶠ y in 𝓝 (standardPoint 3 2 : (ClosedOrientedManifold.sphere 2).carrier),
      sphereCoord (standardAngle 3 2) (collarTurn τ y) =
        Complex.exp (((Real.pi * τ : ℝ) : ℂ) * Complex.I) * sphereCoord (standardAngle 3 2) y := by
  have hant : Surface.equatorPoint (standardAngle 3 2) = -Surface.equatorPoint middleAngle := by
    have hc := congrArg Real.Angle.cos middleAngle_add_pi
    have hs := congrArg Real.Angle.sin middleAngle_add_pi
    rw [Real.Angle.cos_coe, Real.Angle.cos_coe, Real.cos_add_pi] at hc
    rw [Real.Angle.sin_coe, Real.Angle.sin_coe, Real.sin_add_pi] at hs
    ext i
    fin_cases i <;> simp [Surface.equatorPoint, ← hc, ← hs]
  have hopp : ∀ (θ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)),
      Surface.equatorTurn middleAngle θ q =
        Surface.equatorTurn (standardAngle 3 2) (fun t => -θ (-t)) q := by
    intro θ q
    have hf : ∀ p, Surface.equatorFrame (standardAngle 3 2) p =
        !₂[-Surface.equatorFrame middleAngle p 0, -Surface.equatorFrame middleAngle p 1,
          Surface.equatorFrame middleAngle p 2] := fun p => by
      have e := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v 1, v 2)) hant
      simp [Surface.equatorPoint] at e
      ext i
      fin_cases i <;> simp [Surface.equatorFrame_apply, e.1, e.2] <;> ring
    symm
    refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    rw [hf (Surface.equatorTurn middleAngle θ q), hf q, Surface.equatorTurn,
      LinearIsometryEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> simp [Surface.axisTwist_apply]
    ring
  set θ : ℝ → ℝ := fun t => -(capAngle (3 * Real.pi / (2 * (3 : ℕ)))
    (7 * Real.pi / (4 * (3 : ℕ))) (Real.pi * τ) (-t) - Real.pi * τ)
  have hθ : ContDiff ℝ ∞ θ :=
    (((contDiff_capAngle _ _ _).comp contDiff_neg).sub contDiff_const).neg
  have hc : Continuous fun y : (ClosedOrientedManifold.sphere 2).carrier =>
      ⟪Surface.equatorPoint middleAngle, y.1⟫ := by fun_prop
  have hlt : ⟪Surface.equatorPoint middleAngle, (standardPoint 3 2).1⟫ <
      Real.cos (7 * Real.pi / (4 * (3 : ℕ))) := by
    rw [standardPoint_val, hant, inner_neg_right, Surface.inner_equatorPoint, sub_self,
      Real.cos_zero, ← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl
      (by norm_num; linarith [Real.pi_pos])
  filter_upwards [(hc.tendsto _).eventually (gt_mem_nhds hlt),
    (sphereCoord (standardAngle 3 2)).open_source.mem_nhds
      (FarTopology.ConformalBlocks.standardPoint_mem_sphereCoord_source 3 2)] with y hy hys
  have he : collarTurn τ y = Manifold.sphereEquatorTurn (standardAngle 3 2) θ hθ y :=
    Subtype.ext (hopp _ y.1)
  rw [he]
  refine (sphereCoord_equatorTurn hθ hys).trans ?_
  congr 4
  show -(capAngle _ _ (Real.pi * τ) (-⟪Surface.equatorPoint (standardAngle 3 2), y.1⟫) -
    Real.pi * τ) = _
  rw [hant, inner_neg_left, neg_neg, capAngle_of_ge (cos_pairRadius (by norm_num)) hy.le]
  ring

/-- The family from the identity to the half twist after the half turn. -/
def halfTurnFamily (τ : ℝ) :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier :=
  ((pointCap 3 1 (-Real.pi * τ)).trans (pointCap 3 0 (-Real.pi * τ))).trans (collarTurn τ)

/-- The family starts at the identity. -/
theorem halfTurnFamily_zero (x : (ClosedOrientedManifold.sphere 2).carrier) :
    halfTurnFamily 0 x = x := by
  show collarTurn 0 (pointCap 3 0 (-Real.pi * 0) (pointCap 3 1 (-Real.pi * 0) x)) = x
  rw [mul_zero, pointCap_zero, pointCap_zero]
  exact Subtype.ext (Surface.equatorTurn_of_cos_eq_one (by simp [capAngle]))

/-- **The family ends at the half twist after the half turn.** -/
theorem halfTurnFamily_one (x : (ClosedOrientedManifold.sphere 2).carrier) :
    halfTurnFamily 1 x = halfTurnMap 3 0 (middleHalfTurn x) := by
  show collarTurn 1 (pointCap 3 0 (-Real.pi * 1) (pointCap 3 1 (-Real.pi * 1) x)) =
    pairCap 3 0 Real.pi (pointCap 3 1 (-Real.pi) (pointCap 3 0 (-Real.pi) (middleHalfTurn x)))
  rw [mul_one]
  have hconj : ∀ l c (y : (ClosedOrientedManifold.sphere 2).carrier),
      pointCap 3 (Equiv.swap 0 1 l) c (middleHalfTurn y) = middleHalfTurn (pointCap 3 l c y) :=
    fun l c y => by
      refine Subtype.ext ?_
      rw [pointCap_val, middleHalfTurn_val, middleHalfTurn_val, pointCap_val,
        ← Surface.equatorTurn_congr_angle (two_mul_middleAngle_sub l),
        Surface.equatorTurn_equatorHalfTurn]
  have e0 : pointCap 3 0 (-Real.pi) (middleHalfTurn x) =
      middleHalfTurn (pointCap 3 1 (-Real.pi) x) := hconj 1 _ x
  have e1 : ∀ y, pointCap 3 1 (-Real.pi) (middleHalfTurn y) =
      middleHalfTurn (pointCap 3 0 (-Real.pi) y) := hconj 0 _
  rw [e0, e1]
  set z := pointCap 3 0 (-Real.pi) (pointCap 3 1 (-Real.pi) x)
  refine Subtype.ext ?_
  rw [pairCap_val, middleHalfTurn_val,
    ← Surface.equatorTurn_of_cos_eq_neg_one (θ := fun _ => -Real.pi) (by simp)]
  show Surface.equatorTurn middleAngle _ z.1 =
    Surface.equatorTurn middleAngle _ (Surface.equatorTurn middleAngle _ z.1)
  rw [Surface.equatorTurn_equatorTurn]
  simp only [mul_one, sub_eq_add_neg]

/-- The collars are smooth in the time and the point. -/
theorem contMDiff_collarTurn :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => collarTurn q.1 q.2 :=
  Manifold.contMDiff_sphereEquatorTurn_family middleAngle
    (fun q => capAngle (3 * Real.pi / (2 * (3 : ℕ))) (7 * Real.pi / (4 * (3 : ℕ))) (Real.pi * q.1)
      q.2 - Real.pi * q.1)
    ((contDiff_capAngle_family _ _ _).sub (contDiff_const.mul contDiff_fst))
    fun τ => (contDiff_capAngle _ _ (Real.pi * τ)).sub
      (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => Real.pi * τ)

/-- The stages on a point. -/
theorem halfTurnFamily_apply (τ : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    halfTurnFamily τ x =
      collarTurn τ (pointCap 3 0 (-Real.pi * τ) (pointCap 3 1 (-Real.pi * τ) x)) :=
  rfl

/-- The family is smooth. -/
theorem contMDiff_halfTurnFamily :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => halfTurnFamily q.1 q.2 := by
  have hA := (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) (n := ∞) (M := ℝ)
    (N := (ClosedOrientedManifold.sphere 2).carrier)).prodMk
      (contMDiff_pointCap_family 3 1 (-Real.pi))
  have hB := (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) (n := ∞) (M := ℝ)
    (N := (ClosedOrientedManifold.sphere 2).carrier)).prodMk
      ((contMDiff_pointCap_family 3 0 (-Real.pi)).comp hA)
  have hC := contMDiff_collarTurn.comp hB
  simp only [Function.comp_def] at hC
  simp only [halfTurnFamily_apply]
  exact hC

/-- The stages preserve the orientation. -/
theorem preserves_halfTurnFamily (τ : ℝ) :
    (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2)
      (halfTurnFamily τ) := by
  refine ((preserves_pointCap 3 1 _).diffeomorph_trans
    (preserves_pointCap 3 0 _)).diffeomorph_trans ?_
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
    Manifold.connectedSpace_sphere 2
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 := standardPoint 3 0
  let f : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 := collarTurn τ
  have he : id =ᶠ[𝓝 x₀] f :=
    (eventually_collarTurn_eq_self τ (by decide)).mono fun y hy => hy.symm
  intro x
  exact (((Manifold.sphereOrientation 2).preservesAt_id x₀).congr_of_eventuallyEq he
    ).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun y _ => f.isLocalDiffeomorph y) (Set.mem_univ x₀) (Set.mem_univ x)

/-- The stages fix the standard points. -/
theorem halfTurnFamily_standardPoint (τ : ℝ) (l : Fin 3) :
    halfTurnFamily τ (standardPoint 3 l) = standardPoint 3 l := by
  rw [halfTurnFamily_apply, FarTopology.ConformalBlocks.pointCap_standardPoint,
    FarTopology.ConformalBlocks.pointCap_standardPoint]
  by_cases h : l = 2
  · subst h
    have hc := congrArg Real.Angle.cos middleAngle_add_pi
    have hs := congrArg Real.Angle.sin middleAngle_add_pi
    rw [Real.Angle.cos_coe, Real.Angle.cos_coe, Real.cos_add_pi] at hc
    rw [Real.Angle.sin_coe, Real.Angle.sin_coe, Real.sin_add_pi] at hs
    have hv : (standardPoint 3 2).1 = -Surface.equatorPoint middleAngle := by
      rw [standardPoint_val]
      ext i
      fin_cases i <;> simp [Surface.equatorPoint, ← hc, ← hs]
    refine Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_sphere_val _)
      (norm_sphere_val _)).1 ?_)
    show ⟪Surface.equatorTurn middleAngle _ (standardPoint 3 2).1, (standardPoint 3 2).1⟫ = 1
    rw [hv, inner_neg_right, real_inner_comm, Surface.inner_equatorTurn, inner_neg_right,
      Surface.inner_equatorPoint, sub_self, Real.cos_zero, neg_neg]
  · exact (eventually_collarTurn_eq_self τ h).self_of_nhds

end BordismB.MarkedSurface

namespace FarTopology.ConformalBlocks

open BordismB.MarkedSurface

/-- The rates of the half twist family at the three points. -/
def halfTurnRate : PointIndex (standardSphere 3) 0 → ℝ :=
  Sum.elim (fun p => if (standardNumbering 3).symm p = 2 then Real.pi else -Real.pi) fun i =>
    i.elim0

/-- The rate at the `l`-th point. -/
theorem halfTurnRate_inl (l : Fin 3) :
    halfTurnRate (Sum.inl (standardNumbering 3 l)) = if l = 2 then Real.pi else -Real.pi := by
  show (if (standardNumbering 3).symm (standardNumbering 3 l) = 2 then _ else _) = _
  rw [Equiv.symm_apply_apply]

/-- **The family turns the standard curve.** -/
theorem isTurning_halfTurnFamily :
    PointedCurve.IsTurning (standardCurve 3) halfTurnFamily halfTurnRate := by
  refine ⟨contMDiff_halfTurnFamily, preserves_halfTurnFamily, ?_, ?_⟩
  · rintro τ (p | i)
    · obtain ⟨l, rfl⟩ := (standardNumbering 3).surjective p
      exact halfTurnFamily_standardPoint τ l
    · exact i.elim0
  · rintro τ (p | i)
    · obtain ⟨l, rfl⟩ := (standardNumbering 3).surjective p
      show ∀ᶠ y in 𝓝 (standardPoint 3 l : (ClosedOrientedManifold.sphere 2).carrier),
        sphereCoord (standardAngle 3 ((standardNumbering 3).symm (standardNumbering 3 l)))
          (halfTurnFamily τ y) =
            PointedCurve.turnFactor (halfTurnRate (Sum.inl (standardNumbering 3 l))) τ *
          sphereCoord (standardAngle 3 ((standardNumbering 3).symm (standardNumbering 3 l))) y
      rw [halfTurnRate_inl, Equiv.symm_apply_apply]
      have hmove : ∀ i, Tendsto (pointCap 3 i (-Real.pi * τ))
          (𝓝 (standardPoint 3 l)) (𝓝 (standardPoint 3 l)) := fun i => by
        have h := (pointCap 3 i (-Real.pi * τ)).continuous.tendsto (standardPoint 3 l)
        rwa [pointCap_standardPoint] at h
      fin_cases l
      · filter_upwards [eventually_pointCap_eq_self (j := (1 : Fin 3)) (by decide) (-Real.pi * τ),
          eventually_sphereCoord_pointCap (0 : Fin 3) (-Real.pi * τ),
          (hmove 0).eventually (eventually_collarTurn_eq_self τ (by decide))] with y h1 h0 hG
        rw [halfTurnFamily_apply, h1]
        refine (congrArg _ hG).trans (h0.trans ?_)
        simp [PointedCurve.turnFactor]
      · filter_upwards [(hmove 1).eventually
            (eventually_pointCap_eq_self (j := (0 : Fin 3)) (by decide) (-Real.pi * τ)),
          eventually_sphereCoord_pointCap (1 : Fin 3) (-Real.pi * τ),
          (hmove 1).eventually (eventually_collarTurn_eq_self τ (by decide))] with y h0 h1 hG
        rw [halfTurnFamily_apply]
        refine (congrArg _ ((congrArg _ h0).trans hG)).trans (h1.trans ?_)
        simp [PointedCurve.turnFactor]
      · filter_upwards [eventually_pointCap_eq_self (j := (1 : Fin 3)) (by decide) (-Real.pi * τ),
          eventually_pointCap_eq_self (j := (0 : Fin 3)) (by decide) (-Real.pi * τ),
          eventually_sphereCoord_collarTurn τ] with y h1 h0 hG
        rw [halfTurnFamily_apply, h1, h0]
        refine hG.trans ?_
        simp [PointedCurve.turnFactor]
    · exact i.elim0

/-- The half turn is holomorphic on the standard curve. -/
theorem mdifferentiable_middleHalfTurn_standardCurve :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := (standardCurve 3).complexStructure.Curve)
      (M' := (standardCurve 3).complexStructure.Curve) middleHalfTurn :=
  mdifferentiable_middleHalfTurn

/-- **The image under the half twist is the end of the family.** -/
theorem isExtension_halfTurnFamily :
    IsExtension (Embedding.refl _) (isTurning_halfTurnFamily.curve 1)
      ((standardCurve 3).image (halfTurn 3 (by norm_num) 0)) := by
  set c := standardCurve 3
  set h := halfTurn 3 (by norm_num) 0
  have hF : ∀ x, halfTurnFamily 1 x = h.1 (middleHalfTurn x) := halfTurnFamily_one
  refine isTurning_halfTurnFamily.isExtension_curve ?_ ?_
  · exact fun y => (((c.isImage_image h).1.comp mdifferentiable_middleHalfTurn_standardCurve) y
      ).congr_of_eventuallyEq (.of_forall hF)
  rintro (p | i)
  swap
  · exact i.elim0
  refine ⟨((c.image h).point_inl p).trans (c.point_inl p).symm, ?_⟩
  obtain ⟨l, rfl⟩ := (standardNumbering 3).surjective p
  set q := standardNumbering 3 (Equiv.swap 0 1 l)
  have hq : indexEquiv h 0 (Sum.inl q) = Sum.inl (standardNumbering 3 l) :=
    congrArg Sum.inl (Subtype.ext ((halfTurn_apply 3 (by norm_num) 0 _).trans
      (congrArg (standardPoint 3) (Equiv.swap_apply_self _ _ l))))
  have hR : Tendsto (fun y => middleHalfTurn ((halfTurnFamily 1).symm y))
      (𝓝 (standardPoint 3 l : (ClosedOrientedManifold.sphere 2).carrier))
      (𝓝 (c.point (Sum.inl q))) := by
    have h1 := (middleHalfTurn.continuous.comp (halfTurnFamily 1).symm.continuous).tendsto
      (standardPoint 3 l)
    rwa [Function.comp_apply, show (halfTurnFamily 1).symm (standardPoint 3 l) = standardPoint 3 l
      from (halfTurnFamily 1).toEquiv.symm_apply_eq.2 (halfTurnFamily_standardPoint 1 l).symm,
      middleHalfTurn_standardPoint] at h1
  have hS : Tendsto (halfTurnFamily 1).symm
      (𝓝 (standardPoint 3 l : (ClosedOrientedManifold.sphere 2).carrier))
      (𝓝 (standardPoint 3 l)) := by
    have h1 := (halfTurnFamily 1).symm.continuous.tendsto (standardPoint 3 l)
    rwa [show (halfTurnFamily 1).symm (standardPoint 3 l) = standardPoint 3 l from
      (halfTurnFamily 1).toEquiv.symm_apply_eq.2 (halfTurnFamily_standardPoint 1 l).symm] at h1
  filter_upwards [hR.eventually ((c.isImage_image h).coord_eventuallyEq (Sum.inl q)),
    hS.eventually (isTurning_halfTurnFamily.coord_apply 1 (Sum.inl (standardNumbering 3 l)))]
    with y hy hy'
  set x := (halfTurnFamily 1).symm y
  have hxy : halfTurnFamily 1 x = y := (halfTurnFamily 1).apply_symm_apply y
  rw [hq] at hy
  replace hy : (c.image h).coord (Sum.inl (standardNumbering 3 l)) y =
      c.coord (Sum.inl q) (middleHalfTurn x) :=
    (congrArg _ ((hF x).symm.trans hxy).symm).trans hy
  replace hy' : c.coord (Sum.inl (standardNumbering 3 l)) y =
      -c.coord (Sum.inl (standardNumbering 3 l)) x := by
    refine (congrArg _ hxy.symm).trans (hy'.trans ?_)
    have hm : PointedCurve.turnFactor (halfTurnRate (Sum.inl (standardNumbering 3 l))) 1 = -1 := by
      rw [halfTurnRate_inl]
      split_ifs <;> simp [PointedCurve.turnFactor, Complex.exp_neg]
    erw [hm]
    ring
  rw [hy, hy']
  show sphereCoord (standardAngle 3 ((standardNumbering 3).symm q)) (middleHalfTurn x) =
    -sphereCoord (standardAngle 3 ((standardNumbering 3).symm (standardNumbering 3 l))) x
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (congrFun (sphereCoord_congr_angle (two_mul_middleAngle_sub l)).symm _).trans
    (sphereCoord_middleHalfTurn _ x)

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- **Covariantly constant sections at the image under the half twist**: on tensors of
eigenvectors of `L 0` with eigenvalues `δ` they are multiplied by
`exp (π i (δ 0 + δ 1 - δ 2))`. -/
theorem apply_image_halfTurn {L : (standardSphere 3).points → Weight N K} (Φ : flatSections hN L)
    {u : ∀ i, slModule hN (pointWeight hN L i)} {δ : PointIndex (standardSphere 3) 0 → ℂ}
    (hu : ∀ i, sugawaraOperator hN (pointWeight hN L i) 0 (u i) = δ i • u i) :
    Φ.1 0 ((standardCurve 3).image (halfTurn 3 (by norm_num) 0)) (PiTensorProduct.tprod ℂ u) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (δ (Sum.inl (standardNumbering 3 0)) +
          δ (Sum.inl (standardNumbering 3 1)) - δ (Sum.inl (standardNumbering 3 2)))) *
        Φ.1 0 (standardCurve 3) (PiTensorProduct.tprod ℂ u) := by
  have h := isTurning_halfTurnFamily
  have e0 : Φ.1 0 (h.curve 0) = Φ.1 0 (standardCurve 3) := by
    refine flatSection_eq_of_isExtension_refl Φ (h.isExtension_curve ?_ fun i => ⟨rfl, .rfl⟩)
    exact fun y => (mdifferentiable_id y).congr_of_eventuallyEq (.of_forall halfTurnFamily_zero)
  rw [← flatSection_eq_of_isExtension_refl Φ isExtension_halfTurnFamily, h.apply_curve Φ hu 1, e0]
  congr 2
  rw [← ((standardNumbering 3).trans (Equiv.sumEmpty (standardSphere 3).points (Fin 0)).symm
    ).sum_comp, Fin.sum_univ_three]
  show -((halfTurnRate (Sum.inl (standardNumbering 3 0)) : ℂ) * Complex.I *
      δ (Sum.inl (standardNumbering 3 0)) +
    (halfTurnRate (Sum.inl (standardNumbering 3 1)) : ℂ) * Complex.I *
      δ (Sum.inl (standardNumbering 3 1)) +
    (halfTurnRate (Sum.inl (standardNumbering 3 2)) : ℂ) * Complex.I *
      δ (Sum.inl (standardNumbering 3 2))) * ((1 : ℝ) : ℂ) = _
  simp only [halfTurnRate_inl, Fin.reduceEq, if_false, if_true]
  push_cast
  ring

end FarTopology.ConformalBlocks

end
