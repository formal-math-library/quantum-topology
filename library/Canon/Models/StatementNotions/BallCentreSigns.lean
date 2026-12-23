/-
The sign of a tetrahedron of the closed ball at its barycentre.
-/
import Canon.Models.StatementNotions.PtolemyBall
import Canon.Lemmas.StatementNotions.CollapseLifts
import Canon.Lemmas.Manifold.Orientation.LocalSignPush
import Canon.Manifold.Orientation.LocalSign.Sanity

/-!
# Signs at the barycentres of the two tetrahedra of the ball

For the triangulations of the closed ball with collapsed boundary by two tetrahedra in which one
barycentre is the cone point, the other tetrahedron has at its barycentre the sign `-1` when it is
the tetrahedron `0` and `1` when it is the tetrahedron `1`.

## Main results

* `Ptolemy.ballCentre_negative`, `Ptolemy.ballCentre_positive`.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold

namespace Ptolemy

open Canon.Models Canon.Models.DoubledTetrahedron
open Manifold (ClosedBall)

/-- A continuous factor times a map vanishing at the point is differentiable there. -/
theorem hasFDerivAt_smul_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → ℝ} {L : E → F} {A : E →L[ℝ] F} {c : E}
    (hφ : ContinuousAt φ c) (hL : HasFDerivAt L A c) (h0 : L c = 0) :
    HasFDerivAt (fun z => φ z • L z) (φ c • A) c := by
  have h1 : HasFDerivAt (fun z => (φ z - φ c) • L z) (0 : E →L[ℝ] F) c := by
    rw [hasFDerivAt_iff_isLittleO]
    have hO : (fun z => L z) =O[𝓝 c] fun z => z - c := by simpa [h0] using hL.isBigO_sub
    have hψ : (fun z => φ z - φ c) =o[𝓝 c] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hφ)
    simpa [h0] using hψ.smul_isBigO hO
  have h2 := h1.add (hL.const_smul (φ c))
  rw [zero_add] at h2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  show φ z • L z = (φ z - φ c) • L z + φ c • L z
  rw [sub_smul, sub_add_cancel]

/-- The linear part of a tetrahedron in the ball. -/
def ballLinear : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := WithLp.toLp 2 ![-(v 0 + v 1 + v 2), v 0, v 1]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring
  invFun v := WithLp.toLp 2 ![v 1, v 2, -(v 0 + v 1 + v 2)]
  left_inv v := by ext i; fin_cases i <;> simp <;> ring
  right_inv v := by ext i; fin_cases i <;> simp

/-- Its determinant is negative. -/
theorem det_ballLinear : LinearMap.det ballLinear.toLinearMap = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [ballLinear, LinearMap.toMatrix_apply]

/-- The barycentre in the coordinates at the labels `1, 2, 3`. -/
abbrev centreY : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ => 1 / 4

/-- The barycentre lies in the open tetrahedron. -/
theorem centreY_mem : centreY ∈ openTetrahedron :=
  fun i => Fin.cases (by norm_num [simplexPoint]) (fun j => by norm_num [simplexPoint]) i

/-- The tetrahedron `0` read in the ball. -/
def ballCentreMap (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((√(2 * (1 + ‖lift 0 (simplexPoint y)‖⁻¹ * minCoord (simplexPoint y))))⁻¹ *
    ‖lift 0 (simplexPoint y)‖⁻¹) • ballLinear (y - centreY)

open scoped Classical in
/-- The sphere point of a point of tetrahedron `0`. -/
def topPoint (y : EuclideanSpace ℝ (Fin 3)) : PtolemyBall.S3 :=
  if hy : simplexPoint y ∈ stdSimplex ℝ (Fin 4) then toSphere ⟨0, simplexPoint y, hy⟩
  else toSphere ⟨0, barycentre, barycentre_mem⟩

/-- On the simplex it is the image of the point. -/
theorem topPoint_of_mem {y : EuclideanSpace ℝ (Fin 3)}
    (hy : simplexPoint y ∈ stdSimplex ℝ (Fin 4)) :
    topPoint y = toSphere ⟨0, simplexPoint y, hy⟩ := dif_pos hy

/-- A point of the open tetrahedron has positive smallest coordinate. -/
theorem minCoord_pos {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ openTetrahedron) :
    0 < minCoord (simplexPoint y) := by
  obtain ⟨a, ha⟩ := exists_eq_minCoord (simplexPoint y)
  exact ha ▸ hy a

/-- The last coordinate of a point over the open tetrahedron `0` is positive. -/
theorem topPoint_three_pos {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ openTetrahedron) :
    0 < (topPoint y).1 3 := by
  have hs := (mem_domain_of_mem_openTetrahedron hy).1
  rw [topPoint_of_mem hs]
  show 0 < ‖lift 0 (simplexPoint y)‖⁻¹ * (sgn 0 * minCoord (simplexPoint y))
  simp only [sgn, if_true, one_mul]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 (lift_ne_zero 0 hs))) (minCoord_pos hy)

/-- The linear part is the vector of the first three coordinates less `1/4`. -/
theorem ballLinear_sub (y : EuclideanSpace ℝ (Fin 3)) : ballLinear (y - centreY) =
    WithLp.toLp 2 ![simplexPoint y 0 - 1 / 4, simplexPoint y 1 - 1 / 4, simplexPoint y 2 - 1 / 4] := by
  ext i
  fin_cases i
  · simp [ballLinear, simplexPoint, centreY, Fin.sum_univ_three]; ring
  · simp [ballLinear, simplexPoint, centreY]
  · show (y - centreY) 1 = simplexPoint y (2 : Fin 4) - 1 / 4
    rw [show (2 : Fin 4) = Fin.succ 1 from rfl, simplexPoint, Fin.cons_succ]
    simp [centreY]

/-- The point of the ball over the open tetrahedron `0`. -/
theorem fromS3Val_topPoint {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ openTetrahedron) :
    PtolemyBall.fromS3Val (topPoint y).1 = ballCentreMap y := by
  have hs := (mem_domain_of_mem_openTetrahedron hy).1
  rw [topPoint_of_mem hs, PtolemyBall.fromS3Val, ballCentreMap, mul_smul, ballLinear_sub]
  have h3 : (toSphere ⟨0, simplexPoint y, hs⟩).1 3 =
      ‖lift 0 (simplexPoint y)‖⁻¹ * minCoord (simplexPoint y) := by
    simp [toSphere, lift, sgn]
  rw [h3]
  congr 1
  ext i
  fin_cases i <;> simp [toSphere, lift]

/-- The map is continuous on the open tetrahedron, differentiable at the barycentre with a
positive multiple of the linear part as derivative, and vanishes there. -/
theorem ballCentreMap_spec :
    ContinuousOn ballCentreMap openTetrahedron ∧
    ∃ r : ℝ, 0 < r ∧ HasFDerivAt ballCentreMap
      (r • (ballLinear.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] _)) centreY := by
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    (√(2 * (1 + ‖lift 0 (simplexPoint y)‖⁻¹ * minCoord (simplexPoint y))))⁻¹ *
      ‖lift 0 (simplexPoint y)‖⁻¹
  have hm : Continuous fun y => minCoord (simplexPoint y) := by
    have : Continuous minCoord := by unfold minCoord; fun_prop
    exact this.comp continuous_simplexPoint
  have hl : Continuous fun y => ‖lift 0 (simplexPoint y)‖ :=
    ((continuous_lift 0).comp continuous_simplexPoint).norm
  have hpos : ∀ y ∈ openTetrahedron, 0 < ‖lift 0 (simplexPoint y)‖ := fun y hy =>
    norm_pos_iff.2 (lift_ne_zero 0 (mem_domain_of_mem_openTetrahedron hy).1)
  have hs : ∀ y ∈ openTetrahedron,
      0 < √(2 * (1 + ‖lift 0 (simplexPoint y)‖⁻¹ * minCoord (simplexPoint y))) := fun y hy => by
    have := mul_pos (inv_pos.2 (hpos y hy)) (minCoord_pos hy)
    exact Real.sqrt_pos.2 (by linarith)
  have hφ : ContinuousOn φ openTetrahedron := by
    refine ContinuousOn.mul (ContinuousOn.inv₀ ?_ fun y hy => (hs y hy).ne')
      (hl.continuousOn.inv₀ fun y hy => (hpos y hy).ne')
    exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add
      ((hl.continuousOn.inv₀ fun y hy => (hpos y hy).ne').mul hm.continuousOn)))
  refine ⟨hφ.smul (ballLinear.toContinuousLinearEquiv.continuous.comp
    (continuous_id.sub continuous_const)).continuousOn, φ centreY,
    mul_pos (inv_pos.2 (hs _ centreY_mem)) (inv_pos.2 (hpos _ centreY_mem)), ?_⟩
  refine hasFDerivAt_smul_of_eq_zero
    (hφ.continuousAt (isOpen_openTetrahedron.mem_nhds centreY_mem)) ?_ (by simp)
  exact ballLinear.toContinuousLinearEquiv.hasFDerivAt.comp centreY
    ((hasFDerivAt_id centreY).sub_const centreY)

/-- The inclusion of the ball keeps local signs at interior points. -/
theorem hasLocalSign_val {f : EuclideanSpace ℝ (Fin 3) → ClosedBall 3}
    {y : EuclideanSpace ℝ (Fin 3)} {s : ℤ} (hf : ContinuousAt f y) (hy : ‖(f y).val‖ < 1)
    (hs : (ClosedBall.orientation 3).HasLocalSign f y s) :
    (Manifold.Orientation.euclidean 3).HasLocalSign (fun z => (f z).val) y s := by
  have hx : (𝓡∂ 3).IsInteriorPoint (f y) := (ClosedBall.isInteriorPoint_iff _).2 hy
  refine hs.comp_differentiable hf hx (ClosedBall.contMDiff_val.contMDiffAt.mdifferentiableAt
    (by simp)) ?_ (ClosedBall.preserves_val (f y))
  have hT : (extChartAt (𝓡∂ 3) (f y)).target ∈ 𝓝 (extChartAt (𝓡∂ 3) (f y) (f y)) := by
    rw [← nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hx)]
    exact extChartAt_target_mem_nhdsWithin _
  filter_upwards [eventually_mem_nhds_iff.2 hT] with w hw
  refine ContinuousAt.congr (f := fun u => ((extChartAt (𝓡∂ 3) (f y)).symm u).val) ?_ ?_
  · exact ClosedBall.continuous_val.continuousAt.comp
      (((continuousOn_extChartAt_symm (f y)).continuousAt hw))
  · exact Eventually.of_forall fun u => by
      simp [writtenInExtChartAt, chartAt_self_eq, ClosedBall.val]
      rfl

/-- A lift whose value in space is a multiple of the map above has the sign of that multiple
of the linear part. -/
theorem hasLocalSign_ball {f : EuclideanSpace ℝ (Fin 3) → ClosedBall 3} {d : ℝ} {s : ℤ}
    (hv : ∀ y ∈ openTetrahedron, (f y).val = d • ballCentreMap y)
    (hd : d = 1 ∧ s = -1 ∨ d = -1 ∧ s = 1)
    (hi : InjOn f openTetrahedron) (hy : ‖(f centreY).val‖ < 1) :
    (ClosedBall.orientation 3).HasLocalSign f centreY s := by
  obtain ⟨hc, r, hr, hD⟩ := ballCentreMap_spec
  have hvc : ContinuousOn (fun z => (f z).val) openTetrahedron := (hc.const_smul d).congr hv
  have hfc : ContinuousOn f openTetrahedron :=
    ClosedBall.isEmbedding_val.isInducing.continuousOn_iff.2 hvc
  have hO := isOpen_openTetrahedron.mem_nhds centreY_mem
  obtain ⟨s', hs'⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num)
    (ClosedBall.orientation 3) isOpen_openTetrahedron hfc hi centreY_mem
  have h' := hasLocalSign_val (hfc.continuousAt hO) hy hs'
  have hd0 : d ≠ 0 := by rcases hd with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  let A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ballLinear.trans (LinearEquiv.smulOfUnit (Units.mk0 (d * r) (mul_ne_zero hd0 hr.ne')))
  have hA : LinearMap.det A.toLinearMap = -((d * r) ^ 3) := by
    have : A.toLinearMap = (d * r) • ballLinear.toLinearMap := LinearMap.ext fun v => rfl
    rw [this, LinearMap.det_smul, finrank_euclideanSpace_fin, det_ballLinear]
    ring
  have hAd : HasFDerivAt (fun z => (f z).val)
      (A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) centreY := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ (eventually_of_mem hO hv)
    refine (hD.const_smul d).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    exact smul_smul d r _
  have key := Manifold.LocalSignSanity.hasLocalSign_of_hasFDerivAt A.toContinuousLinearEquiv hAd
    (eventually_of_mem hO fun z hz => hvc.continuousAt (isOpen_openTetrahedron.mem_nhds hz)) s (by
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine Or.inr ⟨rfl, ?_⟩
        show LinearMap.det A.toLinearMap < 0
        rw [hA]
        have := pow_pos hr 3
        simp [this]
      · refine Or.inl ⟨rfl, ?_⟩
        show 0 < LinearMap.det A.toLinearMap
        rw [hA]
        have := pow_pos hr 3
        ring_nf
        linarith)
  have : s' = s := h'.unique isOpen_openTetrahedron hvc
    (ClosedBall.isEmbedding_val.injective.comp_injOn hi) centreY_mem key
  exact this ▸ hs'

/-- The tetrahedron `0` of `southHomeo` has a lift near its barycentre of sign `-1`. -/
theorem ballCentre_negative :
    ∃ f, f centreY ∉ (𝓡∂ 3).boundary (ClosedBall 3) ∧
      (∀ᶠ z in 𝓝 centreY, LiftsAt doubleGluing PtolemyBall.southHomeo 0 f z) ∧
      (ClosedBall.orientation 3).HasLocalSign f centreY (-1) := by
  let f : EuclideanSpace ℝ (Fin 3) → ClosedBall 3 := fun y => PtolemyBall.fromS3 (topPoint y)
  have hv : ∀ y ∈ openTetrahedron, (f y).val = (1 : ℝ) • ballCentreMap y := fun y hy => by
    rw [one_smul]; exact fromS3Val_topPoint hy
  have hlift : ∀ y ∈ openTetrahedron, LiftsAt doubleGluing PtolemyBall.southHomeo 0 f y := by
    intro y hy
    have hs := (mem_domain_of_mem_openTetrahedron hy).1
    refine ⟨hs, ?_⟩
    show Quot.mk _ (f y) = PtolemyBall.collapseHomeo.symm (toSphere ⟨0, simplexPoint y, hs⟩)
    rw [← topPoint_of_mem hs,
      PtolemyBall.collapseHomeo_symm_apply (by linarith [topPoint_three_pos hy])]
  have hc0 : ‖(f centreY).val‖ < 1 := by
    rw [hv _ centreY_mem]; simp [ballCentreMap]
  refine ⟨f, ?_, eventually_of_mem (isOpen_openTetrahedron.mem_nhds centreY_mem) hlift,
    hasLocalSign_ball hv (Or.inl ⟨rfl, rfl⟩) ?_ hc0⟩
  · rw [ClosedBall.boundary_eq]
    exact fun e => absurd e hc0.ne
  · intro y hy z hz e
    obtain ⟨hys, ey⟩ := hlift y hy
    obtain ⟨hzs, ez⟩ := hlift z hz
    have h1 := TetrahedralGluing.eq_of_mk_eq_of_interior (p := ⟨0, ⟨simplexPoint y, hys⟩⟩)
      (fun c => (hy c).ne') (PtolemyBall.southHomeo.injective
        ((ey.symm.trans (congrArg (Quot.mk _) e)).trans ez))
    exact simplexPoint_injective (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h1).2))

/-- The tetrahedron `1` of `northHomeo` has a lift near its barycentre of sign `1`. -/
theorem ballCentre_positive :
    ∃ f, f centreY ∉ (𝓡∂ 3).boundary (ClosedBall 3) ∧
      (∀ᶠ z in 𝓝 centreY, LiftsAt doubleGluing PtolemyBall.northHomeo 1 f z) ∧
      (ClosedBall.orientation 3).HasLocalSign f centreY 1 := by
  classical
  have hneg : ∀ y ∈ openTetrahedron, ∀ hs : simplexPoint y ∈ stdSimplex ℝ (Fin 4),
      (-toSphere ⟨1, simplexPoint y, hs⟩ : PtolemyBall.S3).1 =
        WithLp.toLp 2 ![-((topPoint y).1 0), -((topPoint y).1 1), -((topPoint y).1 2),
          (topPoint y).1 3] := by
    intro y _ hs
    have hn : ‖lift 1 (simplexPoint y)‖ = ‖lift 0 (simplexPoint y)‖ := by
      simp only [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      fin_cases i <;> simp [lift, sgn]
    rw [topPoint_of_mem hs, coe_neg_sphere]
    ext i
    fin_cases i <;> simp [toSphere, hn] <;> simp [lift, sgn]
  let q : EuclideanSpace ℝ (Fin 3) → PtolemyBall.S3 := fun y =>
    if hy : simplexPoint y ∈ stdSimplex ℝ (Fin 4) then -toSphere ⟨1, simplexPoint y, hy⟩
    else topPoint y
  let f : EuclideanSpace ℝ (Fin 3) → ClosedBall 3 := fun y => PtolemyBall.fromS3 (q y)
  have hq : ∀ y ∈ openTetrahedron, (q y).1 = WithLp.toLp 2
      ![-((topPoint y).1 0), -((topPoint y).1 1), -((topPoint y).1 2), (topPoint y).1 3] :=
    fun y hy => by
      have hs := (mem_domain_of_mem_openTetrahedron hy).1
      rw [show q y = -toSphere ⟨1, simplexPoint y, hs⟩ from dif_pos hs]
      exact hneg y hy hs
  have hv : ∀ y ∈ openTetrahedron, (f y).val = (-1 : ℝ) • ballCentreMap y := fun y hy => by
    show PtolemyBall.fromS3Val (q y).1 = _
    rw [← fromS3Val_topPoint hy, hq y hy]
    ext i
    fin_cases i <;> simp [PtolemyBall.fromS3Val]
  have hlift : ∀ y ∈ openTetrahedron, LiftsAt doubleGluing PtolemyBall.northHomeo 1 f y := by
    intro y hy
    have hs := (mem_domain_of_mem_openTetrahedron hy).1
    refine ⟨hs, ?_⟩
    show Quot.mk _ (f y) = PtolemyBall.collapseHomeo.symm (-toSphere ⟨1, simplexPoint y, hs⟩)
    rw [← show q y = -toSphere ⟨1, simplexPoint y, hs⟩ from dif_pos hs,
      PtolemyBall.collapseHomeo_symm_apply (by
        rw [hq y hy]
        show (topPoint y).1 3 ≠ -1
        linarith [topPoint_three_pos hy])]
  have hc0 : ‖(f centreY).val‖ < 1 := by
    rw [hv _ centreY_mem]; simp [ballCentreMap]
  refine ⟨f, ?_, eventually_of_mem (isOpen_openTetrahedron.mem_nhds centreY_mem) hlift,
    hasLocalSign_ball hv (Or.inr ⟨rfl, rfl⟩) ?_ hc0⟩
  · rw [ClosedBall.boundary_eq]
    exact fun e => absurd e hc0.ne
  · intro y hy z hz e
    obtain ⟨hys, ey⟩ := hlift y hy
    obtain ⟨hzs, ez⟩ := hlift z hz
    have h1 := TetrahedralGluing.eq_of_mk_eq_of_interior (p := ⟨1, ⟨simplexPoint y, hys⟩⟩)
      (fun c => (hy c).ne') (PtolemyBall.northHomeo.injective
        ((ey.symm.trans (congrArg (Quot.mk _) e)).trans ez))
    exact simplexPoint_injective (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h1).2))

end Ptolemy

end
