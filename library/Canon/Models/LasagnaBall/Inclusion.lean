/-
The inclusion of the unit ball and its inverse.
-/
import Canon.Lasagna.Transport
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# The inclusion of a unit ball and its inverse

For a manifold `W` which is the closed unit ball of `ℝ⁴` with inclusion `j`, the inverse of `j`
is smooth on the closed ball up to the sphere, the boundary of `W` goes to the sphere and the
vectors pointing into `W` go to vectors with negative radial component.

## Main results

* `Lasagna.IsUnitBall.inv`: the inverse of the inclusion, extended to `ℝ⁴`.
* `Lasagna.IsUnitBall.contMDiffOn_inv`: it is smooth on the closed ball.
* `Lasagna.IsUnitBall.isBoundaryPoint_iff`: the boundary goes to the sphere.
* `Lasagna.IsUnitBall.inner_neg_of_inward`, `Lasagna.IsUnitBall.inward_of_inner_neg`: a vector
  points into `W` exactly when its image has negative radial component.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Manifold.ClosedBall

variable {n : ℕ} [NeZero n]

open Classical in
/-- A point of Euclidean space as a point of the closed ball if it lies in it, the centre
otherwise. -/
def ofVec (z : EuclideanSpace ℝ (Fin n)) : ClosedBall n :=
  if h : ‖z‖ ≤ 1 then mk z h else mk 0 (by simp)

omit [NeZero n] in
theorem val_ofVec {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ ≤ 1) : (ofVec z).val = z := by
  rw [ofVec, dif_pos hz, val_mk]

/-- On the closed unit ball the inverse of the inclusion is smooth. -/
theorem contMDiffOn_ofVec : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞
    (ofVec : EuclideanSpace ℝ (Fin n) → ClosedBall n) (closedBall 0 1) := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  obtain ⟨U, hU⟩ : ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U z ≠ pole n := by
    by_cases h : z = pole n
    · exact ⟨LinearIsometryEquiv.neg ℝ, by simpa [h] using neg_pole_ne_pole⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ _, by simpa using h⟩
  have hsrc : ofVec z ∈ (chart U).source := by
    show U (ofVec z).val ≠ pole n
    rwa [val_ofVec hz']
  have hcont : ContinuousOn (ofVec : EuclideanSpace ℝ (Fin n) → ClosedBall n) (closedBall 0 1) := by
    rw [isEmbedding_val.continuousOn_iff]
    exact continuousOn_id.congr fun w hw => val_ofVec (mem_closedBall_zero_iff.1 hw)
  rw [contMDiffWithinAt_iff_target_of_mem_maximalAtlas (chart_mem_maximalAtlas U) hsrc]
  refine ⟨hcont z hz, ?_⟩
  have h1 : ContDiffAt ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin n) => EuclideanGeometry.inversion (pole n) (Real.sqrt 2) (U v))
      z :=
    ContDiffAt.inversion contDiffAt_const contDiffAt_const U.contDiff.contDiffAt hU
  refine h1.contMDiffAt.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hopen : IsOpen {v : EuclideanSpace ℝ (Fin n) | U v ≠ pole n} :=
      isOpen_ne_fun U.continuous continuous_const
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hU), self_mem_nhdsWithin]
      with w hw hw'
    have hw'' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw'
    simp only [comp_apply, OpenPartialHomeomorph.extend_coe,
      modelWithCornersEuclideanHalfSpace_toFun]
    rw [val_chart_apply U (x := ofVec w) (by
      show U (ofVec w).val ≠ pole n
      rwa [val_ofVec hw'']), val_ofVec hw'']
  · simp only [comp_apply, OpenPartialHomeomorph.extend_coe,
      modelWithCornersEuclideanHalfSpace_toFun]
    rw [val_chart_apply U hsrc, val_ofVec hz']

end Manifold.ClosedBall

namespace Lasagna

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {j : W → EuclideanSpace ℝ (Fin 4)}

namespace IsUnitBall

theorem contMDiff (hj : IsUnitBall o j) : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ j := hj.2.1

theorem injective (hj : IsUnitBall o j) : Injective j := hj.2.2.1

theorem range_eq (hj : IsUnitBall o j) : range j = closedBall 0 1 := hj.2.2.2.1

theorem mem_closedBall (hj : IsUnitBall o j) (x : W) : j x ∈ closedBall 0 1 :=
  hj.range_eq ▸ mem_range_self x

theorem bijective_mfderiv (hj : IsUnitBall o j) (x : W) :
    Bijective (mfderiv (𝓡∂ 4) (𝓡 4) j x) := by
  obtain ⟨A, hA, -⟩ := hj.2.2.2.2 x
  have h : ⇑(mfderiv (𝓡∂ 4) (𝓡 4) j x) = ⇑A := funext fun v => (hA v).symm
  rw [h]
  exact A.bijective

/-- The point of `W` over a point of the closed ball model. -/
def ofBall (hj : IsUnitBall o j) (p : Manifold.ClosedBall 4) : W :=
  (show p.val ∈ range j from hj.range_eq.symm ▸ mem_closedBall_zero_iff.2 p.norm_val_le).choose

theorem apply_ofBall (hj : IsUnitBall o j) (p : Manifold.ClosedBall 4) :
    j (hj.ofBall p) = p.val :=
  (show p.val ∈ range j from
    hj.range_eq.symm ▸ mem_closedBall_zero_iff.2 p.norm_val_le).choose_spec

theorem contMDiff_ofBall (hj : IsUnitBall o j) : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ hj.ofBall := by
  have : CompactSpace W := hj.1
  exact Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hj.contMDiff hj.injective
    (fun x => (hj.bijective_mfderiv x).1) Manifold.ClosedBall.contMDiff_val hj.apply_ofBall

/-- The inverse of the inclusion on the closed ball, extended by the centre outside. -/
def inv (hj : IsUnitBall o j) (z : EuclideanSpace ℝ (Fin 4)) : W :=
  hj.ofBall (Manifold.ClosedBall.ofVec z)

theorem apply_inv (hj : IsUnitBall o j) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : j (hj.inv z) = z := by
  exact (hj.apply_ofBall _).trans (Manifold.ClosedBall.val_ofVec (mem_closedBall_zero_iff.1 hz))

@[simp]
theorem inv_apply (hj : IsUnitBall o j) (x : W) : hj.inv (j x) = x :=
  hj.injective (hj.apply_inv (hj.mem_closedBall x))

/-- The inverse of the inclusion is smooth on the closed ball, up to the sphere. -/
theorem contMDiffOn_inv (hj : IsUnitBall o j) :
    ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ hj.inv (closedBall 0 1) :=
  hj.contMDiff_ofBall.comp_contMDiffOn Manifold.ClosedBall.contMDiffOn_ofVec

theorem uniqueMDiffOn_closedBall :
    UniqueMDiffOn (𝓡 4) (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (uniqueDiffOn_convex (convex_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩).uniqueMDiffOn

/-- The inverse of the inclusion has the inverse differential. -/
theorem mfderiv_mfderivWithin_inv (hj : IsUnitBall o j) (x : W) (u : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) (𝓡 4) j x
      (mfderivWithin (𝓡 4) (𝓡∂ 4) hj.inv (closedBall 0 1) (j x) u) = u := by
  have hx : j x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := hj.mem_closedBall x
  have h1 : mfderivWithin (𝓡 4) (𝓡 4) (j ∘ hj.inv) (closedBall 0 1) (j x) =
      (mfderiv (𝓡∂ 4) (𝓡 4) j (hj.inv (j x))).comp
        (mfderivWithin (𝓡 4) (𝓡∂ 4) hj.inv (closedBall 0 1) (j x)) :=
    mfderiv_comp_mfderivWithin (j x) (hj.contMDiff.mdifferentiableAt (by simp))
      ((hj.contMDiffOn_inv (j x) hx).mdifferentiableWithinAt (by simp))
      (uniqueMDiffOn_closedBall _ hx)
  have h2 : mfderivWithin (𝓡 4) (𝓡 4) (j ∘ hj.inv) (closedBall 0 1) (j x) =
      mfderivWithin (𝓡 4) (𝓡 4) id (closedBall 0 1) (j x) :=
    mfderivWithin_congr (fun z hz => hj.apply_inv hz) (hj.apply_inv hx)
  rw [h2, mfderivWithin_id (uniqueMDiffOn_closedBall _ hx), hj.inv_apply] at h1
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L u) h1.symm

theorem injective_mfderivWithin_inv (hj : IsUnitBall o j) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Injective (mfderivWithin (𝓡 4) (𝓡∂ 4) hj.inv (closedBall 0 1) z) := by
  obtain ⟨x, rfl⟩ : z ∈ range j := hj.range_eq.symm ▸ hz
  exact LeftInverse.injective (g := mfderiv (𝓡∂ 4) (𝓡 4) j x) (hj.mfderiv_mfderivWithin_inv x)

/-- The boundary of the unit ball goes to the sphere. -/
theorem isBoundaryPoint_iff (hj : IsUnitBall o j) (x : W) :
    (𝓡∂ 4).IsBoundaryPoint x ↔ ‖j x‖ = 1 := by
  have hp : hj.ofBall (Manifold.ClosedBall.ofVec (j x)) = x := hj.inv_apply x
  have hv : (Manifold.ClosedBall.ofVec (j x)).val = j x :=
    Manifold.ClosedBall.val_ofVec (mem_closedBall_zero_iff.1 (hj.mem_closedBall x))
  -- the inclusion into the model and its inverse
  let k : W → Manifold.ClosedBall 4 := fun y =>
    Manifold.ClosedBall.mk (j y) (mem_closedBall_zero_iff.1 (hj.mem_closedBall y))
  have hk : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ k := Manifold.ClosedBall.contMDiff_mk hj.contMDiff _
  have hkl : hj.ofBall ∘ k = id := funext fun y => hj.injective (hj.apply_ofBall _)
  have hkr : k ∘ hj.ofBall = id := funext fun q => Manifold.ClosedBall.ext (hj.apply_ofBall q)
  have hsurj : ∀ y, Surjective (mfderiv (𝓡∂ 4) (𝓡∂ 4) k y) := fun y => by
    obtain ⟨q, rfl⟩ : ∃ q, hj.ofBall q = y := ⟨k y, congrFun hkl y⟩
    have h1 := mfderiv_comp q (hk.mdifferentiableAt (x := hj.ofBall q) (by simp))
      (hj.contMDiff_ofBall.mdifferentiableAt (by simp))
    rw [hkr, mfderiv_id] at h1
    intro v
    exact ⟨mfderiv (𝓡∂ 4) (𝓡∂ 4) hj.ofBall q v, congrArg (fun L :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v) h1.symm⟩
  have hsurj' : ∀ q, Surjective (mfderiv (𝓡∂ 4) (𝓡∂ 4) hj.ofBall q) := fun q => by
    obtain ⟨y, rfl⟩ : ∃ y, k y = q := ⟨hj.ofBall q, congrFun hkr q⟩
    have h1 := mfderiv_comp y (hj.contMDiff_ofBall.mdifferentiableAt (x := k y) (by simp))
      (hk.mdifferentiableAt (by simp))
    rw [hkl, mfderiv_id] at h1
    intro v
    exact ⟨mfderiv (𝓡∂ 4) (𝓡∂ 4) k y v, congrArg (fun L :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v) h1.symm⟩
  rw [← hv, ← Manifold.ClosedBall.isBoundaryPoint_iff,
    ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, not_iff_not]
  constructor
  · intro h
    have h' := (hk.mdifferentiableAt (x := x) (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hsurj x) h
    have he : k x = Manifold.ClosedBall.ofVec (j x) := Manifold.ClosedBall.ext hv.symm
    rwa [he] at h'
  · intro h
    have h' := (hj.contMDiff_ofBall.mdifferentiableAt
      (x := Manifold.ClosedBall.ofVec (j x)) (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hsurj' _) h
    rwa [hp] at h'

theorem isInteriorPoint_iff (hj : IsUnitBall o j) (x : W) :
    (𝓡∂ 4).IsInteriorPoint x ↔ ‖j x‖ < 1 := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hj.isBoundaryPoint_iff]
  exact ⟨fun h => lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hj.mem_closedBall x)) h,
    fun h => h.ne⟩

/-- At a boundary point, the vectors of the tangent cone of the chart have images with
non-positive radial component. -/
theorem inner_nonpos_of_mem_cone (hj : IsUnitBall o j) {x : W} (hx : ‖j x‖ = 1)
    {w : EuclideanSpace ℝ (Fin 4)}
    (hw : w ∈ posTangentConeAt (range (𝓡∂ 4)) (extChartAt (𝓡∂ 4) x x)) :
    inner ℝ (j x) (mfderiv (𝓡∂ 4) (𝓡 4) j x w : EuclideanSpace ℝ (Fin 4)) ≤ 0 := by
  set a := extChartAt (𝓡∂ 4) x x with hadef
  set g := fun u => inner ℝ (j x) (j ((extChartAt (𝓡∂ 4) x).symm u))
  have hd : HasFDerivWithinAt g ((innerSL ℝ (j x)).comp (mfderiv (𝓡∂ 4) (𝓡 4) j x))
      (range (𝓡∂ 4)) a := by
    have h1 := ((hj.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt.2
    exact (innerSL ℝ (j x)).hasFDerivAt.comp_hasFDerivWithinAt a h1
  have hmax : IsLocalMaxOn g (range (𝓡∂ 4)) a := by
    refine Filter.Eventually.of_forall fun u => ?_
    show g u ≤ g a
    simp only [g, hadef, (extChartAt (𝓡∂ 4) x).left_inv (mem_extChartAt_source x)]
    have h2 := real_inner_le_norm (j x) (j ((extChartAt (𝓡∂ 4) x).symm u))
    have h3 := mem_closedBall_zero_iff.1 (hj.mem_closedBall ((extChartAt (𝓡∂ 4) x).symm u))
    rw [real_inner_self_eq_norm_sq, hx]
    rw [hx] at h2
    linarith
  exact hmax.hasFDerivWithinAt_nonpos hd hw

/-- At a boundary point, a vector pointing into `W` has an image with negative radial
component. -/
theorem inner_neg_of_inward (hj : IsUnitBall o j) {x : W} (hx : ‖j x‖ = 1)
    {w : EuclideanSpace ℝ (Fin 4)}
    (hw : w ∈ interior (posTangentConeAt (range (𝓡∂ 4)) (extChartAt (𝓡∂ 4) x x))) :
    inner ℝ (j x) (mfderiv (𝓡∂ 4) (𝓡 4) j x w : EuclideanSpace ℝ (Fin 4)) < 0 := by
  obtain ⟨q, hq⟩ := (hj.bijective_mfderiv x).2 (j x)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior w hw
  set c : ℝ := ε / (2 * (‖@id (EuclideanSpace ℝ (Fin 4)) q‖ + 1))
  have hc : 0 < c := div_pos hε (by positivity)
  have hmem : w + c • @id (EuclideanSpace ℝ (Fin 4)) q ∈ Metric.ball w ε := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc c * ‖@id (EuclideanSpace ℝ (Fin 4)) q‖
        ≤ c * (‖@id (EuclideanSpace ℝ (Fin 4)) q‖ + 1) := by gcongr; linarith
      _ = ε / 2 := by simp only [c]; field_simp
      _ < ε := by linarith
  have h := hj.inner_nonpos_of_mem_cone hx (interior_subset (hball hmem))
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡∂ 4) (𝓡 4) j x
  change inner ℝ (j x) (L (w + c • @id (EuclideanSpace ℝ (Fin 4)) q)) ≤ 0 at h
  rw [map_add, map_smul, show L (@id (EuclideanSpace ℝ (Fin 4)) q) = j x from hq, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hx] at h
  change inner ℝ (j x) (L w) < 0
  linarith

/-- At a boundary point, a vector whose image has negative radial component points into `W`. -/
theorem inward_of_inner_neg (hj : IsUnitBall o j) {x : W} (hx : ‖j x‖ = 1)
    (w : TangentSpace (𝓡∂ 4) x)
    (hw : inner ℝ (j x) (mfderiv (𝓡∂ 4) (𝓡 4) j x w : EuclideanSpace ℝ (Fin 4)) < 0) :
    @id (EuclideanSpace ℝ (Fin 4)) w ∈ interior
      (posTangentConeAt (range (𝓡∂ 4)) (extChartAt (𝓡∂ 4) x x)) := by
  have ha : extChartAt (𝓡∂ 4) x x 0 = 0 := by
    have h := ModelWithCorners.isBoundaryPoint_iff.1 ((hj.isBoundaryPoint_iff x).2 hx)
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  have hcone : ∀ v : EuclideanSpace ℝ (Fin 4), 0 ≤ v 0 →
      v ∈ posTangentConeAt (range (𝓡∂ 4)) (extChartAt (𝓡∂ 4) x x) := by
    intro v hv
    refine mem_posTangentConeAt_of_segment_subset ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    refine (convex_halfSpace_ge (f := fun y : EuclideanSpace ℝ (Fin 4) => y 0)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).segment_subset ?_ ?_
    · exact ha.symm.le
    · show 0 ≤ (extChartAt (𝓡∂ 4) x x + v) 0
      simp only [PiLp.add_apply, ha, zero_add]
      exact hv
  have hpos : 0 < @id (EuclideanSpace ℝ (Fin 4)) w 0 := by
    by_contra h
    have hn : 0 ≤ (-@id (EuclideanSpace ℝ (Fin 4)) w) 0 := by
      simp only [PiLp.neg_apply]
      linarith
    have h2 := hj.inner_nonpos_of_mem_cone hx (hcone _ hn)
    let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (𝓡∂ 4) (𝓡 4) j x
    change inner ℝ (j x) (L (-@id (EuclideanSpace ℝ (Fin 4)) w)) ≤ 0 at h2
    rw [map_neg, inner_neg_right] at h2
    change inner ℝ (j x) (L (@id (EuclideanSpace ℝ (Fin 4)) w)) < 0 at hw
    linarith
  exact mem_interior.2 ⟨{v | 0 < v 0}, fun v hv => hcone v (le_of_lt hv),
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0), hpos⟩

end IsUnitBall

end Lasagna

end
