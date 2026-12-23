import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ThickSurface
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The tube about the boundary of a thick surface

The knot bounding a thickened surface of genus one has a tube in the thickening: the circle
coordinate runs clockwise round the puncture, the first disc coordinate is the radius less two and
the second is the height.

## Main definitions

* `Canon.CassonHeegaard.boundaryTube`

## Main results

* `Canon.CassonHeegaard.IsThickSurface.isOrientedTube_boundaryTube`
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.CassonHeegaard

open BorromeanTubes (squeeze)

/-- The coordinates, in the torus times a line, of the tube about the circle of radius two. -/
def tubePoint (z : Circle) (s : ℂ) : (Circle × Circle) × ℝ :=
  ((Circle.exp ((2 + s.re) * (z : ℂ).re), Circle.exp (-((2 + s.re) * (z : ℂ).im))), s.im)

/-- The tube about the boundary of a thick surface. -/
def boundaryTube {M : Type*} (e : (Circle × Circle) × ℝ → M) (p : Circle × ℂ) : M :=
  e (tubePoint p.1 (squeeze (1 / 2) p.2))

/-- Angles less than half a turn from zero are told apart by their points of the circle. -/
theorem eq_of_circleExp_eq {a b : ℝ} (ha : |a| < π) (hb : |b| < π)
    (h : Circle.exp a = Circle.exp b) : a = b := by
  rw [← Circle.arg_exp (abs_lt.1 ha).1 (abs_lt.1 ha).2.le, h,
    Circle.arg_exp (abs_lt.1 hb).1 (abs_lt.1 hb).2.le]

/-- A point with angles less than half a turn from zero is off the puncture outside radius one. -/
theorem mem_thickDomain_of_lt {a b h : ℝ} (ha : |a| < π) (hb : |b| < π) (hr : 1 < a ^ 2 + b ^ 2) :
    ((Circle.exp a, Circle.exp b), h) ∈ thickDomain := by
  rintro ⟨v, hv, e⟩
  rw [Prod.ext_iff] at e
  have hv1 : |v.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hv.out])
  have hv2 : |v.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hv.out])
  have h1 := eq_of_circleExp_eq (hv1.trans_lt (by linarith [Real.two_le_pi])) ha e.1
  have h2 := eq_of_circleExp_eq (hv2.trans_lt (by linarith [Real.two_le_pi])) hb e.2
  have h3 : v.1 ^ 2 + v.2 ^ 2 ≤ 1 := hv
  rw [h1, h2] at h3
  linarith

/-- A point of the disc of radius one half has real part in the range of the tube. -/
theorem abs_re_lt_one {s : ℂ} (hs : ‖s‖ < 1 / 2) : -1 < s.re ∧ s.re < 1 := by
  have := abs_le.1 (Complex.abs_re_le_norm s)
  constructor <;> linarith

theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  linarith

theorem abs_mul_coord_lt {r x : ℝ} (hr0 : 0 ≤ r) (hr : r < π) (hx : x ^ 2 ≤ 1) : |r * x| < π := by
  rw [abs_mul, abs_of_nonneg hr0]
  have : |x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  nlinarith [abs_nonneg x]

/-- At radii between one and three the tube is in the punctured torus times the line. -/
theorem tubePoint_mem {z : Circle} {s : ℂ} (hs : -1 < s.re ∧ s.re < 1) :
    tubePoint z s ∈ thickDomain := by
  have hx := hs
  have hz := re_sq_add_im_sq z
  refine mem_thickDomain_of_lt (abs_mul_coord_lt (by linarith) (by linarith [Real.pi_gt_three])
    (by nlinarith)) ?_ ?_
  · rw [abs_neg]
    exact abs_mul_coord_lt (by linarith) (by linarith [Real.pi_gt_three]) (by nlinarith)
  · rw [show ((2 + s.re) * (z : ℂ).re) ^ 2 + (-((2 + s.re) * (z : ℂ).im)) ^ 2 = (2 + s.re) ^ 2 by
      linear_combination (2 + s.re) ^ 2 * hz]
    nlinarith

/-- At radii below three the tube is injective. -/
theorem tubePoint_inj {z z' : Circle} {s s' : ℂ} (hs : -2 < s.re ∧ s.re < 1)
    (hs' : -2 < s'.re ∧ s'.re < 1)
    (h : tubePoint z s = tubePoint z' s') : z = z' ∧ s = s' := by
  simp only [tubePoint, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hx := hs
  have hx' := hs'
  have hz := re_sq_add_im_sq z
  have hz' := re_sq_add_im_sq z'
  have hπ := Real.pi_gt_three
  have e1 := eq_of_circleExp_eq (abs_mul_coord_lt (by linarith) (by linarith) (by nlinarith))
    (abs_mul_coord_lt (by linarith) (by linarith) (by nlinarith)) h1
  have b2 : |-((2 + s.re) * (z : ℂ).im)| < π :=
    (abs_neg _).trans_lt (abs_mul_coord_lt (by linarith) (by linarith) (by nlinarith))
  have b2' : |-((2 + s'.re) * (z' : ℂ).im)| < π :=
    (abs_neg _).trans_lt (abs_mul_coord_lt (by linarith) (by linarith) (by nlinarith))
  have e2 := eq_of_circleExp_eq b2 b2' h2
  have er : s.re = s'.re := by
    have : (2 + s.re) ^ 2 = (2 + s'.re) ^ 2 := by
      calc (2 + s.re) ^ 2 = ((2 + s.re) * (z : ℂ).re) ^ 2 + ((2 + s.re) * (z : ℂ).im) ^ 2 := by
            linear_combination -(2 + s.re) ^ 2 * hz
        _ = ((2 + s'.re) * (z' : ℂ).re) ^ 2 + ((2 + s'.re) * (z' : ℂ).im) ^ 2 := by
            rw [e1, neg_injective e2]
        _ = (2 + s'.re) ^ 2 := by linear_combination (2 + s'.re) ^ 2 * hz'
    nlinarith
  rw [er] at e1 e2
  have h0 : 2 + s'.re ≠ 0 := by linarith
  exact ⟨Circle.coe_injective (Complex.ext (mul_left_cancel₀ h0 e1)
    (mul_left_cancel₀ h0 (neg_injective e2))), Complex.ext er h3⟩

/-- The tube in the coordinates of the solid torus, read in the angles. -/
private def polarMap (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + v 1) * Real.cos (v 0), -((2 + v 1) * Real.sin (v 0)), v 2]

private theorem thickCoord_polarMap (v : EuclideanSpace ℝ (Fin 3)) :
    thickCoord (polarMap v) = tubePoint (Circle.exp (v 0)) ⟨v 1, v 2⟩ := by
  simp [thickCoord, polarMap, tubePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

private theorem contDiff_polarMap : ContDiff ℝ ∞ polarMap := by
  have h := fun i => UnknotTube.contDiff_coord i
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [polarMap] using (contDiff_const.add (h 1)).mul (Real.contDiff_cos.comp (h 0))
  · simpa [polarMap] using ((contDiff_const.add (h 1)).mul (Real.contDiff_sin.comp (h 0))).neg
  · simpa [polarMap] using h 2

private theorem det_fderiv_polarMap (v : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det (fderiv ℝ polarMap v).toLinearMap = 2 + v 1 := by
  have hp := fun i => (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin 3)).hasFDerivAt (x := v)
  have hd := (contDiff_polarMap.differentiable (by simp) v).hasFDerivAt
  have h0 : ∀ x, fderiv ℝ polarMap v x 0 =
      x 1 * Real.cos (v 0) - (2 + v 1) * Real.sin (v 0) * x 0 := fun x => by
    have a := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp v hd)
    have b := ((hp 1).const_add 2).mul ((hp 0).cos)
    rw [show fderiv ℝ polarMap v x 0 = ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
      (fderiv ℝ polarMap v)) x from rfl, a.unique (b.congr_of_eventuallyEq
        (.of_forall fun w => by simp [polarMap]))]
    simp
    ring
  have h1 : ∀ x, fderiv ℝ polarMap v x 1 =
      -(x 1 * Real.sin (v 0) + (2 + v 1) * Real.cos (v 0) * x 0) := fun x => by
    have a := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp v hd)
    have b := (((hp 1).const_add 2).mul ((hp 0).sin)).neg
    rw [show fderiv ℝ polarMap v x 1 = ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp
      (fderiv ℝ polarMap v)) x from rfl, a.unique (b.congr_of_eventuallyEq
        (.of_forall fun w => by simp [polarMap]))]
    simp
    ring
  have h2 : ∀ x, fderiv ℝ polarMap v x 2 = x 2 := fun x => by
    have a := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp v hd)
    rw [show fderiv ℝ polarMap v x 2 = ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
      (fderiv ℝ polarMap v)) x from rfl, a.unique ((hp 2).congr_of_eventuallyEq
        (.of_forall fun w => by simp [polarMap]))]
    simp
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, h0, h1, h2]
  linear_combination (2 + v 1) * Real.sin_sq_add_cos_sq (v 0)

private theorem bijective_fderiv_polarMap {v : EuclideanSpace ℝ (Fin 3)} (h : 0 < 2 + v 1) :
    Bijective (fderiv ℝ polarMap v) :=
  (LinearMap.equivOfDetNeZero _
    (by rw [det_fderiv_polarMap]; exact h.ne' : LinearMap.det (fderiv ℝ polarMap v).toLinearMap ≠ 0)
    ).bijective

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M}
  {e : (Circle × Circle) × ℝ → M}

theorem contMDiff_thickCoord :
    ContMDiff (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ thickCoord := by
  have h := fun i => (UnknotTube.contDiff_coord i).contMDiff
  exact ((contMDiff_circleExp.comp (h 0)).prodMk (contMDiff_circleExp.comp (h 1))).prodMk (h 2)

/-- A thick surface read in angle coordinates is a positive local diffeomorphism. -/
theorem IsThickSurface.isLocalDiffeomorphAt_comp_thickCoord (he : IsThickSurface o K e)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : thickCoord v ∈ thickDomain) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e ∘ thickCoord) v ∧
      PreservesOrientationAt (standardOrientation 3) o (e ∘ thickCoord) v := by
  have hpos : ∀ w, thickCoord w ∈ thickDomain →
      PreservesOrientationAt (standardOrientation 3) o (e ∘ thickCoord) w := fun w hw =>
    let ⟨_, h⟩ := he.orientation w hw
    preservesOrientationAt_of_isPositiveFrame_single h
  refine ⟨?_, hpos v hv⟩
  have hc : IsClosed puncture := by
    refine (IsCompact.image ?_ (by fun_prop)).isClosed
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun w hw => ?_)
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hw.out]))
      (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hw.out]))
  set U := thickCoord ⁻¹' thickDomain ∩ Metric.ball v π
  refine isLocalDiffeomorphAt_of_injOn (U := U)
    ((((hc.preimage continuous_fst).isOpen_compl).preimage
      contMDiff_thickCoord.continuous).inter Metric.isOpen_ball)
    (he.contMDiffOn.comp contMDiff_thickCoord.contMDiffOn inter_subset_left) ?_
    (fun w hw => PreservesOrientation.bijective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) (hpos w hw.1))
    ⟨hv, Metric.mem_ball_self Real.pi_pos⟩
  intro a ha b hb hab
  have hd : ∀ i : Fin 3, |a i - b i| < 2 * π := fun i => by
    have h1 := (PiLp.norm_apply_le (a - b) i).trans_lt
      ((dist_eq_norm a b).symm.trans_lt ((dist_triangle_right a b v).trans_lt
        (add_lt_add ha.2.out hb.2.out)))
    simpa [two_mul] using h1
  have hinj : ∀ {x y : ℝ}, |x - y| < 2 * π → Circle.exp x = Circle.exp y → x = y := by
    intro x y hxy h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hxy
    have : |(m : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    simp [hm, this]
  obtain ⟨h01, h2⟩ := Prod.ext_iff.1 (he.injOn ha.1 hb.1 hab)
  obtain ⟨h0, h1⟩ := Prod.ext_iff.1 h01
  refine PiLp.ext fun i => ?_
  fin_cases i
  exacts [hinj (hd 0) h0, hinj (hd 1) h1, h2]

/-- In coordinates the tube of radii between one and three is a positive local diffeomorphism. -/
theorem IsThickSurface.isLocalDiffeomorphAt_comp_tubePoint (he : IsThickSurface o K e)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : -1 < v 1 ∧ v 1 < 1) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        ((fun q : Circle × ℂ => e (tubePoint q.1 q.2)) ∘ solidTorusCoord) v ∧
      PreservesOrientationAt (standardOrientation 3) o
        ((fun q : Circle × ℂ => e (tubePoint q.1 q.2)) ∘ solidTorusCoord) v := by
  have hdom : thickCoord (polarMap v) ∈ thickDomain := by
    rw [thickCoord_polarMap]
    exact tubePoint_mem hv
  have hfun : (fun q : Circle × ℂ => e (tubePoint q.1 q.2)) ∘ solidTorusCoord =
      (e ∘ thickCoord) ∘ polarMap := funext fun w => by
    simp only [comp_apply, thickCoord_polarMap, solidTorusCoord]
  have hP : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ polarMap v := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      contDiff_polarMap.contMDiff.contMDiffOn (mem_univ _) ?_
    rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_polarMap (by linarith)
  rw [hfun]
  refine ⟨hP.comp _ _ (he.isLocalDiffeomorphAt_comp_thickCoord hdom).1,
    (he.isLocalDiffeomorphAt_comp_thickCoord hdom).2.comp (f := polarMap) ?_
      ((he.isLocalDiffeomorphAt_comp_thickCoord hdom).1.mdifferentiableAt (by simp))
      (hP.mdifferentiableAt (by simp))⟩
  rw [GraphSplitting.preservesOrientationAt_iff_det_pos, det_fderiv_polarMap]
  linarith

/-- **The tube about the boundary of a thick surface.** -/
theorem IsThickSurface.isOrientedTube_boundaryTube (he : IsThickSurface o K e) :
    IsOrientedTube o K (boundaryTube e) := by
  set W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    BorromeanTubes.squeezeCoord (1 / 2)
  have hW : ∀ v, Circle.exp (W v 0) = (solidTorusCoord v).1 ∧
      (⟨W v 1, W v 2⟩ : ℂ) = squeeze (1 / 2) (solidTorusCoord v).2 := fun v => by
    refine ⟨by simp [W, BorromeanTubes.squeezeCoord, solidTorusCoord], ?_⟩
    simp only [W, BorromeanTubes.squeezeCoord, squeeze, solidTorusCoord,
      OpenPartialHomeomorph.univUnitBall_apply]
    apply Complex.ext <;>
      simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq] <;> simp [sq]
  have hcomp : boundaryTube e ∘ solidTorusCoord = (e ∘ thickCoord) ∘ (polarMap ∘ W) :=
    funext fun v => by
      simp only [comp_apply, thickCoord_polarMap, hW, boundaryTube]
  have hnorm : ∀ w : ℂ, ‖squeeze (1 / 2) w‖ < 1 / 2 :=
    BorromeanTubes.norm_squeeze_lt (by norm_num)
  have hdom : ∀ v, thickCoord (polarMap (W v)) ∈ thickDomain := fun v => by
    rw [thickCoord_polarMap, (hW v).1, (hW v).2]
    exact tubePoint_mem (abs_re_lt_one (hnorm _))
  have hre : ∀ v, 0 < 2 + W v 1 := fun v => by
    have h := abs_re_lt_one (hnorm (solidTorusCoord v).2)
    rw [← (hW v).2] at h
    linarith [h.1]
  -- the tube is a local diffeomorphism
  have hTd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (boundaryTube e) := fun p => by
    obtain ⟨z, w⟩ := p
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    set u : EuclideanSpace ℝ (Fin 3) := !₂[θ, (squeeze (1 / 2) w).re, (squeeze (1 / 2) w).im]
    have hu : solidTorusCoord u = (Circle.exp θ, squeeze (1 / 2) w) :=
      Prod.ext (by simp [solidTorusCoord, u]) (Complex.ext (by simp [solidTorusCoord, u])
        (by simp [solidTorusCoord, u]))
    have hc := TubeGluing.isLocalDiffeomorph_solidTorusCoord u
    have hu' : hc.localInverse (solidTorusCoord u) = u :=
      hc.localInverse_left_inv hc.localInverse_mem_target
    have hlu := (he.isLocalDiffeomorphAt_comp_tubePoint (v := u)
      (by simpa [u] using abs_re_lt_one (hnorm w))).1
    have h0 : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        (fun q : Circle × ℂ => e (tubePoint q.1 q.2)) (solidTorusCoord u) := by
      refine (hc.localInverse_isLocalDiffeomorphAt.comp _ _ (hu'.symm ▸ hlu))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [hc.localInverse_eventuallyEq_right] with q hq
      exact (congrArg (fun q : Circle × ℂ => e (tubePoint q.1 q.2)) hq).symm
    rw [hu] at h0
    exact (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph (Circle.exp θ)).prodMap
      (BorromeanTubes.isLocalDiffeomorph_squeeze (δ := 1 / 2) (by norm_num) w)).comp _ _ h0
  have hinj : Injective (boundaryTube e) := fun p q h => by
    obtain ⟨h1, h2⟩ :=
      tubePoint_inj (z := p.1) (z' := q.1) ⟨by linarith [(abs_re_lt_one (hnorm p.2)).1],
        (abs_re_lt_one (hnorm p.2)).2⟩
      ⟨by linarith [(abs_re_lt_one (hnorm q.2)).1], (abs_re_lt_one (hnorm q.2)).2⟩
      (he.injOn (tubePoint_mem (abs_re_lt_one (hnorm _)))
        (tubePoint_mem (abs_re_lt_one (hnorm _))) h)
    exact Prod.ext h1 (BorromeanTubes.injective_squeeze (by norm_num) h2)
  refine IsOrientedTube.of_preservesOrientationAt
    (hTd.isLocalHomeomorph.isOpenEmbedding_of_injective hinj) hTd ?_ fun v => ?_
  · rw [← he.image_boundary, surfaceBoundary, ← range_comp]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨-t, by simp [boundaryTube, tubePoint, BorromeanTubes.squeeze_zero, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨Circle.exp (-t), ?_⟩
      simp only [boundaryTube, tubePoint, BorromeanTubes.squeeze_zero, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
        comp_apply]
      simp
  have hcs : ∀ y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (boundaryTube e ∘ solidTorusCoord) y :=
    fun y => (TubeGluing.isLocalDiffeomorph_solidTorusCoord y).comp _ _ (hTd _)
  refine PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
    (fun y _ => (hcs y).contMDiffAt.of_le (by simp))
    (fun y _ => bijective_differential (hcs y) (by simp))
    (mem_univ (0 : EuclideanSpace ℝ (Fin 3))) ?_ (mem_univ v)
  have hWs := BorromeanTubes.contDiff_squeezeCoord (1 / 2)
  rw [hcomp]
  refine (he.isLocalDiffeomorphAt_comp_thickCoord (hdom 0)).2.comp (f := polarMap ∘ W) ?_
    ((he.isLocalDiffeomorphAt_comp_thickCoord (hdom 0)).1.mdifferentiableAt (by simp))
    ((contDiff_polarMap.comp hWs).contMDiff.mdifferentiableAt (by simp))
  rw [GraphSplitting.preservesOrientationAt_iff_det_pos, fderiv_comp _
    (contDiff_polarMap.differentiable (by simp) _) (hWs.differentiable (by simp) _),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_fderiv_polarMap,
    (BorromeanTubes.hasFDerivAt_squeezeCoord (1 / 2)).fderiv, BorromeanTubes.det_diagonal]
  exact mul_pos (hre 0) (by norm_num)

end Canon.CassonHeegaard

end
