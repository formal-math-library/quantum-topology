/-
A four-chain that crosses its Lagrangian, and the same chain pushed off the Lagrangian.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.SphereSign
import Canon.Lemmas.FurtherProofs.SkeinCount.ChainCycle
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatChain
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatCurves
import Canon.Lemmas.SkeinCount.CrossingModel
import Canon.Lemmas.SkeinCount.FlatChain

/-!
# A four-chain that crosses its Lagrangian

Besides the flat four-chain of `ℝ³` let a chain of `ℂ³` contain the four-space
`{x₁ = y₂, x₂ = y₁}`.  It meets `ℝ³` in the third axis, which bounds the half-plane
`σ = {x₁ ≤ 0, x₂ = 0}`.  For a curve with boundary on `ℝ³` one adds its intersections with the chain
and those of its boundary with `σ`.

Pushed to infinity along `σ` the four-space misses `ℝ³`.  For the half-planes `z ↦ (t, z, 0)`, whose
boundary passes through the third axis at `t = 0`, the linking number with the pushed chain is this
sum.

## Main definitions

* `Supplements.PushedCrossing.pushed`: the pushed four-space.
* `Supplements.PushedCrossing.chain`: the flat four-chain with the pushed four-space.

## Main results

* `Supplements.PushedCrossing.isTransverse_half`: the half-planes are transverse to the chain.
* `Supplements.PushedCrossing.linkingNumber_half`: their linking numbers.
* `Supplements.PushedCrossing.linkingNumber_eq_add`: these are sums of two intersection numbers.
-/

open Module Polynomial Set SkeinsOnBranes SkeinsOnBranes.Flat
open SkeinCount (almostComplexOrientation flatChain onAxis planeEquiv planeEquiv_apply polyCurve
  toComplex_onAxis)
open SkeinCount.BorderedRiemannSurface (orientation)
open SkeinCount.Flat (Part partOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.PushedCrossing

/-- The square of the distance from `ℝ³`. -/
def sqDist (z : Fin 3 → ℂ) : ℝ := ∑ k, (z k).im ^ 2

/-- The point `z` moved along the first axis, by the inverse square of its distance from `ℝ³`. -/
def push (z : Fin 3 → ℂ) : Fin 3 → ℂ := ![z 0 - ((sqDist z)⁻¹ : ℝ), z 1, z 2]

/-- The points off `ℝ³` have a positive distance from it. -/
theorem sqDist_pos {z : Fin 3 → ℂ} : 0 < sqDist z ↔ z ∉ range real := by
  rw [mem_range_real, not_forall, sqDist]
  constructor
  · intro h
    by_contra! h'
    simp [h'] at h
  · rintro ⟨k, hk⟩
    exact (sq_pos_of_ne_zero hk).trans_le (Finset.single_le_sum (f := fun k => (z k).im ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k))

/-- The distance from `ℝ³` is continuous. -/
theorem continuous_sqDist : Continuous sqDist :=
  continuous_finsetSum _ fun k _ => (Complex.continuous_im.comp (continuous_apply k)).pow 2

/-- The push moves points parallel to `ℝ³`. -/
theorem im_push (z : Fin 3 → ℂ) (k : Fin 3) : (push z k).im = (z k).im := by
  fin_cases k
  exacts [(Complex.sub_im _ _).trans (by rw [Complex.ofReal_im, sub_zero]; rfl), rfl, rfl]

/-- The push is smooth off `ℝ³`. -/
theorem contDiffAt_push {z : Fin 3 → ℂ} (hz : z ∉ range real) : ContDiffAt ℝ ∞ push z := by
  have h : ContDiff ℝ ∞ sqDist := ContDiff.sum fun k _ =>
    (Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ k)).pow 2
  have h1 := h.contDiffAt.inv (x := z) (sqDist_pos.2 hz).ne'
  have h2 (k : Fin 3) : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℂ => z k) z :=
    (contDiff_apply ℝ ℂ k).contDiffAt
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  exacts [(h2 0).sub (Complex.ofRealCLM.contDiff.contDiffAt.comp z h1), h2 1, h2 2]

/-- The derivative of the push over the plane `y₁ = y₃ = 0`. -/
theorem hasFDerivAt_push {z : Fin 3 → ℂ} {η : ℝ} (hη : η ≠ 0) (h0 : (z 0).im = 0)
    (h1 : (z 1).im = η) (h2 : (z 2).im = 0) : ∃ D : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ),
      HasFDerivAt push D z ∧ ∀ w, D w = ![w 0 + (2 * (η ^ 3)⁻¹ * (w 1).im : ℝ), w 1, w 2] := by
  let p (k : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj k
  have hp (k : Fin 3) : HasFDerivAt (fun w : Fin 3 → ℂ => w k) (p k) z := (p k).hasFDerivAt
  let S : (Fin 3 → ℂ) →L[ℝ] ℝ := ∑ k, (2 * (z k).im) • Complex.imCLM.comp (p k)
  have hs : HasFDerivAt sqDist S z := HasFDerivAt.fun_sum fun k _ => by
    simpa using (Complex.imCLM.hasFDerivAt.comp z (hp k)).pow 2
  have hN : sqDist z = η ^ 2 := by simp [sqDist, Fin.sum_univ_three, h0, h1, h2]
  have hi := (hasDerivAt_inv (hN.trans_ne (pow_ne_zero 2 hη))).comp_hasFDerivAt z hs
  refine ⟨ContinuousLinearMap.pi
    ![p 0 - Complex.ofRealCLM.comp (-(sqDist z ^ 2)⁻¹ • S), p 1, p 2],
    hasFDerivAt_pi.2 fun k => ?_, fun w => ?_⟩
  · fin_cases k
    exacts [(hp 0).sub (Complex.ofRealCLM.hasFDerivAt.comp z hi), hp 1, hp 2]
  · funext k
    fin_cases k
    · simp [p, S, hN, Fin.sum_univ_three, h0, h1, h2]
      field_simp
    all_goals rfl

/-- The four-space without its points in `ℝ³`. -/
def offReal : TopologicalSpace.Opens Part :=
  ⟨{v | crossing v ∉ range real}, (real.toLinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 real_injective)).isClosed_range.isOpen_compl.preimage
      contMDiff_crossing.continuous⟩

/-- The four-space, pushed off `ℝ³`. -/
def pushed (v : offReal) : Fin 3 → ℂ := push (crossing v.1)

/-- The four-space has no boundary. -/
theorem boundary_offReal : (𝓡∂ 4).boundary offReal = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have h : extChartAt (𝓡∂ 4) p p ∈ frontier (range (𝓡∂ 4)) := hp
  rw [show extChartAt (𝓡∂ 4) p p = p.1.1.val from rfl,
    frontier_range_modelWithCornersEuclideanHalfSpace] at h
  exact (show 0 < p.1.1.val 0 from p.1.2).ne h

/-- The pushed four-space is smooth. -/
theorem contMDiff_pushed : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ pushed := fun v =>
  (contDiffAt_push v.2).contMDiffAt.comp v
    (contMDiff_crossing.comp (contMDiff_subtype_val (U := offReal)) v)

/-- The pushed four-space misses `ℝ³`. -/
theorem pushed_notMem (v : offReal) : pushed v ∉ range real := by
  rw [mem_range_real]
  simp only [pushed, im_push]
  exact mt mem_range_real.2 v.2

/-- The pushed four-space is closed. -/
theorem isProperMap_pushed : IsProperMap pushed := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨contMDiff_pushed.continuous, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have h1 := isProperMap_crossing.isCompact_preimage ((isCompact_closedBall 0 R).inter_right
    (isClosed_le continuous_const (continuous_const.mul continuous_sqDist) :
      IsClosed {z | 1 ≤ 2 * R * sqDist z}))
  refine (Topology.IsInducing.subtypeVal.isCompact_preimage' h1 fun v hv => ?_).of_isClosed_subset
    (hK.isClosed.preimage contMDiff_pushed.continuous) fun v hv => ?_
  · refine ⟨⟨v, sqDist_pos.1 (lt_of_le_of_ne ?_ fun h => ?_)⟩, rfl⟩
    · exact Finset.sum_nonneg fun k _ => sq_nonneg _
    · have h2 : 1 ≤ 2 * R * sqDist (crossing v) := hv.2
      rw [← h, mul_zero] at h2
      exact h2.not_gt one_pos
  · have h2 (k : Fin 3) : ‖pushed v k‖ ≤ R := (norm_le_pi_norm _ k).trans (hR _ hv)
    have h3 : ‖crossing v.1 0‖ = ‖crossing v.1 1‖ := by
      rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
      exact congrArg _ (add_comm _ _)
    have h4 : ‖crossing v.1 0‖ ≤ R := h3.trans_le (h2 1)
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h2 0))]
      intro k
      fin_cases k
      exacts [h4, h2 1, h2 2]
    · have h5 : (sqDist (crossing v.1))⁻¹ ≤ 2 * R := by
        have h6 := (Complex.re_le_norm _).trans h4
        have h7 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (h2 0))
        have h8 : (pushed v 0).re = (crossing v.1 0).re - (sqDist (crossing v.1))⁻¹ := rfl
        linarith
      exact (inv_le_iff_one_le_mul₀ (sqDist_pos.2 v.2)).1 h5

/-- **The pushed chain**: the flat four-chain of `ℝ³` together with the pushed four-space. -/
def chain : SkeinCount.FourChain complexStructure real (.euclidean 3) fun _ => field :=
  flatChain.addCycle boundary_offReal (partOrientation.restrictOpens offReal) contMDiff_pushed
    isProperMap_pushed pushed_notMem

/-- The half-plane `z ↦ (t, z, 0)`. -/
def half (t : ℝ) : Fin 3 → ℝ[X] := ![C t, X, 0]

/-- The points of the half-plane. -/
theorem polyCurve_half (t : ℝ) (p : EuclideanHalfSpace 2) :
    polyCurve (half t) p = ![(t : ℂ), EuclideanHalfSpace.toComplex p, 0] := by
  funext k
  fin_cases k <;> simp [polyCurve, half]

/-- The tangent vectors of a half-plane, followed by those of the four-space, are a positive frame,
also after a stretch. -/
theorem exists_bijective_orientation
    {T : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (Fin 3 → ℂ)} {a b : ℝ}
    (ha : 0 < a) (hT : ∀ u ν, T (u, ν) =
      ![⟨a * ν 0, ν 1⟩, planeEquiv u + ⟨ν 1, b * ν 0⟩, ⟨ν 2, ν 3⟩]) :
    ∃ hb : Function.Bijective T, Orientation.reindex ℝ (Fin 3 → ℂ)
      (finCongr (LinearEquiv.ofBijective T hb).finrank_eq) (Orientation.map _
        (LinearEquiv.ofBijective T hb)
          (Orientation.prod Disc.boundaryFrame.orientation frameFour.orientation)) =
      frame.orientation := by
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, ν⟩ h
    rw [hT] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Complex.ext_iff, planeEquiv_apply, ha.ne'] at h0 h1 h2
    refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;> simp_all
  have hb : Function.Bijective T := ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Disc.finrank_joint, finrank_complex_three])).1 hi⟩
  refine ⟨hb, ?_⟩
  rw [Orientation.prod_basis_orientation, ← Basis.orientation_map, ← Basis.orientation_reindex,
    eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
    ← Matrix.det_reindex_self (finCongr finrank_complex_three)]
  have h : Matrix.reindex (finCongr finrank_complex_three) (finCongr finrank_complex_three)
      (frame.toMatrix ((Disc.jointFrame.map (LinearEquiv.ofBijective T hb)).reindex
        (finCongr (LinearEquiv.ofBijective T hb).finrank_eq))) =
      !![0, 0, a, 0, 0, 0; 0, 0, 0, 1, 0, 0; 1, 0, 0, 1, 0, 0; 0, 1, b, 0, 0, 0;
        0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1] := by
    ext i j
    have hj : (finCongr (LinearEquiv.ofBijective T hb).finrank_eq).symm
        ((finCongr finrank_complex_three).symm j) = j.cast Disc.finrank_joint.symm := Fin.ext rfl
    have ha : (Disc.jointFrame.map (LinearEquiv.ofBijective T hb)).reindex
          (finCongr (LinearEquiv.ofBijective T hb).finrank_eq)
          ((finCongr finrank_complex_three).symm j) =
        T (Disc.jointFrame (j.cast Disc.finrank_joint.symm)) := by
      rw [Basis.reindex_apply, hj, Basis.map_apply]
      rfl
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply, ha,
      Disc.jointFrame_apply, Disc.frame_repr]
    fin_cases i <;> fin_cases j <;> simp [hT, planeEquiv_apply]
  rw [show (Disc.boundaryFrame.prod frameFour).reindex (Orientation.finSumFinrankEquiv ℝ _ _) =
    Disc.jointFrame from rfl, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, ha]

/-- A half-plane meets the four-space with the sign `1`, also after a stretch. -/
theorem intersectionSign_half {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 4) P] [IsManifold (𝓡∂ 4) ∞ P]
    {o : Manifold.Orientation (𝓡∂ 4) P} {g : P → Fin 3 → ℂ} {t : ℝ} {p : EuclideanHalfSpace 2}
    {q : P} (h : polyCurve (half t) p = g q)
    (ho : (show Orientation ℝ (EuclideanSpace ℝ (Fin 4)) _ from o.toFun q) =
      (Manifold.Orientation.euclidean 4).toFun 0) {a b : ℝ} (ha : 0 < a)
    (hg : ∀ ν : EuclideanSpace ℝ (Fin 4),
      (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) g q ν) =
        ![⟨a * ν 0, ν 1⟩, ⟨ν 1, b * ν 0⟩, ⟨ν 2, ν 3⟩]) :
    Manifold.intersectionSign (orientation (EuclideanHalfSpace 2)) o
      (almostComplexOrientation isAlmostComplexStructure) (polyCurve (half t)) g p q = 1 := by
  obtain ⟨hb, h1⟩ := exists_bijective_orientation (b := b) ha
    (T := Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (polyCurve (half t)) g p q) fun u ν => by
      rw [Manifold.sumDeriv_apply, hg, SkeinCount.mfderiv_polyCurve]
      funext k
      fin_cases k <;> simp [half]
  rw [show frameFour.orientation = (Manifold.Orientation.euclidean 4).toFun 0 from
    Basis.orientation_reindex _ _, ← ho,
    ← SkeinCount.almostComplexOrientation_flat (polyCurve (half t) p)] at h1
  rw [Manifold.intersectionSign, dif_pos ⟨h, hb⟩]
  exact if_pos h1

/-- The derivative of the four-space. -/
theorem mfderiv_crossing (v : Part) (ν : EuclideanSpace ℝ (Fin 4)) :
    (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) crossing v ν) =
      ![⟨(v.1.val 0)⁻¹ * ν 0, ν 1⟩, ⟨ν 1, (v.1.val 0)⁻¹ * ν 0⟩, ⟨ν 2, ν 3⟩] := by
  obtain ⟨D, hD, hν⟩ := hasFDerivAt_crossingFun (show 0 < v.1.val 0 from v.2) ν
  have h2 := ((𝓡∂ 4).hasMFDerivAt (x := v.1)).comp v
    ((contMDiff_subtype_val (I := 𝓡∂ 4) (n := ∞) (U := Part)).mdifferentiable (by simp)
      v).hasMFDerivAt
  rw [Manifold.mfderiv_opens_subtype_val] at h2
  exact (DFunLike.congr_fun ((HasFDerivAt.hasMFDerivAt hD).comp v h2).mfderiv ν).trans hν

/-- The point `(η, i η, 0)` of the four-space. -/
def point (η : ℝ) : Part :=
  ⟨⟨EuclideanSpace.single 0 (Real.exp η), by simp [(Real.exp_pos η).le]⟩,
    by simp [SkeinCount.Flat.Part, Real.exp_pos]⟩

/-- The coordinates of this point. -/
theorem crossing_point (η : ℝ) : crossing (point η) = ![(η : ℂ), η * Complex.I, 0] := by
  funext k
  fin_cases k <;> apply Complex.ext <;> simp [point, crossing, crossingFun]

/-- The points of the four-space whose first coordinate is real and whose last one is zero. -/
theorem eq_point {v : Part} (h0 : (crossing v 0).im = 0) (h2 : crossing v 2 = 0) :
    v = point (crossing v 0).re := by
  have h0' : v.1.val 1 = 0 := h0
  have h2' : v.1.val 2 = 0 ∧ v.1.val 3 = 0 := Complex.ext_iff.1 h2
  refine Subtype.ext (Subtype.ext (PiLp.ext fun k => ?_))
  fin_cases k
  · exact (Real.exp_log (show 0 < v.1.val 0 from v.2)).symm.trans (by simp [point]; rfl)
  all_goals simp [point, h0', h2']

/-- A half-plane meets the four-space only in `(t, i t, 0)`, for `t ≥ 0`. -/
theorem eq_point_of_polyCurve_half_eq {t : ℝ} {p : EuclideanHalfSpace 2} {v : Part}
    (h : polyCurve (half t) p = crossing v) :
    v = point t ∧ EuclideanHalfSpace.toComplex p = t * Complex.I := by
  rw [polyCurve_half] at h
  have h0 : (t : ℂ) = crossing v 0 := congrFun h 0
  have hv : v = point t := by
    have h3 := eq_point (v := v) (by rw [← h0, Complex.ofReal_im]) (congrFun h 2).symm
    rwa [← h0, Complex.ofReal_re] at h3
  exact ⟨hv, (congrFun h 1).trans (by rw [hv, crossing_point]; rfl)⟩

/-- The half-plane meets the four-space once for `t > 0`, and not at all for `t < 0`. -/
theorem intersectionNumber_crossing {t : ℝ} (ht : t ≠ 0) :
    Manifold.intersectionNumber (orientation (EuclideanHalfSpace 2)) partOrientation
      (almostComplexOrientation isAlmostComplexStructure) (polyCurve (half t)) crossing =
        if 0 < t then 1 else 0 := by
  split_ifs with h0
  · have h1 : polyCurve (half t) (onAxis t h0.le) = crossing (point t) := by
      rw [polyCurve_half, crossing_point, toComplex_onAxis]
    rw [Manifold.intersectionNumber_eq_single _ _ _ (onAxis t h0.le) (point t) fun p v h =>
      ⟨EuclideanHalfSpace.toComplex_injective ((eq_point_of_polyCurve_half_eq h).2.trans
        (toComplex_onAxis t h0.le).symm), (eq_point_of_polyCurve_half_eq h).1⟩]
    exact intersectionSign_half h1 rfl (inv_pos.2 (point t).2) (mfderiv_crossing _)
  · refine Manifold.intersectionNumber_eq_zero_of_forall_ne _ _ _ fun p v h => h0 ?_
    have h1 := congrArg Complex.im (eq_point_of_polyCurve_half_eq h).2
    simp at h1
    exact lt_of_le_of_ne (h1 ▸ p.2) ht.symm

/-- The equation `η - η⁻² = t` has one positive solution. -/
theorem existsUnique_root (t : ℝ) : ∃! η : ℝ, 0 < η ∧ η - (η ^ 2)⁻¹ = t := by
  have h : (0 : ℝ) ∈ Icc ((0 : ℝ) ^ 3 - t * 0 ^ 2 - 1)
      ((|t| + 1) ^ 3 - t * (|t| + 1) ^ 2 - 1) := by
    refine ⟨by norm_num, ?_⟩
    nlinarith [le_abs_self t, abs_nonneg t, mul_nonneg (sub_nonneg.2 (le_abs_self t))
      (sq_nonneg (|t| + 1)), sq_nonneg |t|]
  obtain ⟨η, ⟨h0, -⟩, h1⟩ := intermediate_value_Icc (f := fun x : ℝ => x ^ 3 - t * x ^ 2 - 1)
    (by positivity : (0 : ℝ) ≤ |t| + 1) (by fun_prop) h
  have h2 : 0 < η := lt_of_le_of_ne h0 fun h => by simp [← h] at h1
  have h3 : η - (η ^ 2)⁻¹ = t := by
    have h3 : η ^ 3 - t * η ^ 2 - 1 = 0 := h1
    field_simp
    linarith
  have h4 : StrictMonoOn (fun x : ℝ => x - (x ^ 2)⁻¹) (Ioi 0) := fun a ha b _ hab => sub_lt_sub hab
    (inv_strictAnti₀ (pow_pos ha 2) (pow_lt_pow_left₀ hab (le_of_lt ha) two_ne_zero))
  exact ⟨η, ⟨h2, h3⟩, fun x hx => h4.injOn hx.1 h2 (hx.2.trans h3.symm)⟩

/-- Every half-plane meets the pushed four-space in one point, with the sign `1`. -/
theorem exists_meets_pushed (t : ℝ) : ∃ (p₀ : EuclideanHalfSpace 2) (v₀ : offReal),
    (∀ p v, polyCurve (half t) p = pushed v → p = p₀ ∧ v = v₀) ∧
      Manifold.intersectionSign (orientation (EuclideanHalfSpace 2))
        (partOrientation.restrictOpens offReal) (almostComplexOrientation isAlmostComplexStructure)
          (polyCurve (half t)) pushed p₀ v₀ = 1 := by
  obtain ⟨η, ⟨h0, h1⟩, hu⟩ := existsUnique_root t
  have hs (x : ℝ) : sqDist (crossing (point x)) = x ^ 2 := by
    simp [sqDist, crossing_point, Fin.sum_univ_three]
  have hp (x : ℝ) :
      push (crossing (point x)) = ![((x - (x ^ 2)⁻¹ : ℝ) : ℂ), x * Complex.I, 0] := by
    rw [push, hs, crossing_point, Complex.ofReal_sub]
    rfl
  let v₀ : offReal := ⟨point η, sqDist_pos.1 (by rw [hs]; positivity)⟩
  refine ⟨onAxis η h0.le, v₀, fun p v h => ?_, ?_⟩
  · rw [polyCurve_half] at h
    have h2 : v.1 = point (crossing v.1 0).re := eq_point
      ((im_push _ 0).symm.trans ((congrArg Complex.im (congrFun h 0)).symm.trans
        (Complex.ofReal_im t))) (congrFun h 2).symm
    set x := (crossing v.1 0).re
    have h3 : (![(t : ℂ), EuclideanHalfSpace.toComplex p, 0] : Fin 3 → ℂ) =
        ![((x - (x ^ 2)⁻¹ : ℝ) : ℂ), x * Complex.I, 0] :=
      h.trans ((congrArg (push ∘ crossing) h2).trans (hp x))
    have h4 : EuclideanHalfSpace.toComplex p = x * Complex.I := congrFun h3 1
    have h5 : (0 : ℝ) < x := by
      have h6 := congrArg Complex.im h4
      simp at h6
      refine lt_of_le_of_ne (h6 ▸ p.2) fun h7 => ?_
      have h8 := sqDist_pos.2 v.2
      rw [h2, hs, ← h7] at h8
      simp at h8
    have h6 : x = η := hu x ⟨h5, (Complex.ofReal_injective (congrFun h3 0)).symm⟩
    exact ⟨EuclideanHalfSpace.toComplex_injective (by rw [h4, h6, toComplex_onAxis]),
      Subtype.ext (h2.trans (congrArg point h6))⟩
  · have h2 : polyCurve (half t) (onAxis η h0.le) = pushed v₀ := by
      rw [polyCurve_half, toComplex_onAxis, ← h1]
      exact (hp η).symm
    refine intersectionSign_half h2 rfl (a := (v₀.1.1.val 0)⁻¹ * (1 + 2 * (η ^ 3)⁻¹))
      (b := (v₀.1.1.val 0)⁻¹) (mul_pos (inv_pos.2 v₀.1.2) (by positivity)) fun ν => ?_
    obtain ⟨D, hD, hw⟩ := hasFDerivAt_push h0.ne' (z := crossing v₀.1)
      (by simp [v₀, crossing_point]) (by simp [v₀, crossing_point]) (by simp [v₀, crossing_point])
    have h3 := (contMDiff_crossing.mdifferentiable (by simp) v₀.1).hasMFDerivAt.comp v₀
      ((contMDiff_subtype_val (I := 𝓡∂ 4) (n := ∞) (U := offReal)).mdifferentiable (by simp)
        v₀).hasMFDerivAt
    rw [Manifold.mfderiv_opens_subtype_val] at h3
    refine (DFunLike.congr_fun ((HasFDerivAt.hasMFDerivAt hD).comp v₀ h3).mfderiv ν).trans
      ((congrArg D (mfderiv_crossing v₀.1 ν)).trans ((hw _).trans ?_))
    funext k
    fin_cases k
    · refine Complex.ext ((congrArg (_ + ·) (Complex.ofReal_re _)).trans ?_) (add_zero _)
      show (v₀.1.1.val 0)⁻¹ * ν 0 + 2 * (η ^ 3)⁻¹ * ((v₀.1.1.val 0)⁻¹ * ν 0) =
        (v₀.1.1.val 0)⁻¹ * (1 + 2 * (η ^ 3)⁻¹) * ν 0
      ring
    all_goals rfl

/-- The half-planes are transverse to `ℝ³` with the pushed chain, for all `t`. -/
theorem isTransverse_half (t : ℝ) : chain.IsTransverse (polyCurve (half t)) := by
  have h0 (p : EuclideanHalfSpace 2) (hp : 0 < (EuclideanHalfSpace.toComplex p).im) :
      (polyCurve (half t) p 1).im ≠ 0 := by
    rw [polyCurve_half]
    exact hp.ne'
  have h1 : flatChain.IsTransverse (polyCurve (half t)) :=
    { contMDiff := SkeinCount.contMDiff_polyCurve _
      exists_linearIndependent := fun p hp =>
        SkeinCount.exists_linearIndependent_polyCurve _ hp (.inr (by simp [half]))
      notMem_range := fun p hp =>
        SkeinCount.notMem_range_polyCurve _ (fun p hp _ h => absurd h (h0 p hp)) hp
      surjective_sumDeriv := fun p hp _ =>
        SkeinCount.surjective_polyCurve _ (fun p hp _ h => absurd h (h0 p hp)) hp }
  obtain ⟨p₀, v₀, h2, h3⟩ := exists_meets_pushed t
  refine h1.addCycle _ _ _ _ fun p _ v hv => ?_
  obtain ⟨rfl, rfl⟩ := h2 p v hv
  exact (Manifold.intersectionSign_ne_zero_iff.1 (h3.trans_ne one_ne_zero)).2.2

/-- The half-planes meet the flat four-chain in their boundary only, where nothing is counted. -/
theorem intersectionSign_chainMap (t : ℝ) (p : EuclideanHalfSpace 2) (w : Chain) :
    Manifold.intersectionSign (orientation (EuclideanHalfSpace 2)) chainOrientation
      (almostComplexOrientation isAlmostComplexStructure) (polyCurve (half t)) chainMap p w = 0 := by
  rcases eq_or_ne (EuclideanHalfSpace.toComplex p).im 0 with h | h
  · exact SkeinCount.intersectionSign_boundary _ h _
  · refine Manifold.intersectionSign_of_ne fun h' => h ?_
    have h2 := (SkeinCount.im_of_eq_chainMap h').2
    rwa [polyCurve_half] at h2

/-- **The linking numbers of the half-planes** with the pushed chain do not depend on `t`. -/
theorem linkingNumber_half (t : ℝ) :
    chain.linkingNumber isAlmostComplexStructure (polyCurve (half t)) = 1 := by
  obtain ⟨p₀, v₀, h2, h3⟩ := exists_meets_pushed t
  refine (SkeinCount.FourChain.linkingNumber_addCycle _ _ _ _ isAlmostComplexStructure
    (finite_empty.subset fun q hq => hq (intersectionSign_chainMap t _ _))
    ((finite_singleton (p₀, v₀)).subset fun q hq =>
      Prod.ext_iff.2 (h2 _ _ (Manifold.intersectionSign_ne_zero_iff.1 hq).1))).trans ?_
  rw [Manifold.intersectionNumber_eq_single _ _ _ p₀ v₀ h2, h3]
  exact congrArg (· + 1)
    (finsum_eq_zero_of_forall_eq_zero fun q => intersectionSign_chainMap t _ _)

/-- The boundary of the half-plane `(t, z, 0)`, as a line in `ℝ³`. -/
def border (t : ℝ) (s : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![t, s 0, 0]

/-- The half-plane `σ = {x₁ ≤ 0, x₂ = 0}` of `ℝ³`. -/
def sigma (w : EuclideanHalfSpace 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-w.val 0, 0, w.val 1]

/-- The boundary of `σ` is the line in which the four-space meets `ℝ³`. -/
theorem image_sigma :
    sigma '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = real ⁻¹' range crossing := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h0 : w.val 0 = 0 := (SkeinCount.mem_boundary_half w).1 hw
    refine ⟨⟨⟨WithLp.toLp 2 ![1, 0, w.val 1, 0], by simp⟩, by simp [SkeinCount.Flat.Part]⟩, ?_⟩
    funext k
    fin_cases k <;> apply Complex.ext <;> simp [crossing, crossingFun, real_apply, sigma, h0]
  · rintro ⟨v, hv⟩
    have h0 : Real.log (v.1.val 0) = x 0 := congrArg Complex.re (congrFun hv 0)
    have h0' : v.1.val 1 = 0 := congrArg Complex.im (congrFun hv 0)
    have h1 : v.1.val 1 = x 1 := congrArg Complex.re (congrFun hv 1)
    have h1' : Real.log (v.1.val 0) = 0 := congrArg Complex.im (congrFun hv 1)
    refine ⟨⟨WithLp.toLp 2 ![0, x 2], by simp⟩, (SkeinCount.mem_boundary_half _).2 (by
      simp [EuclideanHalfSpace.toComplex]), ?_⟩
    ext k
    fin_cases k <;> simp [sigma, ← h0, ← h1, h0', h1']

/-- The derivative of `σ`. -/
theorem mfderiv_sigma (w : EuclideanHalfSpace 2) (v : EuclideanSpace ℝ (Fin 2)) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡∂ 2) (𝓡 3) sigma w v) =
      WithLp.toLp 2 ![-v 0, 0, v 1] := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 ![-v 0, 0, v 1]
        map_add' := fun v v' => by
          ext k
          fin_cases k <;> simp [add_comm]
        map_smul' := fun c v => by
          ext k
          fin_cases k <;> simp }
  exact DFunLike.congr_fun ((A.hasFDerivAt (x := w.val)).hasMFDerivAt.comp w
    ((𝓡∂ 2).hasMFDerivAt (x := w))).mfderiv v

/-- The derivative of the boundary of a half-plane. -/
theorem mfderiv_border (t : ℝ) (s v : EuclideanSpace ℝ (Fin 1)) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 1) (𝓡 3) (border t) s v) =
      WithLp.toLp 2 ![0, v 0, 0] := by
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 ![0, v 0, 0]
        map_add' := fun v v' => by
          ext k
          fin_cases k <;> simp
        map_smul' := fun c v => by
          ext k
          fin_cases k <;> simp }
  have h : border t = fun s => WithLp.toLp 2 ![t, 0, 0] + A s := funext fun s => by
    ext k
    fin_cases k <;> simp [border, A]
  rw [h, mfderiv_eq_fderiv, fderiv_const_add, A.fderiv]
  rfl

/-- The boundary of the half-plane meets `σ` once for `t < 0`, and not at all for `t > 0`. -/
theorem intersectionNumber_sigma {t : ℝ} (ht : t ≠ 0) :
    Manifold.intersectionNumber (.euclidean 1)
      (.ofModel (𝓡∂ 2) ((Manifold.Orientation.euclidean 2).toFun 0)) (.euclidean 3) (border t)
        sigma = if t < 0 then 1 else 0 := by
  have key {s : EuclideanSpace ℝ (Fin 1)} {w : EuclideanHalfSpace 2} (h : border t s = sigma w) :
      t = -w.val 0 ∧ s 0 = 0 ∧ w.val 1 = 0 := by
    have h (k : Fin 3) := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x k) h
    exact ⟨h 0, h 1, (h 2).symm⟩
  split_ifs with h0
  · let w₀ : EuclideanHalfSpace 2 := ⟨EuclideanSpace.single 0 (-t), by simp [h0.le]⟩
    have h1 : border t 0 = sigma w₀ := by
      ext k
      fin_cases k <;> simp [border, sigma, w₀]
    rw [Manifold.intersectionNumber_eq_single _ _ _ 0 w₀ fun s w h => ?_]
    · have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = 3 := by simp
      let b (n : ℕ) : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
          (EuclideanSpace ℝ (Fin n)) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)
      rw [Manifold.intersectionSign_euclidean_eq_sign_det hdim (b 1) (b 2)
        (Basis.orientation_reindex _ _) (Basis.orientation_reindex _ _) h1]
      have h2 (i : Fin 3) : ((b 1).prod (b 2)).reindex (Orientation.finSumFinrankEquiv ℝ _ _)
          (Fin.cast hdim.symm i) = ![(EuclideanSpace.single 0 1, 0), (0, EuclideanSpace.single 0 1),
            (0, EuclideanSpace.single 1 1)] i := by
        fin_cases i <;> simp [b, Orientation.finSumFinrankEquiv, Fin.addCases, finSumFinEquiv] <;>
          congr 1 <;> ext <;> simp
      have h3 : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i =>
          Manifold.sumDeriv (𝓡 1) (𝓡∂ 2) (𝓡 3) (border t) sigma 0 w₀
            (((b 1).prod (b 2)).reindex (Orientation.finSumFinrankEquiv ℝ _ _)
              (Fin.cast hdim.symm i))) = 1 := by
        have h4 (u : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)) :
            Manifold.sumDeriv (𝓡 1) (𝓡∂ 2) (𝓡 3) (border t) sigma 0 w₀ (u, v) =
              WithLp.toLp 2 ![0, u 0, 0] + WithLp.toLp 2 ![-v 0, 0, v 1] :=
          congrArg₂ (· + ·) (mfderiv_border t 0 u) (mfderiv_sigma w₀ v)
        rw [Basis.det_apply, Matrix.det_fin_three]
        simp [Basis.toMatrix_apply, h2, h4]
      rw [h3, sign_one]
      rfl
    · obtain ⟨h2, h3, h4⟩ := key h
      refine ⟨?_, Subtype.ext ?_⟩
      · ext k
        fin_cases k
        exact h3
      · ext k
        fin_cases k <;> simp [w₀, h2, h4]
  · refine Manifold.intersectionNumber_eq_zero_of_forall_ne _ _ _ fun s w h => h0 ?_
    have h1 := (key h).1
    have h2 : 0 ≤ w.val 0 := w.2
    exact lt_of_le_of_ne (by linarith) ht

/-- **A chain that crosses the Lagrangian.**  Let `C` be the flat four-chain of `ℝ³` together with
the four-space `{x₁ = y₂, x₂ = y₁}`, which meets `ℝ³` in the boundary of `σ`.  The linking number of
the half-plane `u = (t, z, 0)` with the pushed chain is `u · C + ∂u · σ`. -/
theorem linkingNumber_eq_add {t : ℝ} (ht : t ≠ 0) :
    chain.linkingNumber isAlmostComplexStructure (polyCurve (half t)) =
      Manifold.intersectionNumber (orientation (EuclideanHalfSpace 2))
        (chainOrientation.sum partOrientation) (almostComplexOrientation isAlmostComplexStructure)
        (polyCurve (half t)) (Sum.elim chainMap crossing) +
      Manifold.intersectionNumber (.euclidean 1)
        (.ofModel (𝓡∂ 2) ((Manifold.Orientation.euclidean 2).toFun 0)) (.euclidean 3) (border t)
          sigma := by
  rw [Manifold.intersectionNumber_sumElim, intersectionNumber_crossing ht,
    intersectionNumber_sigma ht, linkingNumber_half, Manifold.intersectionNumber,
    finsum_eq_zero_of_forall_eq_zero fun q => intersectionSign_chainMap t _ _]
  · rcases ht.lt_or_gt with h | h <;> simp [h, h.not_gt]
  · exact finite_empty.subset fun q hq => hq (intersectionSign_chainMap t _ _)
  · refine Set.Subsingleton.finite fun q hq q' hq' => ?_
    have h := eq_point_of_polyCurve_half_eq (Manifold.intersectionSign_ne_zero_iff.1 hq).1
    have h' := eq_point_of_polyCurve_half_eq (Manifold.intersectionSign_ne_zero_iff.1 hq').1
    exact Prod.ext (EuclideanHalfSpace.toComplex_injective (h.2.trans h'.2.symm))
      (h.1.trans h'.1.symm)

end Supplements.PushedCrossing
