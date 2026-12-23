/-
The chart around the cusps of a glued space of ideal triangles with boundary is a smooth local
diffeomorphism into the half-plane that preserves the orientation.
-/
import Canon.Lemmas.Surface.IdealRealization.BoundaryCuspChart
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Smoothness of the chart around the cusps of a glued space with boundary

The chart `Surface.IdealRealization.bCuspMapC` around the cusps of a glued space of ideal
triangles with boundary is the chart around the cusps of the double, restricted to the glued
space and followed by a turn and a translation of every disc.  Hence it is, in every chart of
the glued space and near every point of its domain, the model chart of a cusp composed with an
affine map of positive determinant, then turned and translated.  Read in the half-plane, it is
smooth on its domain, it preserves the orientations, and it is a local diffeomorphism there, also
at the points of the boundary, which it sends to the boundary of the half-plane.

## Main definitions

* `Surface.IdealRealization.bCuspMap`: the chart around the cusps with values in the half-plane.

## Main statements

* `Surface.IdealRealization.re_bCuspMapC_eq_zero`: the chart sends the boundary to the imaginary
  axis.
* `Surface.IdealRealization.exists_isPosAffine_bCuspMapC`: the local form of the chart.
* `Surface.IdealRealization.contMDiffAt_bCuspMap`: the chart is smooth on its domain.
* `Surface.IdealRealization.preservesAt_bCuspMap`: it preserves the orientation there.
* `Surface.IdealRealization.isLocalDiffeomorphAt_bCuspMap`: it is a local diffeomorphism there.
-/

open Complex Function Topology Set Module Filter
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The model chart of a cusp composed with an affine map of positive determinant, then turned
and translated, read in the Euclidean plane, is smooth with a differential of positive
determinant at every point that the affine map sends to the right half-plane. -/
theorem exists_hasFDerivAt_mul_cuspModel_comp
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hφ : IsPosAffine φ) {m : ℕ}
    (hm : 0 < m) (j : ℕ) (a : ℂ) {r : ℂ} (hr : r ≠ 0) {u₀ : EuclideanSpace ℝ (Fin 2)}
    (hre : 0 < (Complex.orthonormalBasisOneI.repr.symm (φ u₀)).re) :
    ContDiffAt ℝ ∞ (fun u => Complex.orthonormalBasisOneI.repr
        (a + r * cuspModel m j (Complex.orthonormalBasisOneI.repr.symm (φ u)))) u₀ ∧
      ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
        HasFDerivAt (fun u => Complex.orthonormalBasisOneI.repr
          (a + r * cuspModel m j (Complex.orthonormalBasisOneI.repr.symm (φ u)))) L u₀ := by
  obtain ⟨hG, L₀, hL₀, hd₀⟩ := exists_hasFDerivAt_cuspModel_comp hφ hm j 0 hre
  have hR := isPosAffine_repr_add_mul a hr
  obtain ⟨LR, hLR, hdR⟩ := hR.hasFDerivAt
  have e : (fun u => Complex.orthonormalBasisOneI.repr
      (a + r * cuspModel m j (Complex.orthonormalBasisOneI.repr.symm (φ u)))) =
      (fun v => Complex.orthonormalBasisOneI.repr
        (a + r * Complex.orthonormalBasisOneI.repr.symm v)) ∘
      fun u => Complex.orthonormalBasisOneI.repr
        (0 + cuspModel m j (Complex.orthonormalBasisOneI.repr.symm (φ u))) := by
    funext u
    simp
  rw [e]
  refine ⟨(hR.contDiff ∞).contDiffAt.comp u₀ hG, LR.comp L₀, ?_, (hdR _).comp u₀ hd₀⟩
  have e2 : ((LR.comp L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (LR : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        (L₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := rfl
  rw [e2, LinearMap.det_comp]
  exact mul_pos hLR hL₀

namespace IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)]

/-! ### The boundary goes to the imaginary axis -/

/-- **The chart around the cusps sends the boundary to the imaginary axis.** -/
theorem re_bCuspMapC_eq_zero {z : IdealRealization side} (hz : z ∈ cuspDomain side)
    (hb : z ∈ (𝓡∂ 2).boundary (IdealRealization side)) : (bCuspMapC hs.out z).re = 0 := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨j, hj, hbj⟩ := (mk_mem_boundary_iff f x).1 hb
  obtain ⟨i, hi⟩ := mk_mem_cuspDomain_iff.1 hz
  have hi' := lt_of_norm_cornerCoord_lt x.2 i hi
  rcases eq_or_eq_add_one_or_eq_add_two j i with rfl | rfl | rfl
  · -- near the first vertex of the boundary side: the first corner of the cusp
    have hc := doublePerm_mirrorCorner_of_isBoundarySide hs.out hbj
    have hm := isMixed_of_isBoundarySide hs.out hbj
    have hpos := (isReflection_doublePerm hs.out).pos_eq_zero (inl_mem_leftCorners f i) hc
    rw [bCuspMapC_mk_of_isMixed hs.out hi hm, add_re, re_bCuspCentre_of_isMixed hs.out hm,
      zero_add, hpos]
    exact re_neg_I_mul_cuspModel_of_first _ ((arg_cornerCoord_eq_zero_iff x.2 i).2 hj)
  · -- near the second vertex of the boundary side: the last corner of the cusp
    have hbj' : IsBoundarySide side f (j + 1 + 2) := by rwa [add_one_add_two]
    have hc : doublePerm hs.out (Sum.inl f, j + 1) ∉ leftCorners F := by
      change cornerPerm _ _ (Sum.inl f, j + 1) ∉ _
      rw [cornerPerm_doubleSide_inl_of_boundary hs.out _ _ hbj']
      exact inr_notMem_leftCorners f _
    obtain ⟨hm, hpos⟩ := (isReflection_doublePerm hs.out).two_mul_pos_add_one
      (inl_mem_leftCorners f (j + 1)) hc
    rw [bCuspMapC_mk_of_isMixed hs.out hi hm, add_re, re_bCuspCentre_of_isMixed hs.out hm,
      zero_add]
    refine re_neg_I_mul_cuspModel_of_last hpos ((arg_cornerCoord_eq_iff x.2 (j + 1)).2 ?_)
    rw [add_one_add_one]
    exact hj
  · rw [hj] at hi'
    norm_num at hi'

/-! ### The local form of the chart -/

omit [Nonempty F] hs in
/-- The map that moves the discs of the cusps is continuous on these discs. -/
theorem continuousAt_cuspFix (hs : SideLeTwo side) {w : ℂ} {c : (F ⊕ F) × Fin 3}
    (h : ‖w - cuspCentre (CuspCycle.label (doublePerm hs) c)‖ < 1 / 4) :
    ContinuousAt (cuspFix hs) w := by
  have hg : ContinuousAt (fun w' : ℂ => bCuspCentre hs c +
      cuspTurn hs c * (w' - cuspCentre (CuspCycle.label (doublePerm hs) c))) w :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt
  refine hg.congr ?_
  have hopen : IsOpen {w' : ℂ | ‖w' - cuspCentre (CuspCycle.label (doublePerm hs) c)‖ < 1 / 4} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  filter_upwards [hopen.mem_nhds h] with w' hw'
  exact (cuspFix_eq hs hw').symm

/-- The chart around the cusps of the double is continuous, along the glued space, at the points
of the domain. -/
theorem continuousAt_cuspMapC_toDouble {z₀ : IdealRealization side}
    (hz₀ : z₀ ∈ cuspDomain side) :
    ContinuousAt (fun z => cuspMapC (sideLeTwo_doubleSide hs.out)
      (not_isBoundarySide_doubleSide hs.out) (toDouble side z)) z₀ := by
  have h1 := continuousAt_cuspMap (not_isBoundarySide_doubleSide hs.out)
    (toDouble_mem_cuspDomain_iff.2 hz₀)
  have h2 : ContinuousAt (fun zD => halfPlaneCoord
      (cuspMap (not_isBoundarySide_doubleSide hs.out) zD)) (toDouble side z₀) :=
    continuous_halfPlaneCoord.continuousAt.comp h1
  have h3 : ContinuousAt (toDouble side) z₀ :=
    (continuous_map Sum.inl Sum.inl_injective Sum.inl fun _ _ => rfl).continuousAt
  refine (ContinuousAt.comp (g := fun zD => halfPlaneCoord
    (cuspMap (not_isBoundarySide_doubleSide hs.out) zD)) h2 h3).congr
    (Eventually.of_forall fun z => ?_)
  exact halfPlaneCoord_cuspMap _ _

/-- The chart around the cusps is continuous at the points of its domain. -/
theorem continuousAt_bCuspMapC {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    ContinuousAt (bCuspMapC hs.out) z₀ := by
  obtain ⟨c, hc⟩ := exists_norm_cuspMapC_sub_lt (sideLeTwo_doubleSide hs.out)
    (not_isBoundarySide_doubleSide hs.out) (toDouble side z₀)
  exact ContinuousAt.comp (g := cuspFix hs.out) (continuousAt_cuspFix hs.out hc)
    (continuousAt_cuspMapC_toDouble hz₀)

/-- **The local form of the chart around the cusps.**  Near every point of its domain, the chart
around the cusps is the model chart of a cusp composed with an affine function of positive
determinant of the preferred chart of the glued space at that point, then turned and
translated. -/
theorem exists_isPosAffine_bCuspMapC {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (m j : ℕ) (a r : ℂ),
      IsPosAffine φ ∧ 0 < m ∧ r ≠ 0 ∧
      0 < (Complex.orthonormalBasisOneI.repr.symm
        (φ (chartAt (EuclideanHalfSpace 2) z₀ z₀).1)).re ∧
      ∀ᶠ z' in 𝓝 z₀, bCuspMapC hs.out z' = a + r * cuspModel m j
        (Complex.orthonormalBasisOneI.repr.symm
          (φ (chartAt (EuclideanHalfSpace 2) z₀ z').1)) := by
  have hzD : toDouble side z₀ ∈ cuspDomain (doubleSide side) :=
    toDouble_mem_cuspDomain_iff.2 hz₀
  obtain ⟨φ, m, j, a, hφ, hm, hre, hev⟩ :=
    exists_isPosAffine_cuspMapC (not_isBoundarySide_doubleSide hs.out) hzD
  obtain ⟨Φ, hΦ, hevΦ⟩ := exists_isPosAffine_map (side₁ := side) (side := doubleSide side)
    Sum.inl Sum.inl_injective Sum.inl (fun _ _ => rfl) z₀
  have hevΦ' : ∀ᶠ z' in 𝓝 z₀,
      (chartAt (EuclideanHalfSpace 2) (toDouble side z₀) (toDouble side z')).1 =
        Φ (chartAt (EuclideanHalfSpace 2) z₀ z').1 := hevΦ
  obtain ⟨c, hc⟩ := exists_norm_cuspMapC_sub_lt (sideLeTwo_doubleSide hs.out)
    (not_isBoundarySide_doubleSide hs.out) (toDouble side z₀)
  have hcont := continuousAt_cuspMapC_toDouble hz₀
  have hnear : ∀ᶠ z' in 𝓝 z₀, ‖cuspMapC (sideLeTwo_doubleSide hs.out)
      (not_isBoundarySide_doubleSide hs.out) (toDouble side z') -
        cuspCentre (CuspCycle.label (doublePerm hs.out) c)‖ < 1 / 4 :=
    (hcont.sub continuousAt_const).norm.eventually_lt continuousAt_const hc
  have htd : ContinuousAt (toDouble side) z₀ :=
    (continuous_map Sum.inl Sum.inl_injective Sum.inl fun _ _ => rfl).continuousAt
  have hev' := htd.eventually hev
  refine ⟨fun u => φ (Φ u), m, j, bCuspCentre hs.out c +
    cuspTurn hs.out c * (a - cuspCentre (CuspCycle.label (doublePerm hs.out) c)),
    cuspTurn hs.out c, hφ.comp hΦ, hm, cuspTurn_ne_zero _ c, ?_, ?_⟩
  · change 0 < (Complex.orthonormalBasisOneI.repr.symm
      (φ (Φ (chartAt (EuclideanHalfSpace 2) z₀ z₀).1))).re
    rw [← hevΦ'.self_of_nhds]
    exact hre
  · filter_upwards [hnear, hev', hevΦ'] with z' h1 h2 h3
    change cuspFix hs.out (cuspMapC _ _ (toDouble side z')) = _
    rw [cuspFix_eq hs.out h1, h2, h3]
    ring

/-! ### The chart around the cusps with values in the half-plane -/

/-- **The chart around the cusps** of a glued space of ideal triangles, possibly with boundary,
with values in the half-plane.  Outside the domain of the chart, where the complex chart may
leave the right half-plane, its real part is replaced by `0`. -/
def bCuspMap (z : IdealRealization side) : EuclideanHalfSpace 2 :=
  ⟨Complex.orthonormalBasisOneI.repr
    (((max (bCuspMapC hs.out z).re 0 : ℝ) : ℂ) + ((bCuspMapC hs.out z).im : ℝ) * I), by simp⟩

/-- On its domain the chart around the cusps with values in the half-plane is the complex
chart, read in the coordinates of the plane. -/
theorem coe_bCuspMap {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    (bCuspMap z).1 = Complex.orthonormalBasisOneI.repr (bCuspMapC hs.out z) := by
  have h := re_bCuspMapC_nonneg hs.out hz
  change Complex.orthonormalBasisOneI.repr
    (((max (bCuspMapC hs.out z).re 0 : ℝ) : ℂ) + ((bCuspMapC hs.out z).im : ℝ) * I) = _
  rw [max_eq_left h, Complex.re_add_im]

/-- The complex coordinate of the value of the chart around the cusps. -/
theorem halfPlaneCoord_bCuspMap {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    halfPlaneCoord (bCuspMap z) = bCuspMapC hs.out z := by
  unfold halfPlaneCoord
  rw [coe_bCuspMap hz, LinearIsometryEquiv.symm_apply_apply]

/-- The chart around the cusps is continuous at the points of its domain. -/
theorem continuousAt_bCuspMap {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    ContinuousAt (bCuspMap (side := side)) z₀ := by
  have h := continuousAt_bCuspMapC hz₀
  rw [(Topology.IsInducing.subtypeVal : Topology.IsInducing
    (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2))).continuousAt_iff]
  have h1 : ContinuousAt (fun z => (((max (bCuspMapC hs.out z).re 0 : ℝ) : ℂ) +
      ((bCuspMapC hs.out z).im : ℝ) * I)) z₀ :=
    (Complex.continuous_ofReal.continuousAt.comp
      ((Complex.continuous_re.continuousAt.comp h).max continuousAt_const)).add
      ((Complex.continuous_ofReal.continuousAt.comp
        (Complex.continuous_im.continuousAt.comp h)).mul continuousAt_const)
  exact Complex.orthonormalBasisOneI.repr.continuous.continuousAt.comp h1

/-- The chart around the cusps, written in the preferred chart of the glued space at a point of
its domain, agrees near the image of the point, within the half-plane, with the model chart of a
cusp composed with an affine map of positive determinant, then turned and translated. -/
theorem exists_writtenInExtChartAt_bCuspMap {z₀ : IdealRealization side}
    (hz₀ : z₀ ∈ cuspDomain side) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (m j : ℕ) (a r : ℂ),
      IsPosAffine φ ∧ 0 < m ∧ r ≠ 0 ∧
      0 < (Complex.orthonormalBasisOneI.repr.symm (φ (extChartAt (𝓡∂ 2) z₀ z₀))).re ∧
      ∀ᶠ u in 𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) z₀ z₀),
        writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) z₀ (bCuspMap (side := side)) u =
          Complex.orthonormalBasisOneI.repr
            (a + r * cuspModel m j (Complex.orthonormalBasisOneI.repr.symm (φ u))) := by
  obtain ⟨φ, m, j, a, r, hφ, hm, hr, hre, hev⟩ := exists_isPosAffine_bCuspMapC hz₀
  refine ⟨φ, m, j, a, r, hφ, hm, hr, hre, ?_⟩
  set c := chartAt (EuclideanHalfSpace 2) z₀ with hc
  have hzs : z₀ ∈ c.source := mem_chart_source _ z₀
  have hv : extChartAt (𝓡∂ 2) z₀ z₀ = (𝓡∂ 2) (c z₀) := rfl
  have hy : (𝓡∂ 2).symm ((𝓡∂ 2) (c z₀)) ∈ c.target := by
    rw [(𝓡∂ 2).left_inv]
    exact c.map_source hzs
  have hcont : ContinuousAt (fun u => c.symm ((𝓡∂ 2).symm u)) ((𝓡∂ 2) (c z₀)) :=
    (c.continuousAt_symm hy).comp (𝓡∂ 2).continuous_symm.continuousAt
  have hcz : c.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (c z₀))) = z₀ := by
    rw [(𝓡∂ 2).left_inv, c.left_inv hzs]
  have h1 : ∀ᶠ u in 𝓝 ((𝓡∂ 2) (c z₀)), c.symm ((𝓡∂ 2).symm u) ∈ cuspDomain side ∧
      bCuspMapC hs.out (c.symm ((𝓡∂ 2).symm u)) = a + r * cuspModel m j
        (Complex.orthonormalBasisOneI.repr.symm (φ (c (c.symm ((𝓡∂ 2).symm u))).1)) := by
    have hev' : ∀ᶠ z' in 𝓝 (c.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (c z₀)))), z' ∈ cuspDomain side ∧
        bCuspMapC hs.out z' = a + r * cuspModel m j
          (Complex.orthonormalBasisOneI.repr.symm (φ (c z').1)) := by
      rw [hcz]
      exact Filter.Eventually.and (isOpen_cuspDomain.mem_nhds hz₀) hev
    exact hcont.eventually hev'
  have h2 : ∀ᶠ u in 𝓝 ((𝓡∂ 2) (c z₀)), (𝓡∂ 2).symm u ∈ c.target :=
    (𝓡∂ 2).continuous_symm.continuousAt.eventually (c.open_target.mem_nhds hy)
  rw [hv]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1,
    eventually_nhdsWithin_of_eventually_nhds h2, self_mem_nhdsWithin] with u hu1 hu2 hu3
  have h3 : ((𝓡∂ 2).symm u).1 = u := (𝓡∂ 2).right_inv hu3
  change (bCuspMap (c.symm ((𝓡∂ 2).symm u))).1 = _
  rw [coe_bCuspMap hu1.1, hu1.2, c.right_inv hu2, h3]

/-- **The chart around the cusps is smooth on its domain.** -/
theorem contMDiffAt_bCuspMap {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (bCuspMap (side := side)) z₀ := by
  obtain ⟨φ, m, j, a, r, hφ, hm, hr, hre, hev⟩ := exists_writtenInExtChartAt_bCuspMap hz₀
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_bCuspMap hz₀, ?_⟩
  exact (exists_hasFDerivAt_mul_cuspModel_comp hφ hm j a hr
    hre).1.contDiffWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin (mem_range_self _))

/-- The differential of the chart around the cusps is, at every point of its domain, a linear
map of positive determinant of the plane. -/
theorem exists_hasMFDerivAt_bCuspMap {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
        HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (bCuspMap (side := side)) z₀ L := by
  obtain ⟨φ, m, j, a, r, hφ, hm, hr, hre, hev⟩ := exists_writtenInExtChartAt_bCuspMap hz₀
  obtain ⟨L, hL, hd⟩ := (exists_hasFDerivAt_mul_cuspModel_comp hφ hm j a hr hre).2
  refine ⟨L, hL, continuousAt_bCuspMap hz₀, ?_⟩
  exact hd.hasFDerivWithinAt.congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin (mem_range_self _))

/-- **The chart around the cusps preserves the orientation** at every point of its domain, for
the orientation of the glued space given by its charts and the standard orientation of the
half-plane. -/
theorem preservesAt_bCuspMap {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    (orientation (side := side)).PreservesAt
      (Manifold.Orientation.ofModel (𝓡∂ 2) planeOrientation) (bCuspMap (side := side)) z₀ := by
  obtain ⟨L, hL, hmf⟩ := exists_hasMFDerivAt_bCuspMap hz₀
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.equivOfDetNeZero
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hL.ne'
  have hA : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
      planeOrientation = planeOrientation :=
    (_root_.Orientation.map_eq_iff_det_pos planeOrientation A (by simp)).2 hL
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [hmf.mfderiv]
    rfl
  · exact (Manifold.Orientation.reindex_finCongr_self _ _).trans hA

/-- **The chart around the cusps is a local diffeomorphism** at every point of its domain, also
at the points of the boundary. -/
theorem isLocalDiffeomorphAt_bCuspMap {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (bCuspMap (side := side)) z₀ := by
  let U : TopologicalSpace.Opens (IdealRealization side) := ⟨cuspDomain side, isOpen_cuspDomain⟩
  have hval : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val : U → IdealRealization side) :=
    Manifold.isLocalDiffeomorph_subtype_val U
  have hg : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞
      (bCuspMap ∘ (Subtype.val : U → IdealRealization side)) := fun y =>
    ContMDiffAt.comp y (contMDiffAt_bCuspMap y.2) (contMDiff_subtype_val y)
  have h1 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞
      (bCuspMap ∘ (Subtype.val : U → IdealRealization side)) ⟨z₀, hz₀⟩ := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hg ?_
      (Eventually.of_forall fun y hy => ?_)
    · obtain ⟨L, hL, hmf⟩ := exists_hasMFDerivAt_bCuspMap hz₀
      have hd : mfderiv (𝓡∂ 2) (𝓡∂ 2) (bCuspMap ∘ (Subtype.val : U → IdealRealization side))
          ⟨z₀, hz₀⟩ = (mfderiv (𝓡∂ 2) (𝓡∂ 2) (bCuspMap (side := side)) z₀).comp
            (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → IdealRealization side) ⟨z₀, hz₀⟩) :=
        mfderiv_comp (⟨z₀, hz₀⟩ : U) hmf.mdifferentiableAt
          ((hval ⟨z₀, hz₀⟩).mdifferentiableAt (by simp))
      have h2 : (mfderiv (𝓡∂ 2) (𝓡∂ 2) (bCuspMap ∘ (Subtype.val : U → IdealRealization side))
          ⟨z₀, hz₀⟩ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) (bCuspMap (side := side)) z₀) ∘
            ((hval ⟨z₀, hz₀⟩).mfderivToContinuousLinearEquiv (by simp)) := by
        rw [hd]
        rfl
      rw [h2]
      refine Function.Bijective.comp ?_ (ContinuousLinearEquiv.bijective _)
      rw [hmf.mfderiv]
      exact (LinearMap.equivOfDetNeZero
        (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hL.ne').bijective
    · have hy' : y.1 ∈ (𝓡∂ 2).boundary (IdealRealization side) := by
        have h := IsLocalDiffeomorph.preimage_boundary (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (n := ∞)
          (by simp) hval
        rw [← h] at hy
        exact hy
      rw [Manifold.euclideanHalfSpace_mem_boundary_iff]
      change (bCuspMap y.1).1 0 = 0
      rw [coe_bCuspMap y.2]
      have e : Complex.orthonormalBasisOneI.repr (bCuspMapC hs.out y.1) 0 =
          (bCuspMapC hs.out y.1).re := by simp
      rw [e]
      exact re_bCuspMapC_eq_zero y.2 hy'
  exact Manifold.isLocalDiffeomorphAt_of_comp_right (hval ⟨z₀, hz₀⟩) h1

end IdealRealization

end Surface
