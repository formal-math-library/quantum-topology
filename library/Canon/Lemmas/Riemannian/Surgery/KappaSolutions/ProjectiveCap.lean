/-
The quotient of the cylinder by an antipodal inversion is a punctured projective space with a
cylindrical end.
-/
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Pullback
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Transition
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Cap
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CylinderQuotient

/-!
# The antipodal quotient of the cylinder

Let the fibres of a cylinder map `ρ` be the pairs `x, -(c / |x|²) x`.  With `s = √c` the image of
an annulus `s ≤ |x| ≤ a` is projective space less a ball, with rim the image of the sphere of
radius `a`: the line through `(v, w) ∈ ℝ³ × ℝ` goes to the point of norm `s exp (k w / |(v, w)|)`
in the direction of `v`, and changing the sign of `(v, w)` applies the deck map.  The rest is an
end.

* `Riemannian.Surgery.IsCylinderMap.isPuncturedWith_image`: the cap.
* `Riemannian.Surgery.IsCylinderMap.mem_interior_image`: its inner points are interior.
* `Riemannian.Surgery.IsCylinderMap.injOn_outer`, `disjoint_image_outer`: the end.
-/

open Bundle Set Filter Function Metric Module Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 6

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- The first three coordinates of a point of `ℝ⁴`. -/
def restPart (v : Space 4) : Space 3 := WithLp.toLp 2 fun i => v ((Fin.last 3).succAbove i)

theorem restPart_apply (v : Space 4) (i : Fin 3) :
    restPart v i = v ((Fin.last 3).succAbove i) := rfl

theorem restPart_smul (t : ℝ) (v : Space 4) : restPart (t • v) = t • restPart v := by
  ext i
  simp [restPart_apply]

theorem continuous_restPart : Continuous restPart :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => PiLp.continuous_apply 2 _ _)

theorem norm_sq_eq_restPart (v : Space 4) :
    ‖v‖ ^ 2 = v (Fin.last 3) ^ 2 + ‖restPart v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succAbove (fun i => v i ^ 2) (Fin.last 3)]
  rfl

/-- The point `r • u`, with `u` the direction of the first three coordinates of `v` and
`r = s exp (k w / |v|)`, `w` the last coordinate. -/
def polarPoint (s k : ℝ) (v : Space 4) : Space 3 :=
  (s * Real.exp (k * (v (Fin.last 3) / ‖v‖))) • (‖restPart v‖⁻¹ • restPart v)

theorem norm_polarPoint {s : ℝ} (hs : 0 < s) (k : ℝ) {v : Space 4} (hv : restPart v ≠ 0) :
    ‖polarPoint s k v‖ = s * Real.exp (k * (v (Fin.last 3) / ‖v‖)) := by
  rw [polarPoint, norm_smul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), mul_one,
    Real.norm_of_nonneg (mul_nonneg hs.le (Real.exp_pos _).le)]

theorem polarPoint_smul_pos (s k : ℝ) {t : ℝ} (ht : 0 < t) (v : Space 4) :
    polarPoint s k (t • v) = polarPoint s k v := by
  rw [polarPoint, polarPoint, restPart_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
    PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht.ne', smul_smul (t * ‖restPart v‖)⁻¹]
  congr 2
  field_simp

theorem polarPoint_neg {s : ℝ} (hs : 0 < s) (k : ℝ) {v : Space 4} (hv : restPart v ≠ 0) :
    polarPoint s k (-v) = -((s ^ 2 / ‖polarPoint s k v‖ ^ 2) • polarPoint s k v) := by
  rw [norm_polarPoint hs k hv, polarPoint, polarPoint, show -v = (-1 : ℝ) • v by simp,
    restPart_smul, norm_smul, norm_smul, smul_smul, smul_smul, smul_smul, ← neg_smul]
  simp only [norm_neg, norm_one, one_mul, PiLp.smul_apply, neg_mul, smul_eq_mul, neg_div,
    mul_neg, Real.exp_neg, smul_smul]
  congr 1
  field_simp

theorem polarPoint_neg_of_eq_zero (s k : ℝ) {v : Space 4} (hv : restPart v = 0) :
    polarPoint s k (-v) = polarPoint s k v := by
  have h : restPart (-v) = 0 := by
    rw [show -v = (-1 : ℝ) • v by simp, restPart_smul, hv, smul_zero]
  simp [polarPoint, h, hv]

theorem continuousAt_polarPoint (s k : ℝ) {v : Space 4} (hv : restPart v ≠ 0) :
    ContinuousAt (polarPoint s k) v := by
  have hv0 : v ≠ 0 := fun h => hv (by subst h; ext i; simp [restPart_apply])
  have hr := continuous_restPart.continuousAt (x := v)
  refine ((Real.continuous_exp.continuousAt.comp
    (((PiLp.continuous_apply 2 _ _).continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 hv0)).const_mul k)).const_mul s).smul ?_
  exact (hr.norm.inv₀ (norm_ne_zero_iff.2 hv)).smul hr

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {Q c a : ℝ} {ρ : Space 3 → M}

/-- A cylinder map is open off the origin. -/
theorem IsCylinderMap.map_nhds (h : IsCylinderMap g Q ρ) {x : Space 3} (hx : x ≠ 0) :
    map ρ (𝓝 x) = 𝓝 (ρ x) := by
  obtain ⟨Φ, hxΦ, -, hΦ⟩ := h.exists_localInverse hx
  rw [Filter.map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hxΦ)), hΦ hxΦ]
  exact Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ

section Antipodal

variable (h : IsCylinderMap g Q ρ) (hc : 0 < c)
  (hfib : ∀ x ≠ 0, ∀ y ≠ 0, ρ x = ρ y ↔ y = x ∨ y = -((c / ‖x‖ ^ 2) • x))

include hc in
omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem norm_antipode {x : Space 3} (hx : x ≠ 0) : ‖-((c / ‖x‖ ^ 2) • x)‖ = c / ‖x‖ := by
  rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.2 hx]

include hc hfib in
omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A point outside the sphere of radius `√c` is not identified with another point outside it. -/
theorem injOn_outer : InjOn ρ {x : Space 3 | √c < ‖x‖} := fun x hx y hy hxy => by
  have hx' : √c < ‖x‖ := hx
  have hy' : √c < ‖y‖ := hy
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hs.trans hx')
  rcases (hfib x hx0 y (norm_pos_iff.1 (hs.trans hy'))).1 hxy with rfl | rfl
  · rfl
  · rw [norm_antipode hc hx0, lt_div_iff₀ (hs.trans hx')] at hy'
    nlinarith [mul_lt_mul_of_pos_left hx' hs, Real.mul_self_sqrt hc.le]

include hc hfib in
omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The image outside a sphere does not meet the image of the annulus inside it. -/
theorem disjoint_image_outer (ha : √c ≤ a) :
    Disjoint (ρ '' {x : Space 3 | a < ‖x‖}) (ρ '' {x | √c ≤ ‖x‖ ∧ ‖x‖ ≤ a}) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, ⟨hy1, hy2⟩, hyx⟩
  have hx' : a < ‖x‖ := hx
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hxpos : 0 < ‖x‖ := (hs.trans_le ha).trans hx'
  rcases (hfib x (norm_pos_iff.1 hxpos) y (norm_pos_iff.1 (hs.trans_le hy1))).1 hyx.symm
    with rfl | rfl
  · linarith
  · rw [norm_antipode hc (norm_pos_iff.1 hxpos), le_div_iff₀ hxpos] at hy1
    nlinarith [mul_lt_mul_of_pos_left (ha.trans_lt hx') hs, Real.mul_self_sqrt hc.le]

include h hc hfib in
/-- The points of the annulus inside the outer sphere are interior in its image. -/
theorem IsCylinderMap.mem_interior_image (ha : √c < a) {x : Space 3} (hx1 : √c ≤ ‖x‖)
    (hx2 : ‖x‖ < a) : ρ x ∈ interior (ρ '' {y | √c ≤ ‖y‖ ∧ ‖y‖ ≤ a}) := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hs.trans_le hx1)
  have hlow : c / a < ‖x‖ := by
    rw [div_lt_iff₀ (hs.trans ha)]
    nlinarith [mul_lt_mul_of_pos_left ha hs, Real.mul_self_sqrt hc.le,
      mul_le_mul_of_nonneg_right hx1 (hs.trans ha).le]
  rw [mem_interior_iff_mem_nhds, ← h.map_nhds hx0, Filter.mem_map]
  filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds hlow hx2)] with y hy
  have hy' : c / a < ‖y‖ ∧ ‖y‖ < a := hy
  have hypos : 0 < ‖y‖ := (div_pos hc (hs.trans ha)).trans hy'.1
  have hy0 : y ≠ 0 := norm_pos_iff.1 hypos
  rcases le_or_gt (√c) ‖y‖ with hge | hlt
  · exact ⟨y, ⟨hge, hy'.2.le⟩, rfl⟩
  · refine ⟨-((c / ‖y‖ ^ 2) • y), ⟨?_, ?_⟩, ((hfib y hy0 _
      (neg_ne_zero.2 (smul_ne_zero (by positivity) hy0))).2 (Or.inr rfl)).symm⟩
    · rw [norm_antipode hc hy0, le_div_iff₀ hypos]
      nlinarith [mul_lt_mul_of_pos_left hlt hs, Real.mul_self_sqrt hc.le]
    · have h1 := hy'.1
      rw [div_lt_iff₀ (hs.trans ha)] at h1
      rw [norm_antipode hc hy0, div_le_iff₀ hypos]
      linarith

include h hc in
/-- The image of the annulus is compact. -/
theorem IsCylinderMap.isCompact_image_annulus :
    IsCompact (ρ '' {y : Space 3 | √c ≤ ‖y‖ ∧ ‖y‖ ≤ a}) := by
  refine (Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (isBounded_closedBall.subset fun y hy => mem_closedBall_zero_iff.2 hy.2)).image_of_continuousOn
    fun y hy => ((h.contMDiffAt y (norm_pos_iff.1
      ((Real.sqrt_pos.2 hc).trans_le hy.1))).continuousAt).continuousWithinAt

include h hc hfib in
/-- **The cap.** The image of the annulus is projective space less a ball. -/
theorem IsCylinderMap.isPuncturedWith_image [T2Space M] (ha : √c < a) :
    NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3)
      (ρ '' {y | √c ≤ ‖y‖ ∧ ‖y‖ ≤ a}) (ρ '' sphere 0 a) := by
  set s := √c
  have hs : 0 < s := Real.sqrt_pos.2 hc
  have hc2 : s ^ 2 = c := Real.sq_sqrt hc.le
  set j : Fin 4 := Fin.last 3
  set k := √2 * Real.log (a / s)
  have hlog : 0 < Real.log (a / s) := Real.log_pos ((one_lt_div hs).2 ha)
  have hk : 0 < k := mul_pos (Real.sqrt_pos.2 two_pos) hlog
  -- the map of lines
  let F : FinRealProjectiveSpace 3 → M := Projectivization.lift
    (fun v : {v : Space 4 // v ≠ 0} => ρ (polarPoint s k v)) (by
      rintro ⟨v, hv⟩ ⟨w, hw⟩ t (e : v = t • w)
      subst e
      rcases (left_ne_zero_of_smul hv).lt_or_gt with ht | ht
      · show ρ (polarPoint s k (t • w)) = ρ (polarPoint s k w)
        rw [show t • w = (-t) • -w by simp, polarPoint_smul_pos s k (neg_pos.2 ht)]
        by_cases hw' : restPart w = 0
        · rw [polarPoint_neg_of_eq_zero s k hw']
        have hne : polarPoint s k w ≠ 0 := norm_pos_iff.1 (by
          rw [norm_polarPoint hs k hw']
          positivity)
        rw [polarPoint_neg hs k hw', hc2]
        exact ((hfib _ hne _ (neg_ne_zero.2 (smul_ne_zero (by positivity) hne))).2
          (Or.inr rfl)).symm
      · exact congrArg ρ (polarPoint_smul_pos s k ht w))
  let i : Space 3 → FinRealProjectiveSpace 3 := FinRealProjectiveSpace.affineInv j
  have hi : IsOpenEmbedding i :=
    (FinRealProjectiveSpace.affineChart j).symm.isOpenEmbedding rfl
  -- the chart in homogeneous coordinates
  have hchart : ∀ (v : Space 4) (hv : v ≠ 0) (S : Set (Space 3)),
      (Projectivization.mk ℝ v hv : FinRealProjectiveSpace 3) ∈ i '' S ↔
        v j ≠ 0 ∧ (v j)⁻¹ • restPart v ∈ S := fun v hv S => by
    constructor
    · rintro ⟨z, hz, he⟩
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 he.symm
      have hj : v j = t := by rw [← ht]; simp [j]
      have ht0 : t ≠ 0 := fun h0 => hv (by rw [← ht, h0, zero_smul])
      have hr : restPart v = t • z := by
        ext m
        rw [restPart_apply, ← ht]
        simp [j]
      exact ⟨hj ▸ ht0, by rwa [hr, hj, inv_smul_smul₀ ht0]⟩
    · rintro ⟨h0, hS⟩
      refine ⟨_, hS, ?_⟩
      have := FinRealProjectiveSpace.affineInv_affineCoord j
        (p := (Projectivization.mk ℝ v hv : FinRealProjectiveSpace 3)) h0
      refine Eq.trans (congrArg (FinRealProjectiveSpace.affineInv j) ?_) this
      rw [FinRealProjectiveSpace.affineCoord_mk]
      ext m
      simp [restPart_apply, div_eq_inv_mul, j]
  have hband : ∀ (v : Space 4) (hv : v ≠ 0),
      (Projectivization.mk ℝ v hv : FinRealProjectiveSpace 3) ∈ (i '' ball 0 1)ᶜ →
        |v j| ≤ ‖restPart v‖ := fun v hv hq => by
    by_contra hlt
    rw [not_le] at hlt
    have h0 : v j ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hlt
      exact (norm_nonneg (restPart v)).not_gt hlt
    refine hq ((hchart v hv _).2 ⟨h0, mem_ball_zero_iff.2 ?_⟩)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_lt_one₀ (abs_pos.2 h0)]
    exact hlt
  have hrest : ∀ v : Space 4, v ≠ 0 → |v j| ≤ ‖restPart v‖ → restPart v ≠ 0 :=
    fun v hv hle h0 => hv (norm_eq_zero.1 (by
      rw [h0, norm_zero, abs_nonpos_iff] at hle
      have := norm_sq_eq_restPart v
      rw [show v (Fin.last 3) = 0 from hle, h0, norm_zero] at this
      simpa using this))
  let D : Set (FinRealProjectiveSpace 3) := (i '' ball 0 1)ᶜ
  have hDc : IsCompact D := (hi.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc
  let f : D → M := fun q => F q
  -- continuity, read in the affine charts
  have hFc : ∀ q ∈ D, ContinuousAt F q := fun q hq => by
    obtain ⟨b, hb⟩ := FinRealProjectiveSpace.exists_mem_affineDomain q
    set y := FinRealProjectiveSpace.affineCoord b q
    have hy := FinRealProjectiveSpace.affineLift_ne_zero b y
    have hq' : (Projectivization.mk ℝ _ hy : FinRealProjectiveSpace 3) = q :=
      FinRealProjectiveSpace.affineInv_affineCoord b hb
    have hr := hrest _ hy (hband _ hy (hq'.symm ▸ hq))
    have heq : ∀ᶠ p in 𝓝 q, F p = ρ (polarPoint s k (FinRealProjectiveSpace.affineLift b
        (FinRealProjectiveSpace.affineCoord b p))) := by
      filter_upwards [(FinRealProjectiveSpace.isOpen_affineDomain b).mem_nhds hb] with p hp
      conv_lhs => rw [← FinRealProjectiveSpace.affineInv_affineCoord b hp]
      rfl
    refine ContinuousAt.congr ?_ (heq.mono fun p hp => hp.symm)
    have hlift : Continuous (FinRealProjectiveSpace.affineLift (n := 3) b) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m =>
        (FinRealProjectiveSpace.contDiff_affineLift_apply b m).continuous)
    have hP : ContinuousAt (fun u => ρ (polarPoint s k u))
        (FinRealProjectiveSpace.affineLift b y) :=
      (h.contMDiffAt _ (norm_pos_iff.1 (by
        rw [norm_polarPoint hs k hr]
        positivity))).continuousAt.comp (continuousAt_polarPoint s k hr)
    have hL : ContinuousAt (fun p => FinRealProjectiveSpace.affineLift b
        (FinRealProjectiveSpace.affineCoord b p)) q :=
      ContinuousAt.comp (g := FinRealProjectiveSpace.affineLift b)
        (f := FinRealProjectiveSpace.affineCoord b) hlift.continuousAt
        ((FinRealProjectiveSpace.affineChart b).continuousAt hb)
    exact ContinuousAt.comp (g := fun u => ρ (polarPoint s k u))
      (f := fun p => FinRealProjectiveSpace.affineLift b
        (FinRealProjectiveSpace.affineCoord b p)) hP hL
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun q =>
    (hFc q q.2).comp continuous_subtype_val.continuousAt
  -- every line has a unit vector on the upper side
  have hrep : ∀ q : D, ∃ (v : Space 4) (hv : v ≠ 0), ‖v‖ = 1 ∧ 0 ≤ v j ∧
      (Projectivization.mk ℝ v hv : FinRealProjectiveSpace 3) = (q : FinRealProjectiveSpace 3) :=
    fun q => by
    obtain ⟨x, hx⟩ := FinRealProjectiveSpace.surjective_proj 3 (q : FinRealProjectiveSpace 3)
    rcases le_total 0 ((x : Space 4) j) with hj | hj
    · exact ⟨x, ne_zero_of_mem_unit_sphere x, norm_eq_of_mem_sphere x, hj, hx⟩
    · refine ⟨-x, neg_ne_zero.2 (ne_zero_of_mem_unit_sphere x),
        (norm_neg _).trans (norm_eq_of_mem_sphere x), by simpa using hj, ?_⟩
      rw [← hx]
      exact (FinRealProjectiveSpace.proj_eq_proj_iff (x := -x) (y := x)).2 (Or.inr rfl)
  have hunit : ∀ v : Space 4, ‖v‖ = 1 → |v j| ≤ ‖restPart v‖ → |v j| ≤ (√2)⁻¹ := fun v hv hle => by
    have h1 := norm_sq_eq_restPart v
    rw [hv] at h1
    rw [← Real.sqrt_inv]
    refine Real.abs_le_sqrt ?_
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hle 2, sq_abs (v j)]
  have hexp : s * Real.exp (k * (√2)⁻¹) = a := by
    rw [show k * (√2)⁻¹ = Real.log (a / s) by simp only [k]; field_simp,
      Real.exp_log (div_pos (hs.trans ha) hs)]
    field_simp
  have hnorm : ∀ v : Space 4, ‖v‖ = 1 → 0 ≤ v j → |v j| ≤ ‖restPart v‖ → restPart v ≠ 0 →
      ‖polarPoint s k v‖ = s * Real.exp (k * v j) ∧ s ≤ ‖polarPoint s k v‖ ∧
        ‖polarPoint s k v‖ ≤ a := fun v hv hj hle hr => by
    have e := norm_polarPoint hs k hr
    rw [hv, div_one] at e
    refine ⟨e, e ▸ le_mul_of_one_le_right hs.le (Real.one_le_exp (by positivity)),
      e ▸ le_of_le_of_eq (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hs.le) hexp⟩
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hunit v hv hle)) hk.le
  have hinj : Injective f := fun q q' he => by
    obtain ⟨v, hv, hv1, hvj, hvq⟩ := hrep q
    obtain ⟨w, hw, hw1, hwj, hwq⟩ := hrep q'
    have hle := hband v hv (hvq.symm ▸ q.2)
    have hle' := hband w hw (hwq.symm ▸ q'.2)
    have hr := hrest v hv hle
    have hr' := hrest w hw hle'
    obtain ⟨e1, hs1, -⟩ := hnorm v hv1 hvj hle hr
    obtain ⟨e2, hs2, -⟩ := hnorm w hw1 hwj hle' hr'
    have hpos1 := hs.trans_le hs1
    have he' : ρ (polarPoint s k v) = ρ (polarPoint s k w) := by
      have : F q = F q' := he
      rwa [← hvq, ← hwq] at this
    refine Subtype.ext (hvq.symm.trans (Eq.trans ?_ hwq))
    rcases (hfib _ (norm_pos_iff.1 hpos1) _ (norm_pos_iff.1 (hs.trans_le hs2))).1 he'
      with heq | heq
    · -- the same point: the same unit vector
      have hn := congrArg norm heq
      rw [e1, e2] at hn
      have hj : w j = v j := mul_left_cancel₀ hk.ne' (Real.exp_injective
        (mul_left_cancel₀ hs.ne' hn))
      have hn' : ‖restPart w‖ = ‖restPart v‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        have h1 := norm_sq_eq_restPart v
        have h2 := norm_sq_eq_restPart w
        rw [hv1] at h1
        rw [hw1] at h2
        rw [show w (Fin.last 3) = v (Fin.last 3) from hj] at h2
        linarith
      rw [polarPoint, polarPoint, hv1, hw1, hn', show w (Fin.last 3) = v (Fin.last 3) from hj]
        at heq
      have hru : restPart w = restPart v := (smul_right_injective _ (inv_ne_zero
        (norm_ne_zero_iff.2 hr))) (smul_right_injective _ (by positivity :
          s * Real.exp (k * (v (Fin.last 3) / 1)) ≠ 0) heq)
      congr 1
      ext m
      rcases Fin.eq_self_or_eq_succAbove j m with rfl | ⟨l, rfl⟩
      · exact hj.symm
      · rw [← restPart_apply, ← restPart_apply, hru]
    · -- a point and its antipode: both on the sphere of radius `s`
      have hn := congrArg norm heq
      rw [norm_antipode hc (norm_pos_iff.1 hpos1)] at hn
      have hlow : ‖polarPoint s k w‖ ≤ s := by
        rw [hn, div_le_iff₀ hpos1]
        nlinarith [mul_le_mul_of_nonneg_left hs1 hs.le]
      have hw0 : w j = 0 := by
        rw [e2, mul_le_iff_le_one_right hs, Real.exp_le_one_iff] at hlow
        nlinarith [mul_nonneg hk.le hwj]
      have hv0 : v j = 0 := by
        have h1 : ‖polarPoint s k v‖ = s := by
          rw [e2, hw0, mul_zero, Real.exp_zero, mul_one, eq_div_iff hpos1.ne', ← hc2, sq] at hn
          exact mul_left_cancel₀ hs.ne' hn
        rw [e1] at h1
        have := (mul_eq_left₀ hs.ne').1 h1
        rw [Real.exp_eq_one_iff, mul_eq_zero] at this
        exact this.resolve_left hk.ne'
      have hrn : ∀ u : Space 4, ‖u‖ = 1 → u j = 0 → ‖restPart u‖ = 1 := fun u hu hu0 => by
        have := norm_sq_eq_restPart u
        rw [hu, show u (Fin.last 3) = 0 from hu0] at this
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        linarith
      have hP : ∀ u : Space 4, ‖u‖ = 1 → u j = 0 → polarPoint s k u = s • restPart u :=
        fun u hu hu0 => by
          rw [polarPoint, show u (Fin.last 3) = 0 from hu0, hrn u hu hu0]
          simp
      rw [hP v hv1 hv0, hP w hw1 hw0, norm_smul, hrn v hv1 hv0, Real.norm_of_nonneg hs.le,
        mul_one, ← hc2, div_self (pow_ne_zero 2 hs.ne'), one_smul, ← smul_neg] at heq
      have hru : restPart w = -restPart v := smul_right_injective _ hs.ne' heq
      have hwv : w = -v := by
        ext m
        rcases Fin.eq_self_or_eq_succAbove j m with rfl | ⟨l, rfl⟩
        · simp [hw0, hv0]
        · rw [← restPart_apply, hru]
          simp [restPart_apply, j]
      exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨-1, by rw [hwv]; simp⟩
  refine ⟨i, f, hi, (hfc.isClosedEmbedding hinj).isEmbedding, subset_antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨v, hv, hv1, hvj, hvq⟩ := hrep q
    have hle := hband v hv (hvq.symm ▸ q.2)
    obtain ⟨-, h1, h2⟩ := hnorm v hv1 hvj hle (hrest v hv hle)
    exact ⟨_, ⟨h1, h2⟩, (by show ρ _ = F q; rw [← hvq]; rfl)⟩
  · rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have hxpos : 0 < ‖x‖ := hs.trans_le hx1
    obtain ⟨v, hv, hvD, hvx⟩ := exists_band_preimage hs hk hexp hx1 hx2
    refine ⟨⟨Projectivization.mk ℝ v hv, fun hq => ?_⟩, congrArg ρ hvx⟩
    obtain ⟨h0, hb⟩ := (hchart v hv _).1 hq
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      inv_mul_lt_one₀ (abs_pos.2 h0)] at hb
    exact hb.not_ge hvD
  · ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨v, hv, hv1, hvj, hvq⟩ := hrep q
      have hle := hband v hv (hvq.symm ▸ q.2)
      obtain ⟨h0, hS⟩ := (hchart v hv _).1 (show _ ∈ i '' sphere 0 1 from hvq.symm ▸ hq)
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
        inv_mul_eq_one₀ (abs_ne_zero.2 h0)] at hS
      refine ⟨polarPoint s k v, mem_sphere_zero_iff_norm.2 ?_,
        (by show ρ _ = F q; rw [← hvq]; rfl)⟩
      rw [(hnorm v hv1 hvj hle (hrest v hv hle)).1, ← hexp]
      congr 3
      have h1 := norm_sq_eq_restPart v
      rw [hv1, ← hS, sq_abs] at h1
      rw [← Real.sqrt_inv]
      exact ((Real.sqrt_eq_iff_eq_sq (by positivity) hvj).2 (by linarith)).symm
    · rintro ⟨x, hx, rfl⟩
      have hxn : ‖x‖ = a := mem_sphere_zero_iff_norm.1 hx
      obtain ⟨v, hv, hvD, hvx⟩ := exists_band_preimage hs hk hexp (hxn ▸ ha.le) hxn.le
      have hv' : (Projectivization.mk ℝ v hv : FinRealProjectiveSpace 3) ∈ D := fun hq => by
        obtain ⟨h0, hb⟩ := (hchart v hv _).1 hq
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
          inv_mul_lt_one₀ (abs_pos.2 h0)] at hb
        exact hb.not_ge hvD
      refine ⟨⟨_, hv'⟩, ?_, congrArg ρ hvx⟩
      have hr := hrest v hv hvD
      have he := norm_polarPoint hs k hr
      rw [hvx, hxn, ← hexp] at he
      have hj := mul_left_cancel₀ hk.ne' (Real.exp_injective (mul_left_cancel₀ hs.ne' he))
      have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
      rw [eq_div_iff hvn.ne'] at hj
      have hjpos : 0 < v j := lt_of_lt_of_eq (by positivity) hj
      have h1 := norm_sq_eq_restPart v
      have h2 : v j ^ 2 * 2 = ‖v‖ ^ 2 := by
        rw [← hj, mul_pow, inv_pow, Real.sq_sqrt two_pos.le]
        ring
      refine (hchart v hv _).2 ⟨hjpos.ne', mem_sphere_zero_iff_norm.2 ?_⟩
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hjpos, inv_mul_eq_one₀ hjpos.ne']
      exact (sq_eq_sq₀ hjpos.le (norm_nonneg _)).1 (by linarith)
where
  exists_band_preimage {s k a : ℝ} (hs : 0 < s) (hk : 0 < k)
      (hexp : s * Real.exp (k * (√2)⁻¹) = a) {x : Space 3} (hx1 : s ≤ ‖x‖) (hx2 : ‖x‖ ≤ a) :
      ∃ v : Space 4, v ≠ 0 ∧ |v (Fin.last 3)| ≤ ‖restPart v‖ ∧ polarPoint s k v = x := by
    have hxpos : 0 < ‖x‖ := hs.trans_le hx1
    set τ := Real.log (‖x‖ / s) / k
    have hτ : s * Real.exp (k * τ) = ‖x‖ := by
      rw [show k * τ = Real.log (‖x‖ / s) by simp only [τ]; field_simp,
        Real.exp_log (div_pos hxpos hs)]
      field_simp
    have hτ0 : 0 ≤ τ := div_nonneg (Real.log_nonneg ((one_le_div hs).2 hx1)) hk.le
    have hτ1 : τ ≤ (√2)⁻¹ := by
      have h1 : Real.exp (k * τ) ≤ Real.exp (k * (√2)⁻¹) :=
        le_of_mul_le_mul_left (hτ.trans_le (hx2.trans_eq hexp.symm)) hs
      exact le_of_mul_le_mul_left (Real.exp_le_exp.1 h1) hk
    have hτ2 : τ ^ 2 ≤ 1 / 2 := by
      have := pow_le_pow_left₀ hτ0 hτ1 2
      rwa [inv_pow, Real.sq_sqrt two_pos.le, ← one_div] at this
    set r := √(1 - τ ^ 2)
    have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
    let v : Space 4 := WithLp.toLp 2
      (Fin.insertNth (α := fun _ => ℝ) (Fin.last 3) τ (WithLp.ofLp ((r / ‖x‖) • x)))
    have hvj : v (Fin.last 3) = τ := by
      simp only [v]
      exact Fin.insertNth_apply_same (α := fun _ => ℝ) _ _ _
    have hvr : restPart v = (r / ‖x‖) • x := by
      ext m
      exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) _ _ _ m
    have hrn : ‖restPart v‖ = r := by
      rw [hvr, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hxpos.ne']
    have hv1 : ‖v‖ = 1 := by
      have h1 := norm_sq_eq_restPart v
      rw [hvj, hrn, Real.sq_sqrt (by linarith : 0 ≤ 1 - τ ^ 2)] at h1
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      linarith
    refine ⟨v, fun h0 => by simp [h0] at hv1, ?_, ?_⟩
    · rw [hvj, hrn, abs_of_nonneg hτ0]
      exact Real.le_sqrt_of_sq_le (by linarith)
    · rw [polarPoint, hvj, hv1, div_one, hrn, hvr, hτ, smul_smul, smul_smul]
      conv_rhs => rw [← one_smul ℝ x]
      congr 1
      field_simp

end Antipodal

end Riemannian.Surgery
