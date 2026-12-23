import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthDefs
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Node
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stability

/-!
# The critical points of an inserted birth

A birth adds two critical points, the preimages of `(±1, 0, 0)`. With different signs one of them
has index one and the other one index two, so the genus of the splittings grows by one; with equal
signs both lie on one side and the genus stays.

## Main results

* `IsBirth.isCriticalPoint_iff`: the critical points;
* `IsBirth.isLowCritical_iff`: which of the new ones are low;
* `IsBirth.splittingGenus_eq`: the genus.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

open BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Functions that agree near a point have the same low critical points there and the same sign
of the second derivative. -/
theorem chartHessian_congr {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    chartHessian (𝓡 3) f x = chartHessian (𝓡 3) g x := by
  have h' : f ∘ (extChartAt (𝓡 3) x).symm =ᶠ[𝓝 (extChartAt (𝓡 3) x x)]
      g ∘ (extChartAt (𝓡 3) x).symm :=
    ((continuousAt_extChartAt_symm x).tendsto.eventually (by
      rwa [extChartAt_to_inv x])).mono fun y hy => hy
  exact h'.fderiv.fderiv_eq

/-- A plane on which a diagonal form is positive, from two positive entries. -/
theorem exists_plane_pos {H : Space →L[ℝ] Space →L[ℝ] ℝ} {T : Space ≃L[ℝ] Space} {d : Fin 3 → ℝ}
    (hH : ∀ v, H v v = ∑ l, d l * T v l ^ 2) {i j : Fin 3} (hij : i ≠ j) (hi : 0 < d i)
    (hj : 0 < d j) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space, ∀ v, v ≠ 0 → 0 < H (L v) (L v) := by
  refine ⟨(T.symm : Space →L[ℝ] Space).comp
    ((EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single i (1 : ℝ)) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single j (1 : ℝ))),
    fun v hv => ?_⟩
  rw [hH]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have key : ∑ l, d l * (v 0 * (EuclideanSpace.single i (1 : ℝ)) l +
      v 1 * (EuclideanSpace.single j (1 : ℝ)) l) ^ 2 = d i * v 0 ^ 2 + d j * v 1 ^ 2 := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [Fin.sum_univ_three]; ring)
      | simp [Fin.sum_univ_three]
  rw [key]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h
    exact hv (by ext l; fin_cases l <;> simp [h.1, h.2])
  rcases hne with h | h <;> positivity

/-- A diagonal form without zero entries is positive on a plane exactly if two entries are
positive. -/
theorem exists_plane_pos_iff {H : Space →L[ℝ] Space →L[ℝ] ℝ} {T : Space ≃L[ℝ] Space}
    {d : Fin 3 → ℝ} (hH : ∀ v, H v v = ∑ l, d l * T v l ^ 2) (hd : ∀ l, d l ≠ 0) :
    (∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space, ∀ v, v ≠ 0 → 0 < H (L v) (L v)) ↔
      ∃ i j, i ≠ j ∧ 0 < d i ∧ 0 < d j := by
  refine ⟨fun ⟨L, hL⟩ => by_contra fun hno => ?_,
    fun ⟨i, j, hij, hi, hj⟩ => exists_plane_pos hH hij hi hj⟩
  push Not at hno
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin 3, i ≠ j ∧ 0 < -d i ∧ 0 < -d j := by
    have hneg : ∀ l, ¬0 < d l → 0 < -d l := fun l hl =>
      neg_pos.2 ((not_lt.1 hl).lt_of_ne (hd l))
    by_cases h0 : 0 < d 0
    · exact ⟨1, 2, by decide, hneg 1 fun h1 => (hno 0 1 (by decide) h0).not_gt h1,
        hneg 2 fun h2 => (hno 0 2 (by decide) h0).not_gt h2⟩
    · by_cases h1 : 0 < d 1
      · exact ⟨0, 2, by decide, hneg 0 h0, hneg 2 fun h2 => (hno 1 2 (by decide) h1).not_gt h2⟩
      · exact ⟨0, 1, by decide, hneg 0 h0, hneg 1 h1⟩
  obtain ⟨N, hN⟩ := exists_plane_pos (H := -H) (T := T) (d := fun l => -d l)
    (fun v => by simp [hH, Finset.sum_neg_distrib]) hij hi hj
  exact not_pos_of_neg_on_plane hL fun v hv => by simpa using hN v hv

variable [IsManifold (𝓡 3) ∞ M] {G G' : M → ℝ} {s s' a c : ℝ}
  {ψ : OpenPartialHomeomorph M Space} {x : M}

namespace IsBirth

variable (h : IsBirth G G' s s' a c ψ)
include h

omit [IsManifold (𝓡 3) ∞ M] in
/-- The preimage of the ball of radius `46` is closed. -/
theorem isClosed_core [T2Space M] : IsClosed (ψ.symm '' closedBall 0 46) :=
  ((isCompact_closedBall (0 : Space) 46).image_of_continuousOn (ψ.continuousOn_symm.mono
    ((closedBall_subset_closedBall (by norm_num)).trans h.closedBall_subset))).isClosed

omit [IsManifold (𝓡 3) ∞ M] in
/-- Near a point outside the closed ball of radius `46` the two functions agree. -/
theorem eventuallyEq [T2Space M] (hx : x ∉ ψ.symm '' closedBall 0 46) : G' =ᶠ[𝓝 x] G := by
  filter_upwards [h.isClosed_core.isOpen_compl.mem_nhds hx] with y hy
  exact h.eq_of_notMem fun hy' => hy ⟨ψ y, ball_subset_closedBall hy'.2, ψ.left_inv hy'.1⟩

/-- In the chart the function without critical points has none. -/
theorem not_isCriticalPoint (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (hx : x ∈ ψ.source) :
    ¬IsCriticalPoint (𝓡 3) G x := by
  rw [isCriticalPoint_iff_fderiv_extend_eq_zero h.mem_atlas hx
    BoundarylessManifold.isInteriorPoint
    (hG.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt]
  intro h0
  have hev : G ∘ (ψ.extend (𝓡 3)).symm =ᶠ[𝓝 (ψ x)] fun y => a * flat s s' y + c :=
    (ψ.open_target.eventually_mem (ψ.map_source hx)).mono fun y hy => by
      simp [h.eq_flat _ (ψ.map_target hy), ψ.right_inv hy]
  have hd : DifferentiableAt ℝ (flat s s') (ψ x) := (contDiff_flat s s').differentiable (by simp) _
  have e1 : HasDerivAt (fun r : ℝ => flat s s' (ψ x + r • EuclideanSpace.single (0 : Fin 3) 1))
      (ψ x 0 ^ 2 + 1) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => (ψ x 0 + r) ^ 3 / 3 + (ψ x 0 + r) +
        (s * ψ x 1 ^ 2 + s' * ψ x 2 ^ 2)) ((3 : ℕ) * (ψ x 0 + 0) ^ 2 * 1 / 3 + 1) 0 :=
      (((((hasDerivAt_id (0 : ℝ)).const_add (ψ x 0)).pow 3).div_const 3).add
        ((hasDerivAt_id (0 : ℝ)).const_add (ψ x 0))).add_const _
    simpa [flat] using h1
  have e2 := (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add
      (ψ x)) (by simp))
  have e3 := e1.unique e2
  simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply, modelWithCornersSelf_coe,
    id_eq] at h0
  rw [hev.fderiv_eq, fderiv_fun_add (hd.const_mul a) (differentiableAt_const c),
    fderiv_const_mul hd] at h0
  have h4 := DFunLike.congr_fun h0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  simp only [fderiv_fun_const, Pi.zero_apply, add_zero, smul_apply, zero_apply, smul_eq_mul,
    mul_eq_zero, h.scale_pos.ne', false_or] at h4
  simp only [one_smul] at e3
  rw [h4] at e3
  nlinarith

/-- In the chart the critical points of the function with a birth are the two points. -/
theorem isCriticalPoint_iff (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G') (hx : x ∈ ψ.source) :
    IsCriticalPoint (𝓡 3) G' x ↔ ψ x = axisPoint 1 ∨ ψ x = axisPoint (-1) := by
  rw [isCriticalPoint_iff_fderiv_extend_eq_zero h.mem_atlas hx
    BoundarylessManifold.isInteriorPoint
    (hG'.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt]
  have hev : G' ∘ (ψ.extend (𝓡 3)).symm =ᶠ[𝓝 (ψ x)] fun y => a * height s s' 0 y + c :=
    (ψ.open_target.eventually_mem (ψ.map_source hx)).mono fun y hy => by
      simp [h.eq_height _ (ψ.map_target hy), ψ.right_inv hy]
  have hd : DifferentiableAt ℝ (height s s' 0) (ψ x) :=
    (contDiff_height s s' 0).differentiable (by simp) _
  simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply, modelWithCornersSelf_coe,
    id_eq]
  rw [hev.fderiv_eq, fderiv_fun_add (hd.const_mul a) (differentiableAt_const c),
    fderiv_const_mul hd]
  simp only [fderiv_fun_const, Pi.zero_apply, add_zero, smul_eq_zero, h.scale_pos.ne', false_or]
  refine ⟨fun h0 => by_contra fun hne => ?_, ?_⟩
  · push Not at hne
    have := fderiv_height_field_pos h.sq h.sq' (left_mem_Icc.2 zero_le_one) hne.1 hne.2
    simp [h0] at this
  · rintro (e | e) <;> rw [e]
    exacts [(fderiv_height_point s s' 0 (one_pow 2)).1,
      (fderiv_height_point s s' 0 (by norm_num)).1]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The point of the birth over `(u, 0, 0)`, `u = ±1`, is in the chart. -/
theorem axisPoint_mem_target {u : ℝ} (hu : u ^ 2 = 1) : axisPoint u ∈ ψ.target := by
  refine h.closedBall_subset (mem_closedBall_zero_iff.2 ?_)
  have : ‖axisPoint u‖ ^ 2 = 1 := by
    simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu]
  nlinarith [norm_nonneg (axisPoint u)]

/-- The second derivative at a new critical point is diagonal in some coordinates. -/
theorem exists_chartHessian_eq (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G') {u : ℝ} (hu : u ^ 2 = 1) :
    IsCriticalPoint (𝓡 3) G' (ψ.symm (axisPoint u)) ∧ ∃ T : Space ≃L[ℝ] Space, ∀ v,
      chartHessian (𝓡 3) G' (ψ.symm (axisPoint u)) v v =
        ∑ l, ![2 * a * u, 2 * a * s, 2 * a * s'] l * T v l ^ 2 := by
  set p := ψ.symm (axisPoint u)
  have ht := h.axisPoint_mem_target hu
  have hp : p ∈ ψ.source := ψ.map_target ht
  have hψp : ψ p = axisPoint u := ψ.right_inv ht
  have hc : IsCriticalPoint (𝓡 3) G' p := (h.isCriticalPoint_iff hG' hp).2 (by
    rw [hψp]
    rcases sq_eq_one_iff.1 hu with rfl | rfl <;> simp)
  obtain ⟨T, hT⟩ := exists_chartHessian_eq_of_mem_maximalAtlas h.mem_atlas hp
    (hG'.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt hc
  have hev : fderiv ℝ (G' ∘ ψ.symm) =ᶠ[𝓝 (ψ p)] fun y => a • fderiv ℝ (height s s' 0) y := by
    filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hp)] with y hy
    have hev' : G' ∘ ψ.symm =ᶠ[𝓝 y] fun y => a * height s s' 0 y + c :=
      (ψ.open_target.eventually_mem hy).mono fun z hz => by
        simp [h.eq_height _ (ψ.map_target hz), ψ.right_inv hz]
    have hd : DifferentiableAt ℝ (height s s' 0) y :=
      (contDiff_height s s' 0).differentiable (by simp) _
    rw [hev'.fderiv_eq, fderiv_fun_add (hd.const_mul a) (differentiableAt_const c),
      fderiv_const_mul hd]
    simp
  refine ⟨hc, T, fun v => ?_⟩
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (height s s' 0)) (axisPoint u) :=
    (((contDiff_height s s' 0).fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _
  have hda : fderiv ℝ (fun y => a • fderiv ℝ (height s s' 0) y) (axisPoint u) =
      a • fderiv ℝ (fderiv ℝ (height s s' 0)) (axisPoint u) := (hd2.hasFDerivAt.const_smul a).fderiv
  rw [hT, hev.fderiv_eq, hψp, hda, smul_apply, smul_apply,
    (fderiv_height_point s s' 0 hu).2, Fin.sum_univ_three]
  simp
  ring

/-- A new critical point is low exactly if two of the three signs are positive. -/
theorem isLowCritical_iff (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G') {u : ℝ} (hu : u ^ 2 = 1) :
    IsLowCritical G' (ψ.symm (axisPoint u)) ↔ 0 < u + s + s' := by
  obtain ⟨hc, T, hT⟩ := h.exists_chartHessian_eq hG' hu
  have ha := h.scale_pos
  simp only [IsLowCritical, hc, true_and]
  have hne : ∀ l : Fin 3, ![2 * a * u, 2 * a * s, 2 * a * s'] l ≠ 0 := fun l => by
    rcases sq_eq_one_iff.1 hu with rfl | rfl <;> rcases sq_eq_one_iff.1 h.sq with rfl | rfl <;>
      rcases sq_eq_one_iff.1 h.sq' with rfl | rfl <;> fin_cases l <;> simp [ha.ne']
  rw [exists_plane_pos_iff hT hne]
  rcases sq_eq_one_iff.1 hu with rfl | rfl <;> rcases sq_eq_one_iff.1 h.sq with rfl | rfl <;>
    rcases sq_eq_one_iff.1 h.sq' with rfl | rfl <;>
    simp [Fin.exists_fin_succ, ha] <;> norm_num <;> linarith

/-- A new critical point is a minimum exactly if all three signs are positive. -/
theorem forall_pos_iff (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G') {u : ℝ} (hu : u ^ 2 = 1) :
    (∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) G' (ψ.symm (axisPoint u)) v v) ↔ 3 ≤ u + s + s' := by
  obtain ⟨-, T, hT⟩ := h.exists_chartHessian_eq hG' hu
  have ha := h.scale_pos
  refine ⟨fun hp => ?_, fun h3 v hv => ?_⟩
  · have key : ∀ l : Fin 3, 0 < ![2 * a * u, 2 * a * s, 2 * a * s'] l := fun l => by
      have := hp (T.symm (EuclideanSpace.single l 1)) fun e => by
        simpa using congrArg (fun w : Space => w l) (congrArg T e)
      rw [hT, Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp)] at this
      simpa using this
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    simp at k0 k1 k2
    rcases sq_eq_one_iff.1 hu with rfl | rfl <;> rcases sq_eq_one_iff.1 h.sq with rfl | rfl <;>
      rcases sq_eq_one_iff.1 h.sq' with rfl | rfl <;> linarith
  · rcases sq_eq_one_iff.1 hu with rfl | rfl <;> rcases sq_eq_one_iff.1 h.sq with rfl | rfl <;>
      rcases sq_eq_one_iff.1 h.sq' with rfl | rfl <;> norm_num at h3
    rw [hT]
    have hn : ‖T v‖ ^ 2 ≠ 0 := by simp [hv]
    have hpos : 0 < ‖T v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) hn.symm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hpos
    simp [Fin.sum_univ_three] at hpos ⊢
    nlinarith

variable [T2Space M] (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G')
include hG hG'

omit hG in
/-- A critical point of the function with a birth is one of the two points or an old one. -/
theorem eq_or_of_isCriticalPoint (hx : IsCriticalPoint (𝓡 3) G' x) :
    x = ψ.symm (axisPoint 1) ∨ x = ψ.symm (axisPoint (-1)) ∨
      x ∉ ψ.source ∧ G' =ᶠ[𝓝 x] G ∧ IsCriticalPoint (𝓡 3) G x := by
  by_cases hxs : x ∈ ψ.source
  · rcases (h.isCriticalPoint_iff hG' hxs).1 hx with e | e
    exacts [.inl (by rw [← e, ψ.left_inv hxs]), .inr (.inl (by rw [← e, ψ.left_inv hxs]))]
  · have hev : G' =ᶠ[𝓝 x] G := h.eventuallyEq fun ⟨y, hy, hyx⟩ =>
      hxs (hyx ▸ ψ.map_target (h.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy)))
    exact .inr (.inr ⟨hxs, hev, (isCriticalPoint_iff_of_eventuallyEq hev).1 hx⟩)

omit hG' in
/-- An old critical point is critical for the function with a birth, and outside the chart. -/
theorem isCriticalPoint_of_old (hx : IsCriticalPoint (𝓡 3) G x) :
    x ∉ ψ.source ∧ G' =ᶠ[𝓝 x] G ∧ IsCriticalPoint (𝓡 3) G' x := by
  have hxs : x ∉ ψ.source := fun hxs => h.not_isCriticalPoint hG hxs hx
  have hev : G' =ᶠ[𝓝 x] G := h.eventuallyEq fun ⟨y, hy, hyx⟩ =>
    hxs (hyx ▸ ψ.map_target (h.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy)))
  exact ⟨hxs, hev, (isCriticalPoint_iff_of_eventuallyEq hev).2 hx⟩

/-- A set of critical points cut out by the second derivative. -/
theorem setOf_critical_eq (P : (Space →L[ℝ] Space →L[ℝ] ℝ) → Prop) :
    {p | IsCriticalPoint (𝓡 3) G' p ∧ P (chartHessian (𝓡 3) G' p)} =
      {p | IsCriticalPoint (𝓡 3) G p ∧ P (chartHessian (𝓡 3) G p)} ∪
        {p | (p = ψ.symm (axisPoint 1) ∨ p = ψ.symm (axisPoint (-1))) ∧
          P (chartHessian (𝓡 3) G' p)} := by
  ext p
  refine ⟨fun ⟨hp, hP⟩ => ?_, ?_⟩
  · rcases h.eq_or_of_isCriticalPoint hG' hp with e | e | ⟨-, hev, hc⟩
    exacts [.inr ⟨.inl e, hP⟩, .inr ⟨.inr e, hP⟩, .inl ⟨hc, chartHessian_congr hev ▸ hP⟩]
  · rintro (⟨hp, hP⟩ | ⟨rfl | rfl, hP⟩)
    · obtain ⟨-, hev, hc⟩ := h.isCriticalPoint_of_old hG hp
      exact ⟨hc, (chartHessian_congr hev).symm ▸ hP⟩
    exacts [⟨(h.exists_chartHessian_eq hG' (one_pow 2)).1, hP⟩,
      ⟨(h.exists_chartHessian_eq hG' (by norm_num)).1, hP⟩]

/-- The count of such critical points. -/
theorem ncard_setOf_critical_eq [CompactSpace M] (hm : IsMorseFunction (𝓡 3) G)
    (P : (Space →L[ℝ] Space →L[ℝ] ℝ) → Prop) :
    {p | IsCriticalPoint (𝓡 3) G' p ∧ P (chartHessian (𝓡 3) G' p)}.ncard =
      {p | IsCriticalPoint (𝓡 3) G p ∧ P (chartHessian (𝓡 3) G p)}.ncard +
        {p | (p = ψ.symm (axisPoint 1) ∨ p = ψ.symm (axisPoint (-1))) ∧
          P (chartHessian (𝓡 3) G' p)}.ncard := by
  rw [h.setOf_critical_eq hG hG' P, ncard_union_eq (disjoint_left.2 ?_)
    (hm.finite_setOf_isCriticalPoint.subset fun _ hp => hp.1)
    (((finite_singleton _).insert _).subset fun _ hp => hp.1)]
  rintro p ⟨hp, -⟩ ⟨rfl | rfl, -⟩
  exacts [(h.isCriticalPoint_of_old hG hp).1 (ψ.map_target (h.axisPoint_mem_target (one_pow 2))),
    (h.isCriticalPoint_of_old hG hp).1 (ψ.map_target (h.axisPoint_mem_target (by norm_num)))]

/-- The genus of a birth: one more for different signs, the same for equal ones. -/
theorem splittingGenus_eq [CompactSpace M] (hm : IsMorseFunction (𝓡 3) G) :
    splittingGenus G' = splittingGenus G + if s = s' then 0 else 1 := by
  classical
  set p := ψ.symm (axisPoint 1)
  set q := ψ.symm (axisPoint (-1))
  have hpq : p ≠ q := fun e => by
    have := congrArg (fun y : Space => y 0) (ψ.symm.injOn (h.axisPoint_mem_target (one_pow 2))
      (h.axisPoint_mem_target (by norm_num)) e)
    norm_num [axisPoint] at this
  have hlow : ∀ f : M → ℝ, {x | IsLowCritical f x} = {x | IsCriticalPoint (𝓡 3) f x ∧
      ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space, ∀ v, v ≠ 0 →
        0 < chartHessian (𝓡 3) f x (L v) (L v)} := fun f => rfl
  simp only [splittingGenus, hlow]
  rw [h.ncard_setOf_critical_eq hG hG' hm (fun H => ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space,
      ∀ v, v ≠ 0 → 0 < H (L v) (L v)),
    h.ncard_setOf_critical_eq hG hG' hm
      (fun H => ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → 0 < H v v)]
  have l1 := h.isLowCritical_iff hG' (one_pow 2)
  have l2 := h.isLowCritical_iff hG' (show (-1 : ℝ) ^ 2 = 1 by norm_num)
  have m1 := h.forall_pos_iff hG' (one_pow 2)
  have m2 := h.forall_pos_iff hG' (show (-1 : ℝ) ^ 2 = 1 by norm_num)
  simp only [IsLowCritical, (h.exists_chartHessian_eq hG' (one_pow 2)).1,
    (h.exists_chartHessian_eq hG' (show (-1 : ℝ) ^ 2 = 1 by norm_num)).1, true_and] at l1 l2
  have key : ∀ P : M → Prop, {x | (x = p ∨ x = q) ∧ P x}.ncard =
      (if P p then 1 else 0) + (if P q then 1 else 0) := fun P => by
    by_cases hp : P p <;> by_cases hq : P q
    · rw [show {x | (x = p ∨ x = q) ∧ P x} = {p, q} by ext x; simp; aesop, ncard_pair hpq]
      simp [hp, hq]
    · rw [show {x | (x = p ∨ x = q) ∧ P x} = {p} by ext x; simp; aesop, ncard_singleton]
      simp [hp, hq]
    · rw [show {x | (x = p ∨ x = q) ∧ P x} = {q} by ext x; simp; aesop, ncard_singleton]
      simp [hp, hq]
    · rw [show {x | (x = p ∨ x = q) ∧ P x} = ∅ by ext x; simp; aesop, ncard_empty]
      simp [hp, hq]
  rw [key, key, if_congr l1 rfl rfl, if_congr l2 rfl rfl, if_congr m1 rfl rfl,
    if_congr m2 rfl rfl]
  rcases sq_eq_one_iff.1 h.sq with rfl | rfl <;> rcases sq_eq_one_iff.1 h.sq' with rfl | rfl <;>
    norm_num <;> omega

end IsBirth

end Canon
