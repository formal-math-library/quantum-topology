import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBall

/-!
# Handles on a ball of a flow

The weights of the tubes of boxes on a ball of a flow are smooth, the ball stretched by them and
the handles of the boxes are disjointly glued along the radial collars of the tubes, and together
they fill the orbits after the ball and the cocores of the boxes.

## Main results

* `Canon.FlowHandle.IsFlowTubes.contMDiffAt_totalWeight`, `handle_of_one_lt`, `handle_injective`,
  `handle_notMem`, `image_union_handles`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.FlowHandle

open SpinBall RokhlinTrace

theorem expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  rcases le_or_gt x 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]; exact zero_le_one
  · rw [expNegInvGlue, if_neg h.not_ge]
    exact Real.exp_le_one_iff.2 (by simp [h.le])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {J : Type*}
  {V : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {Z : Set SphereThree} {B : Set (EuclideanSpace ℝ (Fin 4))}
  {Ψ : EuclideanSpace ℝ (Fin 4) → M} {κ : SphereThree → M} {c : J → E × F → M}
  {foot : J → E × F → SphereThree}

namespace IsFlowTubes

section Feet

variable (T : IsFlowTubes φ Z B Ψ κ c foot)
include T

omit [IsManifold (𝓡 4) ∞ M] in
/-- Off the cocore a box point lies on the orbit of its foot. -/
theorem box_eq_orbit {j : J} {q : E × F} (hq : q ∈ boxDomain) (hx : q.1 ≠ 0)
    (hm : ‖q.1‖ * ‖q.2‖ < 2) :
    foot j (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2) ∉ Z ∧
      c j q = φ (-Real.log ‖q.1‖) (κ (foot j (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2))) := by
  have hX : 0 < ‖q.1‖ := norm_pos_iff.2 hx
  have hu : ‖‖q.1‖⁻¹ • q.1‖ = 1 := norm_smul_inv_norm hx
  have hw : ‖‖q.1‖ • q.2‖ < 2 := by rwa [norm_smul, norm_norm]
  refine ⟨T.foot_notMem j _ _ hu hw, ?_⟩
  have e : boxFlow (-Real.log ‖q.1‖) (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2) = q := by
    simp [Real.exp_neg, Real.exp_log hX, smul_smul, hX.ne']
  rw [T.section_foot j _ _ hu hw,
    (T.isFlowBox j).flow_eq _ (show _ ∈ boxDomain from ⟨by rw [hu]; exact one_lt_two, hw⟩) _
      (e.symm ▸ hq), e]

omit [IsManifold (𝓡 4) ∞ M] in
theorem footWeight_foot (j : J) {u : E} {w : F} (hu : ‖u‖ = 1) (hw : ‖w‖ < 2) :
    footWeight (c j) κ (foot j (u, w)) = expNegInvGlue (1 - ‖w‖ ^ 2) := by
  have hd : (u, w) ∈ boxDomain := ⟨by rw [hu]; exact one_lt_two, hw⟩
  rw [footWeight, T.section_foot j u w hu hw, indicator_of_mem (mem_image_of_mem _ hd),
    (T.isFlowBox j).injOn.leftInvOn_invFunOn hd]

omit [IsManifold (𝓡 4) ∞ M] in
theorem footWeight_foot_of_ne {i j : J} (hij : i ≠ j) {u : E} {w : F} (hu : ‖u‖ = 1)
    (hw : ‖w‖ < 2) : footWeight (c i) κ (foot j (u, w)) = 0 := by
  refine indicator_of_notMem (fun hm => disjoint_left.1 (T.disjoint hij) hm ?_) _
  rw [T.section_foot j u w hu hw]
  exact mem_image_of_mem _ ⟨by rw [hu]; exact one_lt_two, hw⟩

omit [IsManifold (𝓡 4) ∞ M] in
theorem totalWeight_foot [Fintype J] (j : J) {u : E} {w : F} (hu : ‖u‖ = 1) (hw : ‖w‖ < 2) :
    totalWeight c κ (foot j (u, w)) = expNegInvGlue (1 - ‖w‖ ^ 2) := by
  rw [totalWeight, Finset.sum_eq_single j
    (fun i _ hij => T.footWeight_foot_of_ne hij hu hw) (by simp), T.footWeight_foot j hu hw]

end Feet

section Weight

variable (hφ : IsFlowOf φ V) (h : IsFlowBall φ Z B Ψ κ) (T : IsFlowTubes φ Z B Ψ κ c foot)
include hφ T

/-- The orbit of an extended box point off the cocore is that of its foot. -/
theorem boxExtend_eq_orbit {j : J} {q : E × F} (hq : q ∈ boxOrbits) (hx : q.1 ≠ 0) :
    foot j (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2) ∉ Z ∧
      boxExtend φ (c j) q =
        φ (-Real.log ‖q.1‖) (κ (foot j (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2))) := by
  have hX : 0 < ‖q.1‖ := norm_pos_iff.2 hx
  have hu : ‖‖q.1‖⁻¹ • q.1‖ = 1 := norm_smul_inv_norm hx
  have hw : ‖‖q.1‖ • q.2‖ < 2 := by
    rw [norm_smul, norm_norm]; exact lt_trans hq one_lt_two
  refine ⟨T.foot_notMem j _ _ hu hw, ?_⟩
  have e : boxFlow (- -Real.log ‖q.1‖) q = (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2) := by
    simp [Real.exp_neg, Real.exp_log hX]
  rw [(T.isFlowBox j).boxExtend_eq hφ hq (t := -Real.log ‖q.1‖)
    (e ▸ show _ ∈ boxDomain from ⟨by rw [hu]; exact one_lt_two, hw⟩), e, T.section_foot j _ _ hu hw]

/-- The cocores meet neither the ball nor the orbits of the section. -/
theorem boxExtend_zero_notMem (j : J) (y : F) :
    (∀ x ∈ B, boxExtend φ (c j) (0, y) ≠ Ψ x) ∧
      ∀ p ∉ Z, ∀ t, boxExtend φ (c j) (0, y) ≠ φ t (κ p) := by
  have hq : ((0 : E), y) ∈ boxOrbits := by simp [boxOrbits]
  have hy : ‖Real.exp (-boxShift ((0 : E), y)) • y‖ < 2 :=
    (boxFlow_boxShift_mem hq).2
  have e : boxExtend φ (c j) (0, y) =
      φ (boxShift ((0 : E), y)) (c j (0, Real.exp (-boxShift ((0 : E), y)) • y)) := by
    simp [boxExtend]
  rw [e]
  refine ⟨fun x hx he => T.cocore j _ hy _ (.inl ⟨x, hx, he.symm⟩), fun p hp t he => ?_⟩
  refine T.cocore j _ hy (boxShift ((0 : E), y) - t) (.inr ⟨p, hp, ?_⟩)
  rw [sub_eq_neg_add, hφ.map_add, he, hφ.neg_apply]

include h

/-- The feet of a box and the point of the section with positive weight. -/
theorem exists_foot_of_footWeight {j : J} {p : SphereThree} (hp : p ∉ Z)
    (he : footWeight (c j) κ p ≠ 0) :
    ∃ u w, ‖u‖ = 1 ∧ ‖w‖ < 1 ∧ foot j (u, w) = p := by
  have hmem : κ p ∈ c j '' boxDomain := mem_of_indicator_ne_zero he
  rw [footWeight, indicator_of_mem hmem] at he
  set q := invFunOn (c j) boxDomain (κ p)
  have hqd : q ∈ boxDomain := invFunOn_mem hmem
  have hqe : c j q = κ p := invFunOn_eq hmem
  have hy : ‖q.2‖ < 1 := by
    by_contra hn
    exact he (expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (one_le_pow₀ (not_lt.1 hn))))
  by_cases hx : q.1 = 0
  · refine absurd ?_ (T.cocore j q.2 (hy.trans one_lt_two) 0)
    rw [hφ.map_zero, ← hx, hqe]
    exact .inr ⟨p, hp, rfl⟩
  obtain ⟨hZ, he'⟩ := T.box_eq_orbit hqd hx (by nlinarith [norm_nonneg q.1, norm_nonneg q.2, hqd.1])
  rw [hqe] at he'
  obtain ⟨ht, hp'⟩ := Prod.ext_iff.1 (h.injOn_orbit (mk_mem_prod (mem_univ 0) hp)
    (mk_mem_prod (mem_univ _) hZ) (by simp only [orbitMap, hφ.map_zero]; exact he'))
  have hX : ‖q.1‖ = 1 :=
    Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 hx) (by simpa using ht.symm)
  exact ⟨q.1, q.2, hX, hy, by simpa [hX] using hp'.symm⟩

theorem exists_foot_of_totalWeight [Fintype J] {p : SphereThree} (hp : p ∉ Z)
    (he : totalWeight c κ p ≠ 0) :
    ∃ j u w, ‖u‖ = 1 ∧ ‖w‖ < 1 ∧ foot j (u, w) = p := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  obtain ⟨u, w, h1, h2, h3⟩ := T.exists_foot_of_footWeight hφ h hp hj
  exact ⟨j, u, w, h1, h2, h3⟩

theorem totalWeight_mem_Icc [Fintype J] {p : SphereThree} (hp : p ∉ Z) :
    totalWeight c κ p ∈ Icc (0 : ℝ) 1 := by
  by_cases he : totalWeight c κ p = 0
  · simp [he]
  obtain ⟨j, u, w, hu, hw, rfl⟩ := T.exists_foot_of_totalWeight hφ h hp he
  rw [T.totalWeight_foot j hu (hw.trans one_lt_two)]
  exact ⟨expNegInvGlue.nonneg _, expNegInvGlue_le_one _⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem contMDiffAt_footWeight (j : J) {p : SphereThree} (hp : p ∉ Z) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (footWeight (c j) κ) p := by
  have hκ : ContMDiffAt (𝓡 3) (𝓡 4) ∞ κ p := h.contMDiffAt_section hφ.map_zero hp
  have : Nonempty M := ⟨κ p⟩
  let P := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (f := c j) (U := boxDomain)
    (fun q : boxDomain => (T.isFlowBox j).isLocalDiffeomorphAt q q.2) (T.isFlowBox j).injOn
    isOpen_boxDomain
  have hopen : IsOpen (c j '' boxDomain) := P.open_target
  by_cases hm : κ p ∈ c j '' boxDomain
  · have hinv : ContMDiffAt (𝓡 4) 𝓘(ℝ, E × F) ∞ (invFunOn (c j) boxDomain) (κ p) :=
      P.contMDiffOn_invFun.contMDiffAt (hopen.mem_nhds hm)
    have hg : ContDiff ℝ ∞ fun q : E × F => expNegInvGlue (1 - ‖q.2‖ ^ 2) :=
      expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_snd.norm_sq ℝ))
    refine ((hg.contMDiff.contMDiffAt.comp _ hinv).comp p hκ).congr_of_eventuallyEq ?_
    filter_upwards [hκ.continuousAt.preimage_mem_nhds (hopen.mem_nhds hm)] with r hr
    show (c j '' boxDomain).indicator _ (κ r) = _
    rw [indicator_of_mem (show κ r ∈ c j '' boxDomain from hr)]
    rfl
  -- the feet with closed parameters form a closed set
  have : Nonempty (ℝ × SphereThree) := ⟨(0, p)⟩
  let O := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (f := orbitMap φ κ)
    (U := univ ×ˢ Zᶜ) (fun q : (univ ×ˢ Zᶜ : Set (ℝ × SphereThree)) =>
      h.isLocalDiffeomorphAt_orbit q.1.2 q.2.2 q.1.1) h.injOn_orbit
    (isOpen_univ.prod h.isClosed.isOpen_compl)
  set S := sphere (0 : E) 1 ×ˢ closedBall (0 : F) 1
  have hS : IsCompact S := by
    have := FiniteDimensional.proper ℝ E
    have := FiniteDimensional.proper ℝ F
    exact (isCompact_sphere 0 1).prod (isCompact_closedBall 0 1)
  have hSd : ∀ q ∈ S, ‖q.1‖ = 1 ∧ ‖q.2‖ < 2 := fun q hq =>
    ⟨mem_sphere_zero_iff_norm.1 hq.1, (mem_closedBall_zero_iff.1 hq.2).trans_lt one_lt_two⟩
  have hfoot : ∀ q ∈ S, (invFunOn (orbitMap φ κ) (univ ×ˢ Zᶜ) (c j q)).2 = foot j q :=
      fun q hq => by
    obtain ⟨h1, h2⟩ := hSd q hq
    rw [← T.section_foot j q.1 q.2 h1 h2, ← hφ.map_zero (κ (foot j (q.1, q.2)))]
    exact congrArg Prod.snd (h.injOn_orbit.leftInvOn_invFunOn
      (show ((0 : ℝ), foot j (q.1, q.2)) ∈ univ ×ˢ Zᶜ from
        ⟨mem_univ _, T.foot_notMem j _ _ h1 h2⟩))
  have hKc : IsCompact (foot j '' S) := by
    refine hS.image_of_continuousOn (ContinuousOn.congr ?_ fun q hq => (hfoot q hq).symm)
    refine continuous_snd.comp_continuousOn
        (ContinuousOn.comp O.contMDiffOn_invFun.continuousOn ?_ ?_)
    · intro q hq
      obtain ⟨h1, h2⟩ := hSd q hq
      exact ((T.isFlowBox j).isLocalDiffeomorphAt q
        ⟨by rw [h1]; exact one_lt_two, h2⟩).contMDiffAt.continuousAt.continuousWithinAt
    · intro q hq
      obtain ⟨h1, h2⟩ := hSd q hq
      exact ⟨(0, foot j (q.1, q.2)), ⟨mem_univ _, T.foot_notMem j _ _ h1 h2⟩, by
        simp only [orbitMap, hφ.map_zero]; exact T.section_foot j _ _ h1 h2⟩
  have hnot : p ∉ foot j '' S := by
    rintro ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := hSd q hq
    exact hm ⟨q, ⟨by rw [h1]; exact one_lt_two, h2⟩, (T.section_foot j _ _ h1 h2).symm⟩
  refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hnot,
    h.isClosed.isOpen_compl.mem_nhds hp] with r hr hrZ
  by_contra hne
  obtain ⟨u, w, hu, hw, rfl⟩ := T.exists_foot_of_footWeight hφ h hrZ hne
  exact hr ⟨(u, w), ⟨mem_sphere_zero_iff_norm.2 hu, mem_closedBall_zero_iff.2 hw.le⟩, rfl⟩

theorem contMDiffAt_totalWeight [Fintype J] {p : SphereThree} (hp : p ∉ Z) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (totalWeight c κ) p :=
  contMDiffAt_finsetSum fun j _ => T.contMDiffAt_footWeight hφ h j hp

end Weight

section Handles

variable (hφ : IsFlowOf φ V) (h : IsFlowBall φ Z B Ψ κ) (T : IsFlowTubes φ Z B Ψ κ c foot)
include hφ h T

/-- Different points of the extended boxes are different. -/
theorem boxExtend_injective {i j : J} {q q' : E × F} (hq : q ∈ boxOrbits) (hq' : q' ∈ boxOrbits)
    (he : boxExtend φ (c i) q = boxExtend φ (c j) q') : i = j ∧ q = q' := by
  have side : ∀ {i j : J} {u u' : E} {w w' : F}, ‖u‖ = 1 → ‖u'‖ = 1 → ‖w‖ < 2 → ‖w'‖ < 2 →
      c i (u, w) = c j (u', w') → i = j ∧ u = u' ∧ w = w' := by
    intro i j u u' w w' hu hu' hw hw' hc
    have hd : (u, w) ∈ boxDomain := ⟨by rw [hu]; exact one_lt_two, hw⟩
    have hd' : (u', w') ∈ boxDomain := ⟨by rw [hu']; exact one_lt_two, hw'⟩
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (T.disjoint hij) ⟨_, hd, rfl⟩ ⟨_, hd', hc.symm⟩
    exact ⟨rfl, Prod.ext_iff.1 ((T.isFlowBox i).injOn hd hd' hc)⟩
  by_cases hx : q.1 = 0 <;> by_cases hx' : q'.1 = 0
  · -- on the cocores: flow back into the boxes
    set t := ‖q.2‖ + ‖q'.2‖ with ht
    have hb : ∀ z : E × F, z.1 = 0 → ‖z.2‖ ≤ t → boxFlow (-t) z ∈ boxDomain := by
      intro z hz hzt
      refine ⟨by simp [hz], ?_⟩
      show ‖Real.exp (-t) • z.2‖ < 2
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
        inv_mul_lt_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp t, norm_nonneg q.2, norm_nonneg q'.2]
    have h1 := hb q hx (le_add_of_nonneg_right (norm_nonneg _))
    have h2 := hb q' hx' (le_add_of_nonneg_left (norm_nonneg _))
    rw [(T.isFlowBox i).boxExtend_eq hφ hq h1, (T.isFlowBox j).boxExtend_eq hφ hq' h2] at he
    have hc := (hφ.timeDiffeo t).injective he
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (T.disjoint hij) ⟨_, h1, rfl⟩ ⟨_, h2, hc.symm⟩
    exact ⟨rfl, (boxFlow (-t)).injective ((T.isFlowBox i).injOn h1 h2 hc)⟩
  · obtain ⟨hZ, he'⟩ := T.boxExtend_eq_orbit hφ (j := j) hq' hx'
    exact absurd (show boxExtend φ (c i) (0, q.2) = _ by rw [← hx]; exact he.trans he')
      ((T.boxExtend_zero_notMem hφ i q.2).2 _ hZ _)
  · obtain ⟨hZ, he'⟩ := T.boxExtend_eq_orbit hφ (j := i) hq hx
    exact absurd (show boxExtend φ (c j) (0, q'.2) = _ by rw [← hx']; exact he.symm.trans he')
      ((T.boxExtend_zero_notMem hφ j q'.2).2 _ hZ _)
  · obtain ⟨hZ, e1⟩ := T.boxExtend_eq_orbit hφ (j := i) hq hx
    obtain ⟨hZ', e2⟩ := T.boxExtend_eq_orbit hφ (j := j) hq' hx'
    obtain ⟨ht, hp⟩ := Prod.ext_iff.1 (h.injOn_orbit (mk_mem_prod (mem_univ _) hZ)
      (mk_mem_prod (mem_univ _) hZ') (e1.symm.trans (he.trans e2)))
    have hX := norm_pos_iff.2 hx
    have hXX : ‖q.1‖ = ‖q'.1‖ := Real.log_injOn_pos hX (norm_pos_iff.2 hx') (neg_inj.1 ht)
    have hb : ∀ z : E × F, z ∈ boxOrbits → ‖‖z.1‖ • z.2‖ < 2 := fun z hz => by
      rw [norm_smul, norm_norm]; exact lt_trans hz one_lt_two
    simp only at hp
    have hu : ‖‖q.1‖⁻¹ • q.1‖ = 1 := norm_smul_inv_norm hx
    have hu' : ‖‖q'.1‖⁻¹ • q'.1‖ = 1 := norm_smul_inv_norm hx'
    have hc := congrArg κ hp
    rw [T.section_foot i _ _ hu (hb q hq), T.section_foot j _ _ hu' (hb q' hq')] at hc
    obtain ⟨hij, h1, h2⟩ := side hu hu' (hb q hq) (hb q' hq') hc
    rw [← hXX] at h1 h2
    exact ⟨hij, Prod.ext (smul_right_injective E (inv_ne_zero hX.ne') h1)
      (smul_right_injective F hX.ne' h2)⟩

/-- The handles are injective and disjoint. -/
theorem handle_injective {i j : J} {p q : E × F} (he : handle φ (c i) p = handle φ (c j) q) :
    i = j ∧ p = q :=
  (T.boxExtend_injective hφ h (profile_mem_boxOrbits p) (profile_mem_boxOrbits q) he).imp_right
    fun e => injective_profile e

omit h in
/-- The part `1 < ‖a‖` of a handle is the radial collar of its tube. -/
theorem handle_of_one_lt [Fintype J] (j : J) {a : E} (ha : 1 < ‖a‖) (z : F) :
    handle φ (c j) (a, z) = stretchedBall φ κ Ψ (totalWeight c κ)
      (Link.collarRadius ‖a‖ •
        (foot j (‖a‖⁻¹ • a, (√(1 + ‖z‖ ^ 2))⁻¹ • z) : EuclideanSpace ℝ (Fin 4))) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans ha)
  set u := ‖a‖⁻¹ • a with hu'
  set w := (√(1 + ‖z‖ ^ 2))⁻¹ • z with hw'
  have hu : ‖u‖ = 1 := norm_smul_inv_norm ha0
  have hw2 : ‖w‖ ^ 2 = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
    rw [hw', norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by positivity), div_eq_inv_mul]
  have hw : ‖w‖ < 1 := by
    refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [hw2, div_lt_one (by positivity)]; linarith
  have hmem : (u, w) ∈ boxOrbits := by
    show ‖u‖ * ‖w‖ < 1
    rw [hu, one_mul]; exact hw
  have hd : (u, w) ∈ boxDomain := ⟨by rw [hu]; exact one_lt_two, hw.trans one_lt_two⟩
  have hlo : (√2)⁻¹ < Link.collarRadius ‖a‖ := by
    rw [Link.collarRadius, ← Real.sqrt_inv]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have : 0 < (‖a‖ ^ 2)⁻¹ := by positivity
    linarith
  have hn : ∀ p : SphereThree,
      ‖Link.collarRadius ‖a‖ • (p : EuclideanSpace ℝ (Fin 4))‖ =
          Link.collarRadius ‖a‖ := fun p => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg]
    exact Real.sqrt_nonneg _
  have hdir : ∀ p : SphereThree,
      Ball.direction (Link.collarRadius ‖a‖ • (p : EuclideanSpace ℝ (Fin 4))) = p := fun p => by
    have hc0 : 0 < Link.collarRadius ‖a‖ := inv_sqrt_two_pos.trans hlo
    refine Subtype.ext ?_
    rw [Ball.coe_direction (smul_ne_zero hc0.ne' (ne_zero_of_mem_unit_sphere p)), hn,
      inv_smul_smul₀ hc0.ne']
  rw [handle, profile_of_one_le ha.le,
    show ∀ t, (Real.exp (-t) • u, Real.exp t • w) = boxFlow t (u, w) from fun _ => rfl,
    ← (T.isFlowBox j).flow_boxExtend hφ hmem, (T.isFlowBox j).boxExtend_of_mem hφ hmem hd,
    ← T.section_foot j u w hu (hw.trans one_lt_two)]
  simp only [stretchedBall, hn, hdir, if_pos hlo,
    T.totalWeight_foot j hu (hw.trans one_lt_two), hw2, expNegInvGlue_foot _ (sq_nonneg _)]
  rfl

/-- The inner part of a handle misses the stretched ball. -/
theorem handle_notMem [Fintype J] (j : J) {p : E × F} (hp : ‖p.1‖ ≤ 1) :
    handle φ (c j) p ∉ stretchedBall φ κ Ψ (totalWeight c κ) '' B := by
  rintro ⟨x, hxB, hx⟩
  have hq := profile_mem_boxOrbits p
  by_cases h0 : (profile p).1 = 0
  · have e : handle φ (c j) p = boxExtend φ (c j) (0, (profile p).2) := by rw [handle, ← h0]
    by_cases hn : (√2)⁻¹ < ‖x‖
    · rw [stretchedBall, if_pos hn] at hx
      exact (T.boxExtend_zero_notMem hφ j _).2 _ (h.direction_notMem hxB hn) _
        (e.symm.trans hx.symm)
    · rw [stretchedBall, if_neg hn] at hx
      exact (T.boxExtend_zero_notMem hφ j _).1 x hxB (e.symm.trans hx.symm)
  obtain ⟨hZ, e⟩ := T.boxExtend_eq_orbit hφ (j := j) hq h0
  have hX : 0 < ‖(profile p).1‖ := norm_pos_iff.2 h0
  have hw : ‖‖(profile p).1‖ • (profile p).2‖ < 2 := by
    rw [norm_smul, norm_norm]; exact lt_trans hq one_lt_two
  have hwt : totalWeight c κ
      (foot j (‖(profile p).1‖⁻¹ • (profile p).1, ‖(profile p).1‖ • (profile p).2)) =
      expNegInvGlue (1 - (‖(profile p).1‖ * ‖(profile p).2‖) ^ 2) := by
    have hu : ‖‖(profile p).1‖⁻¹ • (profile p).1‖ = 1 := norm_smul_inv_norm h0
    rw [T.totalWeight_foot j hu hw, norm_smul, norm_norm]
  have hXe := norm_profile_fst_le hp
  rw [← hwt] at hXe
  by_cases hn : (√2)⁻¹ < ‖x‖
  · rw [stretchedBall, if_pos hn] at hx
    have hqx := h.direction_notMem hxB hn
    obtain ⟨ht, hd⟩ := Prod.ext_iff.1 (h.injOn_orbit (mk_mem_prod (mem_univ _) hqx)
      (mk_mem_prod (mem_univ _) hZ) (hx.trans e))
    simp only at ht hd
    rw [hd] at ht
    have hI := T.totalWeight_mem_Icc hφ h hZ
    have h1 := handleTime_lt (hX.trans_le hXe) hI.2 (neg_pos.2 (Real.log_neg
      (inv_sqrt_two_pos.trans hn) (mem_ball_zero_iff.1 (h.subset_ball hxB))))
    unfold handleTime at h1
    linarith [Real.log_le_log hX hXe]
  · rw [stretchedBall, if_neg hn] at hx
    have h1 := h.orbit_neg x hxB _ hZ _ (hx.trans e)
    have h2 : Real.log ‖(profile p).1‖ ≤ 0 :=
      Real.log_nonpos hX.le (hXe.trans (T.totalWeight_mem_Icc hφ h hZ).2)
    linarith

/-- The stretched ball and the handles fill the ball, the orbits after it and the cocores. -/
theorem image_union_handles [Fintype J] :
    stretchedBall φ κ Ψ (totalWeight c κ) '' B ∪ ⋃ j, range (handle φ (c j)) =
      Ψ '' B ∪ {x | ∃ p ∉ Z, ∃ t ≥ 0, φ t (κ p) = x} ∪
        {x | ∃ j y, boxExtend φ (c j) (0, y) = x} := by
  refine Subset.antisymm ?_ ?_
  · have hball : ∀ x ∈ B, stretchedBall φ κ Ψ (totalWeight c κ) x ∈
        Ψ '' B ∪ {x | ∃ p ∉ Z, ∃ t ≥ 0, φ t (κ p) = x} ∪
          {x | ∃ j y, boxExtend φ (c j) (0, y) = x} := by
      intro x hx
      by_cases hn : (√2)⁻¹ < ‖x‖
      · have hq := h.direction_notMem hx hn
        rw [stretchedBall, if_pos hn]
        set t := handleTime (totalWeight c κ (Ball.direction x)) (-Real.log ‖x‖)
        rcases le_or_gt 0 t with ht | ht
        · exact .inl (.inr ⟨_, hq, t, ht, rfl⟩)
        · have hx1 := Real.log_neg (inv_sqrt_two_pos.trans hn)
            (mem_ball_zero_iff.1 (h.subset_ball hx))
          have hlo : (√2)⁻¹ < Real.exp t := by
            refine hn.trans_le ?_
            rw [← Real.exp_log (inv_sqrt_two_pos.trans hn)]
            refine Real.exp_le_exp.2 ?_
            have := neg_le_handleTime (T.totalWeight_mem_Icc hφ h hq).1
              (T.totalWeight_mem_Icc hφ h hq).2 (.inr (neg_pos.2 hx1))
            linarith
          have hr : Real.exp t ∈ Ioo (√2)⁻¹ 1 := ⟨hlo, Real.exp_lt_one_iff.2 ht⟩
          exact .inl (.inl ⟨_, (h.smul_mem_iff _ _ hr).2 hq, by
            rw [h.collar _ hq _ hr, Real.log_exp]⟩)
      · rw [stretchedBall, if_neg hn]
        exact .inl (.inl ⟨x, hx, rfl⟩)
    rintro x (⟨y, hy, rfl⟩ | hx)
    · exact hball y hy
    obtain ⟨j, ⟨a, z⟩, rfl⟩ := mem_iUnion.1 hx
    by_cases ha : 1 < ‖a‖
    · rw [T.handle_of_one_lt hφ (Ψ := Ψ) j ha z]
      refine hball _ ((h.smul_mem_iff _ _ ⟨?_, ?_⟩).2 (T.foot_notMem j _ _
        (norm_smul_inv_norm (norm_pos_iff.1 (one_pos.trans ha))) ?_))
      · rw [Link.collarRadius, ← Real.sqrt_inv]
        refine Real.sqrt_lt_sqrt (by norm_num) ?_
        have : 0 < (‖a‖ ^ 2)⁻¹ := by positivity
        linarith
      · rw [Link.collarRadius, Real.sqrt_lt' one_pos, one_pow]
        have : (‖a‖ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha two_ne_zero)
        linarith
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          inv_mul_lt_iff₀ (by positivity)]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖z‖ ^ 2 by positivity),
          Real.sqrt_nonneg (1 + ‖z‖ ^ 2), norm_nonneg z]
    · have hq := profile_mem_boxOrbits (a, z)
      by_cases h0 : (profile (a, z)).1 = 0
      · exact .inr ⟨j, (profile (a, z)).2, by rw [handle, ← h0]⟩
      obtain ⟨hZ, e⟩ := T.boxExtend_eq_orbit hφ (j := j) hq h0
      exact .inl (.inr ⟨_, hZ, _, neg_nonneg.2 (Real.log_nonpos (norm_nonneg _)
        ((norm_profile_fst_le (not_lt.1 ha)).trans (expNegInvGlue_le_one _))), e.symm⟩)
  · rintro x ((⟨y, hy, rfl⟩ | ⟨p, hp, t, ht, rfl⟩) | ⟨j, y, rfl⟩)
    · by_cases hn : (√2)⁻¹ < ‖y‖
      · -- the point of the collar at the same time
        set q := Ball.direction y
        have hq := h.direction_notMem hy hn
        have hI := T.totalWeight_mem_Icc hφ h hq
        have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (h.subset_ball hy)
        by_cases hd : ‖y‖ ≤ Real.exp (-(1 / 4))
        · exact .inl ⟨y, hy, h.stretchedBall_of_le hy hd⟩
        obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (-Real.log ‖y‖) (1 / 4),
            handleTime (totalWeight c κ q) s = Real.log ‖y‖ := by
          have hl : 0 < -Real.log ‖y‖ := neg_pos.2 (Real.log_neg (inv_sqrt_two_pos.trans hn) hy1)
          have hle : -Real.log ‖y‖ ≤ 1 / 4 := by
            have := Real.log_le_log (Real.exp_pos _) (not_le.1 hd).le
            rw [Real.log_exp] at this
            linarith
          refine intermediate_value_Icc' hle ?_ ⟨?_, ?_⟩
          · exact fun s hs => (hasDerivAt_handleTime hI.1
              (.inr (hl.trans_le hs.1))).continuousAt.continuousWithinAt
          · rw [handleTime_of_ge le_rfl]; linarith
          · linarith [neg_le_handleTime hI.1 hI.2 (.inr hl)]
        refine .inl ⟨Real.exp (-s) • (q : EuclideanSpace ℝ (Fin 4)), ?_, ?_⟩
        · refine (h.smul_mem_iff q _ ⟨inv_sqrt_two_lt_exp.trans_le
            (Real.exp_le_exp.2 (neg_le_neg hs.2)), Real.exp_lt_one_iff.2 ?_⟩).2 hq
          linarith [hs.1, Real.log_neg (inv_sqrt_two_pos.trans hn) hy1]
        · rw [stretchedBall_smul (inv_sqrt_two_lt_exp.trans_le
            (Real.exp_le_exp.2 (neg_le_neg hs.2))), Real.log_exp, neg_neg, hst,
            h.eq_orbit hy hn]
      · exact .inl ⟨y, hy, if_neg hn⟩
    · -- a point after the ball
      set e := totalWeight c κ p with he
      have hI := T.totalWeight_mem_Icc hφ h hp
      by_cases hin : 0 < e ∧ -Real.log e ≤ t
      · obtain ⟨j, u, w, hu, hw, rfl⟩ := T.exists_foot_of_totalWeight hφ h hp hin.1.ne'
        rw [he, T.totalWeight_foot j hu (hw.trans one_lt_two)] at hin
        have hmem : (u, w) ∈ boxOrbits := by
          show ‖u‖ * ‖w‖ < 1
          rw [hu, one_mul]; exact hw
        have hd : (u, w) ∈ boxDomain := ⟨by rw [hu]; exact one_lt_two, hw.trans one_lt_two⟩
        have hm : ‖(boxFlow t (u, w)).1‖ * ‖(boxFlow t (u, w)).2‖ = ‖w‖ := by
          simp [norm_smul, hu]; field_simp; simp [← Real.exp_add]
        obtain ⟨q, -, hq⟩ := exists_profile_eq (x := (boxFlow t (u, w)).1)
          (y := (boxFlow t (u, w)).2) (hm ▸ hw) (by
            rw [hm]
            simp only [boxFlow_apply, norm_smul, hu, mul_one,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            rw [← Real.exp_log hin.1]
            exact Real.exp_le_exp.2 (by linarith [hin.2]))
        refine .inr (mem_iUnion.2 ⟨j, q, ?_⟩)
        rw [handle, hq, Prod.mk.eta, ← (T.isFlowBox j).flow_boxExtend hφ hmem,
          (T.isFlowBox j).boxExtend_of_mem hφ hmem hd,
              T.section_foot j u w hu (hw.trans one_lt_two)]
      · obtain ⟨s, hs, hs1, hst⟩ : ∃ s, 0 < s ∧ s ≤ 1 / 4 ∧ handleTime e s = t :=
          exists_depth_eq hI.1 hI.2 (lt_of_lt_of_le (by norm_num) ht) hin
        have hlo := inv_sqrt_two_lt_exp.trans_le (Real.exp_le_exp.2 (neg_le_neg hs1))
        refine .inl ⟨Real.exp (-s) • (p : EuclideanSpace ℝ (Fin 4)),
          (h.smul_mem_iff p _ ⟨hlo, Real.exp_lt_one_iff.2 (neg_lt_zero.2 hs)⟩).2 hp, ?_⟩
        rw [stretchedBall_smul hlo, Real.log_exp, neg_neg, ← he, hst]
    · have hy : ‖(0 : E)‖ * ‖y‖ < 1 := by simp
      obtain ⟨q, -, hq⟩ := exists_profile_eq (x := (0 : E)) (y := y) hy
        (by rw [norm_zero]; exact expNegInvGlue.nonneg _)
      exact .inr (mem_iUnion.2 ⟨j, q, by rw [handle, hq]⟩)

end Handles

end IsFlowTubes

end Canon.FlowHandle

end
