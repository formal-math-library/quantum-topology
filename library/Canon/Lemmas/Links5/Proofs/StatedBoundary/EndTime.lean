/-
A time function which grows along the cores of a tangle of bands at its ends.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.PointPush

/-!
# A time at the ends of a tangle of bands

The ends of a tangle of bands are vertical segments over boundary points of the surface, and the
cores may arrive there tangentially to the boundary.  Near an end the scalar product with the
velocity of the core, in a chart of the surface, vanishes over the end point and grows along the
band.  Cut off and added up, these functions give a time at the ends which grows along the core of
every band at every end outside a given closed set, and vanishes near this set.

## Main result

* `Links5.exists_isEndTime`: the time function.
-/

noncomputable section

open Set Filter Function Manifold Skein Skein.MarkedBridge
open Canon.Skein (arcVelocity endTime thickeningModel)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ} {X : Set F}

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The surface part of the velocity along a rectangle. -/
theorem bandVel_fst {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) bandRect p ((1 : ℝ), (0 : ℝ)) :
      EuclideanSpace ℝ (Fin 2)) = (bandVel g p).1 := by
  have hc := mfderiv_comp_mfderivWithin p mdifferentiableAt_fst
    ((hg p hp).mdifferentiableWithinAt (by simp)) (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt
  rw [mfderiv_fst] at hc
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1, 0)) hc

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- At an end of a tangle of bands the velocity of the core is not vertical. -/
theorem bandVel_fst_ne_zero (h : IsTangleParam (𝓡∂ 2) X c a) (j : Fin m) {t : ℝ}
    (ht : t = 0 ∨ t = 1) : (bandVel (a j) (t, 0)).1 ≠ 0 := by
  have hs := h.1.2.1 j
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hp : ((t, 0) : ℝ × ℝ) ∈ bandRect := ⟨htI, by norm_num⟩
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) bandRect (t, 0)
  have hD : Injective D := h.1.2.2.1 j _ hp
  have hacross : (D (0, 1)).1 = 0 := by
    let D₁ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (a j q).1) bandRect (t, 0)
    have hfd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (a j q).1) bandRect (t, 0) :=
      ((contMDiff_fst.comp_contMDiffOn hs) _ hp).mdifferentiableWithinAt (by simp)
    have hι : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (t, s)) (Icc (-1) 1) 0
        (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
      (hasFDerivAt_prodMk_right t (0 : ℝ)).hasMFDerivAt.hasMFDerivWithinAt
    have h1 := HasMFDerivWithinAt.comp (0 : ℝ) hfd.hasMFDerivWithinAt hι fun s hs => ⟨htI, hs⟩
    have h2 : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun _ : ℝ => (a j (t, 0)).1) (Icc (-1) 1) 0 0 :=
      hasMFDerivWithinAt_const _ _ _
    have h3 : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun s : ℝ => (a j (t, s)).1) (Icc (-1) 1) 0 0 :=
      HasMFDerivWithinAt.congr_of_eventuallyEq h2
        (eventually_nhdsWithin_of_forall fun s hs => (h.2.1 j t ht s hs).2) rfl
    have e := ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) 0
      (by norm_num)).uniqueMDiffWithinAt.eq h1 h3
    have e' : D₁ (0, 1) = 0 :=
      congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) e
    have hc := mfderiv_comp_mfderivWithin ((t, 0) : ℝ × ℝ) mdifferentiableAt_fst
      ((hs _ hp).mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_bandRect _ hp).uniqueMDiffWithinAt
    rw [mfderiv_fst] at hc
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (0, 1)) hc).symm.trans e'
  intro h0
  change (D (1, 0)).1 = 0 at h0
  have key : D ((D (0, 1)).2, -(D (1, 0)).2) = 0 := by
    rw [show (((D (0, 1)).2, -(D (1, 0)).2) : ℝ × ℝ) =
      (D (0, 1)).2 • ((1 : ℝ), (0 : ℝ)) + (-(D (1, 0)).2) • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul]
    refine Prod.ext (by simp [h0, hacross]) ?_
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
    ring
  have e := hD (key.trans (map_zero D).symm)
  have e2 : (D (1, 0)).2 = 0 := neg_eq_zero.1 (congrArg Prod.snd e)
  have : ((1 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) := hD ((Prod.ext h0 e2).trans (map_zero D).symm)
  exact one_ne_zero (congrArg Prod.fst this)

/-- **The time near one end.** -/
theorem exists_isEndTime_at (h : IsTangleParam (𝓡∂ 2) X c a) {K : Set (F × ℝ)} (hK : IsClosed K)
    (j : Fin m) (b : Bool) (hjb : a j (endTime b, 0) ∉ K) :
    ∃ T, IsEndTime c a T ∧ (∀ᶠ y in 𝓝ˢ K, T y = 0) ∧
      alongVel (fun p => T (a j p)) (endTime b, 0) ≠ 0 := by
  have hs := h.1.2.1 j
  have hb : endTime b = 0 ∨ endTime b = 1 := by cases b <;> simp [endTime]
  have hbI : endTime b ∈ Icc (0 : ℝ) 1 := by rcases hb with e | e <;> rw [e] <;> simp
  set p₀ : ℝ × ℝ := (endTime b, 0) with hp₀
  have hp : p₀ ∈ bandRect := ⟨hbI, by norm_num⟩
  set y₀ : F × ℝ := a j p₀ with hy₀
  set k : ℝ := 1 - 2 * endTime b with hk
  have hk2 : k * k = 1 := by rcases hb with e | e <;> rw [hk, e] <;> norm_num
  set v : EuclideanSpace ℝ (Fin 2) := (bandVel (a j) p₀).1 with hv
  have hv0 : v ≠ 0 := bandVel_fst_ne_zero h j hb
  set φ := extChartAt (𝓡∂ 2) y₀.1 with hφ
  let L₀ : F × ℝ → ℝ := fun y => k * inner ℝ v (φ y.1 - φ y₀.1)
  have hφs : ContMDiffOn thickeningModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun y : F × ℝ => φ y.1)
      (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) y₀).source :=
    contMDiffOn_extChartAt.comp contMDiff_fst.contMDiffOn fun y hy => hy.1
  have hL₀ : ContMDiffOn thickeningModel 𝓘(ℝ) ∞ L₀
      (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) y₀).source := by
    have hc : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => k * inner ℝ v (z - φ y₀.1) :=
      contDiff_const.mul (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))
    exact hc.contMDiff.comp_contMDiffOn hφs
  -- a global function
  obtain ⟨χ₁⟩ : Nonempty (SmoothBumpFunction thickeningModel y₀) := inferInstance
  let L : F × ℝ → ℝ := fun y => χ₁ y • L₀ y
  have hL : ContMDiff thickeningModel 𝓘(ℝ) ∞ L := χ₁.contMDiff_smul hL₀
  set ψ : ℝ × ℝ → ℝ := fun p => L (a j p) with hψ
  have hψs : ContDiffOn ℝ ∞ ψ bandRect := (hL.comp_contMDiffOn hs).contDiffOn
  have hψ0 : ∀ s ∈ Icc (-1 : ℝ) 1, ψ (endTime b, s) = 0 := fun s hs' => by
    have e : (a j (endTime b, s)).1 = y₀.1 := (h.2.1 j _ hb s hs').2
    simp [hψ, L, L₀, e]
  have hψd : 0 < k * alongVel ψ p₀ := by
    have hfd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (a j q).1) bandRect p₀ :=
      ((contMDiff_fst.comp_contMDiffOn hs) p₀ hp).mdifferentiableWithinAt (by simp)
    set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (a j q).1) bandRect p₀ with hD
    have hDv : D ((1 : ℝ), (0 : ℝ)) = v := bandVel_fst hs hp
    have hF : HasFDerivWithinAt (fun q => φ (a j q).1) D bandRect p₀ := by
      have hc := ((mdifferentiableAt_extChartAt (I := 𝓡∂ 2)
        (mem_chart_source _ y₀.1)).hasMFDerivAt).comp_hasMFDerivWithinAt p₀ hfd.hasMFDerivWithinAt
      rw [mfderiv_extChartAt_self] at hc
      exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hc
    have hd : HasFDerivWithinAt (fun q => L₀ (a j q)) (k • (innerSL ℝ v).comp D) bandRect p₀ :=
      (((innerSL ℝ v).hasFDerivAt.comp_hasFDerivWithinAt p₀ (hF.sub_const _)).const_mul k)
    have he : ψ =ᶠ[𝓝[bandRect] p₀] fun q => L₀ (a j q) := by
      filter_upwards [(hs.continuousOn p₀ hp).tendsto.eventually χ₁.eventuallyEq_one] with q hq
      show χ₁ (a j q) • L₀ (a j q) = L₀ (a j q)
      rw [hq, Pi.one_apply, one_smul]
    rw [alongVel_congr_of_eventuallyEq hp he, alongVel,
      hd.fderivWithin (uniqueDiffOn_bandRect p₀ hp)]
    show 0 < k * (k * inner ℝ v (D (1, 0)))
    rw [hDv, ← mul_assoc, hk2, one_mul]
    exact real_inner_self_pos.2 hv0
  -- the neighbourhood of the end
  obtain ⟨r, hr, hrpos⟩ := Metric.mem_nhdsWithin_iff.1
    ((continuousOn_const.mul (continuousOn_alongVel hψs) p₀ hp).eventually
      (isOpen_Ioi.mem_nhds hψd))
  set r' : ℝ := min r (1 / 2) with hr'
  have hr'0 : 0 < r' := lt_min hr (by norm_num)
  have hψnn : ∀ p ∈ bandRect, dist p p₀ < r' → 0 ≤ ψ p := by
    intro p hp' hd
    rcases eq_or_ne p.1 (endTime b) with e | hne
    · rw [show p = (endTime b, p.2) from Prod.ext e rfl, hψ0 p.2 hp'.2]
    refine (hψ0 p.2 hp'.2).symm.le.trans (lt_of_alongVel_pos hψs hb (t := p.1) hp' hne
      fun t ht => hrpos ⟨?_, ?_, hp'.2⟩).le
    · have hd' := hd.trans_le (min_le_left _ _)
      rw [Prod.dist_eq, max_lt_iff] at hd'
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨lt_of_le_of_lt ?_ hd'.1, hd'.2⟩
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc ht
    · exact (convex_Icc 0 1).ordConnected.uIcc_subset hbI hp'.1 ht
  have hev := eventually_exists_of_mem_bandSystemSet h.1 (j := j) hp hb Metric.isOpen_ball
    (Metric.mem_ball_self hr'0 (x := p₀))
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 (hev.and (hK.isOpen_compl.mem_nhds hjb))
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := thickeningModel) y₀).mem_iff.1
    (hOo.mem_nhds hyO)
  have hz : ∀ y, y ∉ O → χ y * L y = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hy (hχ h), zero_mul]
  refine ⟨fun y => χ y * L y, ⟨χ.contMDiff.mul hL, fun y hy => ?_, fun j' p hp' => ?_,
    fun j' p hp' he => ?_⟩, ?_, ?_⟩
  · by_cases hyO' : y ∈ O
    · obtain ⟨p, hp', -, rfl⟩ := (hO y hyO').1 (.inl hy)
      exact (disjoint_left.1 h.1.2.2.2.2.2 hy (mem_iUnion.2 ⟨j, p, hp', rfl⟩)).elim
    · exact hz y hyO'
  · by_cases hyO' : a j' p ∈ O
    · obtain ⟨q, hq, hqr, hqe⟩ := (hO _ hyO').1 (.inr (mem_iUnion.2 ⟨j', p, hp', rfl⟩))
      rw [← hqe]
      exact mul_nonneg χ.nonneg (hψnn q hq hqr)
    · exact (hz _ hyO').ge
  · by_cases hyO' : a j' p ∈ O
    · obtain ⟨q, hq, hqr, hqe⟩ := (hO _ hyO').1 (.inr (mem_iUnion.2 ⟨j', p, hp', rfl⟩))
      have hq1 : q.1 = endTime b := by
        have hbd := (h.1.2.2.2.2.1 j q hq).1 (hqe ▸ (h.1.2.2.2.2.1 j' p hp').2 he)
        have hd : |q.1 - endTime b| < 1 / 2 := by
          have := (Prod.dist_eq (x := q) (y := p₀) ▸ Metric.mem_ball.1 hqr)
          exact (le_max_left _ _).trans_lt (this.trans_le (min_le_right _ _))
        rcases hbd with e | e <;> rcases hb with e' | e' <;> rw [e, e'] at hd ⊢ <;> norm_num at hd
      rw [← hqe]
      have e := hψ0 q.2 hq.2
      rw [← hq1] at e
      exact mul_eq_zero_of_right _ e
    · exact hz _ hyO'
  · refine eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhdsSet.2
      fun y hy hyt => (hO y (hχ hyt)).2 hy) fun y hy => ?_
    show χ y * L y = 0
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · rw [alongVel_congr_of_eventuallyEq (ψ' := ψ) hp]
    · exact fun e => by rw [e, mul_zero] at hψd; exact lt_irrefl _ hψd
    · filter_upwards [(hs.continuousOn p₀ hp).tendsto.eventually χ.eventuallyEq_one] with q hq
      show χ (a j q) * L (a j q) = ψ q
      rw [hq, Pi.one_apply, one_mul]

/-- **The time function.**  It vanishes near a given closed set, and grows along the core of every
band at every end outside this set. -/
theorem exists_isEndTime (h : IsTangleParam (𝓡∂ 2) X c a) {K : Set (F × ℝ)} (hK : IsClosed K) :
    ∃ T, IsEndTime c a T ∧ (∀ᶠ y in 𝓝ˢ K, T y = 0) ∧ ∀ j b, a j (endTime b, 0) ∉ K →
      alongVel (fun p => T (a j p)) (endTime b, 0) ≠ 0 := by
  have key : ∀ q : Fin m × Bool, ∃ T, IsEndTime c a T ∧ (∀ᶠ y in 𝓝ˢ K, T y = 0) ∧
      (a q.1 (endTime q.2, 0) ∉ K → alongVel (fun p => T (a q.1 p)) (endTime q.2, 0) ≠ 0) := by
    intro q
    by_cases hq : a q.1 (endTime q.2, 0) ∈ K
    · exact ⟨fun _ => 0, ⟨contMDiff_const, fun _ _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => rfl⟩,
        Eventually.of_forall fun _ => rfl, fun h => (h hq).elim⟩
    · obtain ⟨T, hT, hTK, hTq⟩ := exists_isEndTime_at h hK q.1 q.2 hq
      exact ⟨T, hT, hTK, fun _ => hTq⟩
  choose T hT hTK hTq using key
  have hs : ∀ q j, ContDiffOn ℝ ∞ (fun p => T q (a j p)) bandRect := fun q j =>
    ((hT q).smooth.comp_contMDiffOn (h.1.2.1 j)).contDiffOn
  refine ⟨fun y => ∑ q, T q y, ⟨?_, fun y hy => Finset.sum_eq_zero fun q _ => (hT q).closed y hy,
    fun j p hp => Finset.sum_nonneg fun q _ => (hT q).nonneg j p hp,
    fun j p hp he => Finset.sum_eq_zero fun q _ => (hT q).ends j p hp he⟩,
    (eventually_all.2 hTK).mono fun y hy => Finset.sum_eq_zero fun q _ => hy q, fun j b hjb => ?_⟩
  · exact contMDiff_finsetSum fun q _ => (hT q).smooth
  have hb : endTime b = 0 ∨ endTime b = 1 := by cases b <;> simp [endTime]
  have hp : ((endTime b, 0) : ℝ × ℝ) ∈ bandRect := ⟨Canon.Skein.endTime_mem b, by norm_num⟩
  have e : alongVel (fun p => ∑ q, T q (a j p)) (endTime b, 0) =
      ∑ q, alongVel (fun p => T q (a j p)) (endTime b, 0) := by
    simp only [alongVel]
    rw [fderivWithin_fun_sum (uniqueDiffOn_bandRect _ hp)
      fun q _ => (hs q j).differentiableOn (by simp) _ hp]
    simp
  have hn : ∀ q, 0 ≤ (1 - 2 * endTime b) * alongVel (fun p => T q (a j p)) (endTime b, 0) :=
    fun q => alongVel_nonneg (hs q j) ((hT q).nonneg j) hp ((hT q).ends j _ hp hb)
  have hpos : 0 < ∑ q, (1 - 2 * endTime b) * alongVel (fun p => T q (a j p)) (endTime b, 0) := by
    refine Finset.sum_pos' (fun q _ => hn q) ⟨(j, b), Finset.mem_univ _, (hn _).lt_of_ne' ?_⟩
    exact mul_ne_zero (by rcases hb with e | e <;> rw [e] <;> norm_num) (hTq (j, b) hjb)
  rw [e]
  rw [← Finset.mul_sum] at hpos
  exact right_ne_zero_of_mul hpos.ne'

end Links5
