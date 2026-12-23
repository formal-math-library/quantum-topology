import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabTopBraid

/-!
# Exchanges of homotopic slab bands

Near the top face a smooth family of slab bands consists, uniformly in compact times, of the last
pieces of its top ends, each close to the first coordinate of its end. So the exchanges of two
homotopic slab bands are homotopic, if they are thin and the pushes are large.
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m n' m' a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}

/-- Pushes of size `K`, to the back where `σ` is set. -/
def pushSigns (K : ℝ) (σ : Fin a × Fin 2 → Bool) (p : Fin a × Fin 2) : ℝ :=
  if σ p then -K else K

namespace IsSlabFamily

variable {F G : Fin a ⊕ Fin l → ℝ × ℝ → E}

/-- Near the top face there are only the pieces of the top ends, close to their ends. -/
lemma eventually_topZone (h : IsSlabFamily e F G) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 1 - η < F (.inl i) (u, t) 2 → ∃ b : Fin 2, (e (i, b)).isRight ∧
        slabEndParam b t < 1 / 2 ∧
          ∀ j, |F (.inl i) (u, t) j - F (.inl i) (u, ((b : ℕ) : ℝ)) j| ≤ μ) ∧
      ∀ i t, F (.inr i) (u, t) 2 ≤ 1 - η := by
  obtain ⟨δ, hδ, hclose⟩ : ∃ δ > (0 : ℝ), ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ b : Fin 2, slabEndParam b t < δ →
        dist (F (.inl i) (u, t)) (F (.inl i) (u, ((b : ℕ) : ℝ))) < min μ (1 / 2) := by
    have key : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ b : Fin 2, slabEndParam b t < δ →
          dist (F (.inl i) (u, t)) (F (.inl i) (u, ((b : ℕ) : ℝ))) < min μ (1 / 2) := by
      intro i
      obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
        ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
          ((h.smooth (.inl i)).continuousOn.mono
            (Set.prod_mono (subset_univ (Icc (0 : ℝ) 1)) (subset_refl (Icc (0 : ℝ) 1)))))
        (min μ (1 / 2)) (lt_min hμ (by norm_num))
      filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' u hu' t ht b hb
      refine hu (u, t) ⟨hu', ht⟩ (u, _) ⟨hu', by fin_cases b <;> simp⟩ ?_
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      refine lt_of_le_of_lt (le_of_eq ?_) (hb.trans hδ'.2)
      rw [← abs_of_nonneg (slabEndParam_mem_Icc ht).1, slabEndParam, abs_mul,
        show |endDir b| = 1 by fin_cases b <;> norm_num [endDir], one_mul]
    obtain ⟨δ, hδ, hδ'⟩ := ((eventually_all.2 key).and eventually_mem_nhdsWithin).exists
    exact ⟨δ, hδ', hδ⟩
  obtain ⟨c₀, hc₀, hfar⟩ := h.exists_faceDistance (η := min δ (1 / 4))
    (lt_min hδ (by norm_num))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hc₀ (show (0 : ℝ) < 1 / 4 by norm_num))] with η hη u hu
  have hη₀ := lt_min_iff.1 hη.2
  refine ⟨fun i t ht hz => ?_, fun i t => by linarith [((hfar u hu).2 i t).2]⟩
  obtain ⟨b, hb⟩ : ∃ b, slabEndParam b t < min δ (1 / 4) := by
    by_contra hb
    push Not at hb
    linarith [((hfar u hu).1 i t ht hb).2]
  have hd := hclose i u hu t ht b (hb.trans_le (min_le_left _ _))
  have hj : ∀ j, |F (.inl i) (u, t) j - F (.inl i) (u, ((b : ℕ) : ℝ)) j| < min μ (1 / 2) :=
    fun j => lt_of_le_of_lt
      (PiLp.norm_apply_le (F (.inl i) (u, t) - F (.inl i) (u, ((b : ℕ) : ℝ))) j)
      (by rwa [← dist_eq_norm])
  refine ⟨b, ?_, hb.trans_le ((min_le_right _ _).trans (by norm_num)),
    fun j => ((hj j).trans_le (min_le_left _ _)).le⟩
  by_contra hr
  have h2 := (abs_lt.1 ((hj 2).trans_le (min_le_right _ _))).2
  rw [(h.band u).end_height i b, tangleBoundaryPoint_two, if_neg hr] at h2
  linarith

/-- Exchanges along a smooth family make a smooth family. -/
theorem topBraid (h : IsSlabFamily e F G) {η : ℝ} {T sgn : ℝ → Fin a × Fin 2 → ℝ}
    (hT : ∀ p, ContDiff ℝ ∞ fun u => T u p) (hsgn : ∀ p, ContDiff ℝ ∞ fun u => sgn u p)
    (hz : ∀ u, IsBraidZone e η (T u) (sgn u) fun c t => F c (u, t))
    {e' : Fin a × Fin 2 ≃ Fin n' ⊕ Fin m'}
    (he : ∀ u, IsEndNumbering (fun p => (e p).isRight)
      (fun p => if (e p).isRight then T u p else F (.inl p.1) (u, ((p.2 : ℕ) : ℝ)) 0) e') :
    IsSlabFamily e' (fun c p => topBraidCurve e η (T p.1) (sgn p.1) (fun c t => F c (p.1, t)) c p.2)
      fun c p => topBraidField e η (T p.1) (sgn p.1) (fun c t => F c (p.1, t))
        (fun c t => G c (p.1, t)) c p.2 := by
  have hloc : ∀ i, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, ∃ d s : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ d (univ ×ˢ Icc (0 : ℝ) 1) ∧ ContDiff ℝ ∞ s ∧
      ∀ᶠ q in 𝓝[univ ×ˢ Icc (0 : ℝ) 1] p,
        topBraidCurve e η (T q.1) (sgn q.1) (fun c t => F c (q.1, t)) (.inl i) q.2 =
            F (.inl i) q + endShear η (d q) (s q) (F (.inl i) q 2) ∧
          topBraidField e η (T q.1) (sgn q.1) (fun c t => F c (q.1, t))
              (fun c t => G c (q.1, t)) (.inl i) q.2 =
            G (.inl i) q + G (.inl i) q 2 • endShearDeriv η (d q) (s q) (F (.inl i) q 2) := by
    intro i p hp
    by_cases hb : ∃ b : Fin 2, slabEndParam b p.2 < 1 / 2
    · obtain ⟨b, hb⟩ := hb
      refine ⟨fun q => if (e (i, b)).isRight then
          T q.1 (i, b) - F (.inl i) (q.1, ((b : ℕ) : ℝ)) 0 else 0,
        fun q => if (e (i, b)).isRight then sgn q.1 (i, b) else 0, ?_, ?_, ?_⟩
      · split_ifs
        · exact ((hT (i, b)).comp contDiff_fst).contDiffOn.sub
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn
              ((h.smooth (.inl i)).comp (contDiff_fst.prodMk contDiff_const).contDiffOn
                fun q _ => ⟨mem_univ _, by fin_cases b <;> simp [slabTimes]⟩))
        · exact contDiffOn_const
      · split_ifs
        exacts [(hsgn (i, b)).comp contDiff_fst, contDiff_const]
      · filter_upwards [nhdsWithin_le_nhds ((((contDiff_slabEndParam b).continuous.comp
          continuous_snd).continuousAt).eventually_lt continuousAt_const hb)] with q hq
        simp only [topBraidCurve, topBraidField, shearData_eq (show slabEndParam b q.2 < 1 / 2
          from hq)]
        split_ifs <;> exact ⟨rfl, rfl⟩
    · have hzt : F (.inl i) p 2 < 1 - 7 * η / 8 := by
        by_contra hge
        obtain ⟨b, -, hb'⟩ := (hz p.1).zone i p.2 hp.2
          (show 1 - η < F (.inl i) p 2 by linarith [(hz p.1).pos, not_lt.1 hge])
        exact hb ⟨b, hb'⟩
      have hc : ContinuousWithinAt (fun q => F (.inl i) q 2) (univ ×ˢ Icc (0 : ℝ) 1) p :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt
          ((h.smooth (.inl i)).continuousOn p hp)
      refine ⟨0, 0, contDiffOn_const, contDiff_const, ?_⟩
      filter_upwards [hc.tendsto.eventually_lt_const hzt] with q hq
      simp [topBraidCurve, topBraidField, endShear_eq_zero (hz p.1).pos _ _ hq]
  refine ⟨fun c => ?_, fun c => ?_, fun u => (h.band u).topBraid (hz u) (he u)⟩
  · rcases c with i | i
    · intro p hp
      obtain ⟨d, s, hd, hs, hev⟩ := hloc i p hp
      exact (((h.smooth (.inl i)).add ((contDiff_endShear η).1.comp_contDiffOn (hd.prodMk
        (hs.contDiffOn.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn
          (h.smooth (.inl i))))))) p hp).congr_of_eventuallyEq (hev.mono fun q hq => hq.1)
            (hev.self_of_nhdsWithin hp).1
    · exact (h.smooth (.inr i)).congr fun p _ => rfl
  · rcases c with i | i
    · intro p hp
      obtain ⟨d, s, hd, hs, hev⟩ := hloc i p hp
      exact (((h.smooth_field (.inl i)).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn
          (h.smooth_field (.inl i))).smul ((contDiff_endShear η).2.comp_contDiffOn (hd.prodMk
        (hs.contDiffOn.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn
          (h.smooth (.inl i)))))))) p hp).congr_of_eventuallyEq (hev.mono fun q hq => hq.2)
            (hev.self_of_nhdsWithin hp).2
    · exact (h.smooth_field (.inr i)).congr fun p _ => rfl

end IsSlabFamily

/-- Thin exchanges with large pushes of homotopic slab bands are homotopic, if ends pushed to the
same side keep their order. -/
theorem SlabHomotopic.eventually_topBraid {γ W γ' W' : Fin a ⊕ Fin l → ℝ → E}
    (h : SlabHomotopic e (γ, W) (γ', W')) {e' : Fin a × Fin 2 ≃ Fin n' ⊕ Fin m'}
    {T : Fin a × Fin 2 → ℝ} {σ : Fin a × Fin 2 → Bool}
    (he : IsEndNumbering (fun p => (e p).isRight)
      (fun p => if (e p).isRight then T p else tangleBoundaryPoint (e p) 0) e')
    (hmono : ∀ j k, j < k → σ (e.symm (.inr j)) = σ (e.symm (.inr k)) →
      T (e.symm (.inr j)) < T (e.symm (.inr k))) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ K in atTop,
      IsBraidZone e η T (pushSigns K σ) γ' ∧
      SlabHomotopic e' (topBraidCurve e η T (pushSigns K σ) γ,
          topBraidField e η T (pushSigns K σ) γ W)
        (topBraidCurve e η T (pushSigns K σ) γ', topBraidField e η T (pushSigns K σ) γ' W') := by
  obtain ⟨F₀, G₀, hF₀, h₀⟩ := h
  -- the times run through `[0, 1]`
  set φ : ℝ → ℝ := Real.smoothTransition
  have hφ : ∀ u, φ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have z : φ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have o : φ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hF := hF₀.comp_time (φ := φ) Real.smoothTransition.contDiff
  set X : ℝ → Fin a × Fin 2 → ℝ := fun u p => F₀ (.inl p.1) (u, ((p.2 : ℕ) : ℝ)) 0
  have hX : ∀ u j k, j < k → X u (e.symm (.inr j)) < X u (e.symm (.inr k)) :=
    fun u j k hjk => (hF₀.band u).top_strictMono hjk
  have hne : ∀ p q, p ≠ q → (e p).isRight → (e q).isRight → T p ≠ T q := fun p q hpq hp hq heq => by
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 (hp.symm ▸ he.isRight_eq p : (e' p).isRight = true)
    obtain ⟨k, hk⟩ := Sum.isRight_iff.1 (hq.symm ▸ he.isRight_eq q : (e' q).isRight = true)
    obtain rfl : j = k := he.top_strictMono.injective (by
      simp only [← hj, ← hk, Equiv.symm_apply_apply, hp, hq, if_true, heq])
    exact hpq (e'.injective (hj.trans hk.symm))
  -- a margin for the ends that may meet
  have hgap : ∀ p q, ∀ᶠ μ in 𝓝[>] (0 : ℝ), p ≠ q → (e p).isRight → (e q).isRight →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, (σ p = σ q ∨ x = 0 ∨ x = 1) →
        2 * μ < |(1 - x) * (X u p - X u q) + x * (T p - T q)| := by
    intro p q
    by_cases hpq : p ≠ q ∧ (e p).isRight ∧ (e q).isRight
    swap
    · exact .of_forall fun μ h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ hpq
    obtain ⟨hne', hp, hq⟩ := hpq
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hp
    obtain ⟨k, hk⟩ := Sum.isRight_iff.1 hq
    set J : Set ℝ := {x | x ∈ Icc (0 : ℝ) 1 ∧ (σ p = σ q ∨ x = 0 ∨ x = 1)}
    have hJ : IsCompact J := by
      by_cases hs : σ p = σ q
      · rw [show J = Icc 0 1 from Set.ext fun x => and_iff_left (.inl hs)]
        exact isCompact_Icc
      · exact ((Set.toFinite ({0, 1} : Set ℝ)).subset fun x hx => by
          simpa [J, hs] using hx.2).isCompact
    have hpos : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ J,
        0 < |(1 - x.2) * (X x.1 p - X x.1 q) + x.2 * (T p - T q)| := by
      rintro ⟨u, x⟩ ⟨-, hx, hor⟩
      refine abs_pos.2 ?_
      rcases hor with hs | rfl | rfl
      · have key : ∀ j k, j < k → σ (e.symm (.inr j)) = σ (e.symm (.inr k)) →
            (1 - x) * (X u (e.symm (.inr j)) - X u (e.symm (.inr k))) +
              x * (T (e.symm (.inr j)) - T (e.symm (.inr k))) < 0 := fun j k hjk hs => by
          rcases eq_or_lt_of_le hx.1 with rfl | hx0
          · linarith [hX u j k hjk]
          · have h1 : (1 - x) * (X u (e.symm (.inr j)) - X u (e.symm (.inr k))) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx.2) (by linarith [hX u j k hjk])
            nlinarith [hmono j k hjk hs]
        have ep : e.symm (.inr j) = p := by rw [← hj, e.symm_apply_apply]
        have eq : e.symm (.inr k) = q := by rw [← hk, e.symm_apply_apply]
        rcases lt_trichotomy j k with hjk | rfl | hjk
        · simpa [ep, eq] using (key j k hjk (by rw [ep, eq, hs])).ne
        · exact absurd (ep.symm.trans eq) hne'
        · have := key k j hjk (by rw [ep, eq, hs])
          rw [ep, eq] at this
          intro h0
          linarith
      · simp only [sub_zero, one_mul, zero_mul, add_zero, ne_eq, sub_eq_zero]
        intro h0
        have hj' : p = e.symm (.inr j) := by rw [← hj, e.symm_apply_apply]
        have hk' : q = e.symm (.inr k) := by rw [← hk, e.symm_apply_apply]
        rw [hj', hk'] at h0 hne'
        exact hne' (congrArg _ (congrArg _ ((hF₀.band u).top_strictMono.injective h0)))
      · simpa [sub_eq_zero] using hne p q hne' hp hq
    have hcX : ∀ p, ContinuousOn (fun u => X u p) univ := fun p =>
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
        ((hF₀.smooth (.inl p.1)).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun u _ => ⟨mem_univ _, by obtain ⟨i, b⟩ := p; fin_cases b <;> simp [slabTimes]⟩)
    obtain ⟨g, hg, hbound⟩ := (isCompact_Icc.prod hJ).exists_forall_le'
      (f := fun x : ℝ × ℝ => |(1 - x.2) * (X x.1 p - X x.1 q) + x.2 * (T p - T q)|)
      (((continuousOn_const.sub continuousOn_snd).mul
        (((hcX p).comp continuousOn_fst fun _ _ => mem_univ _).sub
          ((hcX q).comp continuousOn_fst fun _ _ => mem_univ _))).add
        (continuousOn_snd.mul continuousOn_const)).abs hpos
    filter_upwards [Ioo_mem_nhdsGT (half_pos hg)] with μ hμ _ _ _ u hu x hx hor
    linarith [hbound (u, x) ⟨hu, hx, hor⟩, hμ.2]
  obtain ⟨μ, hμ, hμ'⟩ :=
    ((eventually_all.2 fun p => eventually_all.2 (hgap p)).and eventually_mem_nhdsWithin).exists
  -- a bound for the distance from the picture plane
  obtain ⟨ν, hν⟩ : ∃ ν, ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |F₀ (.inl i) (u, t) 1| ≤ ν := by
    have : ∀ i, ∀ᶠ ν in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        |F₀ (.inl i) (u, t) 1| ≤ ν := fun i => by
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
        ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn
          (hF₀.smooth (.inl i)).continuousOn).abs).mono
            (Set.prod_mono (subset_univ (Icc (0 : ℝ) 1)) (subset_refl (Icc (0 : ℝ) 1))))
      filter_upwards [eventually_ge_atTop C] with ν hν u hu t ht
      exact (hC ⟨(u, t), ⟨hu, ht⟩, rfl⟩).trans hν
    exact (eventually_all.2 this).exists
  filter_upwards [hF₀.eventually_topZone hμ', eventually_mem_nhdsWithin] with η hzone hη
  filter_upwards [eventually_gt_atTop (max ν 0)] with K hK
  have hK' := max_lt_iff.1 hK
  have hz : ∀ u, IsBraidZone e η T (pushSigns K σ) fun c t => F₀ c (φ u, t) := fun u =>
    .of_margin (μ := μ) (ν := ν) hη
      (fun i t ht hlt => ((hzone _ (hφ u)).1 i t ht hlt).imp fun b hb =>
        ⟨hb.1, hb.2.1, hb.2.2 0, hν i _ (hφ u) t ht⟩)
      (hzone _ (hφ u)).2
      (fun p q hpq hp hq x hx hor => hμ p q hpq hp hq _ (hφ u) x hx (hor.imp_left fun hs => by
        by_contra hne
        cases h₁ : σ p <;> cases h₂ : σ q <;> simp [h₁, h₂, pushSigns] at hne hs <;> linarith))
      fun p q _ _ hs => by
        cases h₁ : σ p <;> cases h₂ : σ q <;>
          simp [pushSigns, h₁, h₂, sub_eq_add_neg] at hs ⊢
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
  have hnum : ∀ u, IsEndNumbering (fun p => (e p).isRight)
      (fun p => if (e p).isRight then T p else X u p) e' := by
    refine fun u => ⟨he.isRight_eq, fun j k hjk => ?_, fun j k hjk => ?_⟩
    · have hr : ∀ j, (e (e'.symm (.inl j))).isRight = false := fun j => by
        rw [← he.isRight_eq]; simp
      obtain ⟨j', hj⟩ := Sum.isLeft_iff.1 (Sum.not_isRight.1 (by rw [hr j]; simp))
      obtain ⟨k', hk⟩ := Sum.isLeft_iff.1 (Sum.not_isRight.1 (by rw [hr k]; simp))
      have := he.bottom_strictMono hjk
      simp [hj, hk, tangleBoundaryPoint] at this
      simp only [hr, Bool.false_eq_true, if_false]
      simpa [X, ← hj, ← hk] using (hF₀.band u).bottom_strictMono this
    · have hr : ∀ j, (e (e'.symm (.inr j))).isRight = true := fun j => by
        rw [← he.isRight_eq]; simp
      simpa [hr] using he.top_strictMono hjk
  have hfam := hF.topBraid (T := fun _ => T) (sgn := fun _ => pushSigns K σ) (η := η)
    (fun _ => contDiff_const) (fun _ => contDiff_const) hz fun u => hnum (φ u)
  have he₁ : ∀ c, ∀ t ∈ slabTimes c, F₀ c (φ 1, t) = γ' c t ∧ G₀ c (φ 1, t) = W' c t :=
    fun c t ht => by rw [o]; exact (h₀ c t ht).2
  have he₀ : ∀ c, ∀ t ∈ slabTimes c, F₀ c (φ 0, t) = γ c t ∧ G₀ c (φ 0, t) = W c t :=
    fun c t ht => by rw [z]; exact (h₀ c t ht).1
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have key : ∀ {u : ℝ} {δ V : Fin a ⊕ Fin l → ℝ → E},
      (∀ c, ∀ t ∈ slabTimes c, F₀ c (φ u, t) = δ c t ∧ G₀ c (φ u, t) = V c t) → ∀ c,
      ∀ t ∈ slabTimes c,
        topBraidCurve e η T (pushSigns K σ) (fun c t => F₀ c (φ u, t)) c t =
            topBraidCurve e η T (pushSigns K σ) δ c t ∧
          topBraidField e η T (pushSigns K σ) (fun c t => F₀ c (φ u, t))
              (fun c t => G₀ c (φ u, t)) c t =
            topBraidField e η T (pushSigns K σ) δ V c t := by
    intro u δ V hu c t ht
    rcases c with i | i
    · obtain ⟨e₁, e₂⟩ := hu (.inl i) t ht
      have hd : shearData e T (pushSigns K σ) (fun c t => F₀ c (φ u, t)) i t =
          shearData e T (pushSigns K σ) δ i t := Finset.sum_congr rfl fun b _ => by
        simp only [(hu (.inl i) _ (hb b)).1]
      simp only [topBraidCurve, topBraidField, hd, e₁, e₂, and_self]
    · exact hu (.inr i) t ht
  refine ⟨?_, _, _, hfam, fun c t ht => ⟨key he₀ c t ht, key he₁ c t ht⟩⟩
  have hz1 := hz 1
  exact
  { pos := hη
    zone := fun i t ht hlt => hz1.zone i t ht (by rw [(he₁ (.inl i) t ht).1]; exact hlt)
    circle := fun i t => by
      have := hz1.circle i t
      rwa [(he₁ (.inr i) t (mem_univ t)).1] at this
    apart := fun i j b b' s hs t ht hne hr hr' hb₁ hb₂ hlt heq => by
      have e₁ := (he₁ (.inl i) s hs).1
      have e₂ := (he₁ (.inl j) t ht).1
      have := hz1.apart i j b b' s hs t ht hne hr hr' hb₁ hb₂
      simp only [e₁, e₂, (he₁ (.inl i) _ (hb b)).1, (he₁ (.inl j) _ (hb b')).1] at this
      exact this hlt heq }

end Canon
