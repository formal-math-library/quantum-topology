import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.SideDisc
import Canon.Other.Proofs.Lemmas.Topology.Plane.ArcStraightening
import Canon.Other.Proofs.Lemmas.Topology.Plane.EnlargedDisc

/-!
# Robust low discs

The upper half of a low disc is pushed out of the disc, where the function is positive, and its
ends run down to the frontier just beyond the two zeros. This gives a robust low disc, and robust
low discs persist when the function is changed a little, by a constant on the frontier.

## Main results

* `Canon.IsRobustLowDisc.eventually`: robust low discs are stable.
* `Canon.IsLowDisc.exists_isRobustLowDisc`: a low disc gives a robust one.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace Canon

variable {Ω : Set ℂ} {G : ℂ → ℝ} {P : ℂ → ℂ}

/-- A robust low disc stays one when the function moves a little, on the frontier by a constant. -/
theorem IsRobustLowDisc.eventually {T : Type*} [TopologicalSpace T] {F : T → ℂ → ℝ} {t₀ : T}
    (hc : IsClosed Ω) (hF : ContinuousOn (fun p : T × ℂ => F p.1 p.2) (univ ×ˢ Ω))
    (hfr : ∀ t, ∀ z ∈ frontier Ω, ∀ z' ∈ frontier Ω, F t z - F t z' = F t₀ z - F t₀ z')
    (hP : IsRobustLowDisc Ω (F t₀) P) : ∀ᶠ t in 𝓝 t₀, IsRobustLowDisc Ω (F t) P := by
  obtain ⟨a, a', b', b, ha, haa, hab, hbb, hb, hanti, hmono, hleft, hright, hmid⟩ := hP.dip
  have tube : ∀ (f : ℝ → ℂ) (s : Set ℝ) (V : Set ℝ), IsCompact s → ContinuousOn f s →
      MapsTo f s Ω → IsOpen V → (∀ r ∈ s, F t₀ (f r) ∈ V) →
      ∀ᶠ t in 𝓝 t₀, ∀ r ∈ s, F t (f r) ∈ V := by
    intro f s V hs hf hm hV h
    refine (IsCompact.eventually_forall_of_forall_eventually hs
      (P := fun t r => r ∈ s → F t (f r) ∈ V) fun r hr => ?_).mono fun t ht r hr => ht r hr hr
    have hcont : ContinuousWithinAt (fun p : T × ℝ => F p.1 (f p.2)) (univ ×ˢ s) (t₀, r) :=
      (hF.comp (continuousOn_fst.prodMk (hf.comp continuousOn_snd fun p hp => hp.2))
        fun p hp => ⟨trivial, hm hp.2⟩) _ ⟨trivial, hr⟩
    exact (eventually_nhdsWithin_iff.1 (hcont.eventually (hV.mem_nhds (h r hr)))).mono
      fun p hp hr => hp ⟨trivial, hr⟩
  have hl : ∀ u v, 0 ≤ u → v ≤ 1 → MapsTo (lowerRim P) (Icc u v) Ω := fun u v hu hv r hr =>
    hc.frontier_subset (hP.lower r ⟨hu.trans hr.1, hr.2.trans hv⟩)
  have hlc : ∀ u v, 0 ≤ u → v ≤ 1 → ContinuousOn (lowerRim P) (Icc u v) := fun u v hu hv =>
    hP.continuousOn_lowerRim.mono (Icc_subset_Icc hu hv)
  have hu : MapsTo (upperRim P) (Icc 0 1) Ω := fun r hr => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr
    · exact IsSideDisc.upperRim_zero P ▸
        hc.frontier_subset (hP.lower 1 (right_mem_Icc.2 zero_le_one))
    · exact IsSideDisc.upperRim_one P ▸ hc.frontier_subset (hP.lower 0 (left_mem_Icc.2 zero_le_one))
    · exact interior_subset (hP.upper r hr)
  filter_upwards [tube _ _ _ isCompact_Icc hP.continuousOn_upperRim hu isOpen_Ioi hP.upper_pos,
    tube _ _ _ isCompact_Icc (hlc 0 a le_rfl (by linarith)) (hl 0 a le_rfl (by linarith))
      isOpen_Ioi hleft,
    tube _ _ _ isCompact_Icc (hlc b 1 (by linarith) le_rfl) (hl b 1 (by linarith) le_rfl)
      isOpen_Ioi hright,
    tube _ _ _ isCompact_Icc (hlc a' b' (by linarith) (by linarith))
      (hl a' b' (by linarith) (by linarith)) isOpen_Iio hmid] with t h₁ h₂ h₃ h₄
  refine ⟨hP.toIsSideDisc, h₁, a, a', b', b, ha, haa, hab, hbb, hb,
    fun r hr s hs hrs => ?_, fun r hr s hs hrs => ?_, h₂, h₃, h₄⟩
  · linarith [hanti hr hs hrs, hfr t _ (hP.lower r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      _ (hP.lower s ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
  · linarith [hmono hr hs hrs, hfr t _ (hP.lower r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      _ (hP.lower s ⟨by linarith [hs.1], by linarith [hs.2]⟩)]

/-! ### Outside a low disc along its upper half -/

namespace IsLowDisc

/-- An end of the upper half, as a zero on the frontier. -/
theorem lowerRim_end (hP : IsLowDisc Ω G P) {q : ℝ} (hq : q = 0 ∨ q = 1) :
    lowerRim P q ∈ frontier Ω ∧ G (lowerRim P q) = 0 ∧
      lowerRim P q ∈ closure (upperRim P '' Ioo 0 1) := by
  have hcl : ∀ r ∈ Icc (0 : ℝ) 1, upperRim P r ∈ closure (upperRim P '' Ioo 0 1) := fun r hr =>
    ((hP.continuousOn_upperRim.mono (closure_Ioo zero_ne_one).le).image_closure)
      ⟨r, (closure_Ioo zero_ne_one).ge hr, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases hq with rfl | rfl
  · exact ⟨hP.lower 0 h0, IsSideDisc.upperRim_one P ▸ hP.upper_eq 1 h1,
      IsSideDisc.upperRim_one P ▸ hcl 1 h1⟩
  · exact ⟨hP.lower 1 h1, IsSideDisc.upperRim_zero P ▸ hP.upper_eq 0 h0,
      IsSideDisc.upperRim_zero P ▸ hcl 0 h0⟩

/-- The open upper half is a whole arc of the level. -/
theorem subset_upper (hP : IsLowDisc Ω G P) (h : IsRegularLevel Ω G) {S : Set ℂ}
    (hS : IsPreconnected S) (hSZ : S ⊆ {z | z ∈ interior Ω ∧ G z = 0})
    (hne : (S ∩ upperRim P '' Ioo 0 1).Nonempty) : S ⊆ upperRim P '' Ioo 0 1 := by
  set A := upperRim P '' Ioo 0 1
  have hA : IsPreconnected A :=
    isPreconnected_Ioo.image _ (hP.continuousOn_upperRim.mono Ioo_subset_Icc_self)
  have hAZ : A ⊆ {z | z ∈ interior Ω ∧ G z = 0} := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨hP.upper r hr, hP.upper_eq r (Ioo_subset_Icc_self hr)⟩
  obtain ⟨hy, hy0, hyA⟩ := hP.lowerRim_end (.inr rfl : (1 : ℝ) = 0 ∨ _)
  obtain ⟨hx, hx0, hxA⟩ := hP.lowerRim_end (.inl rfl : (0 : ℝ) = 0 ∨ _)
  obtain ⟨e, hec, hei, he0, he1, -, heZ, heS⟩ := h.exists_arc hy hy0
  have hcl : e 0 ∈ closure (e '' Ioo 0 1) :=
    ((hec.mono (closure_Ioo zero_ne_one).le).image_closure)
      ⟨0, (closure_Ioo zero_ne_one).ge (left_mem_Icc.2 zero_le_one), rfl⟩
  obtain ⟨S₀, hS₀, hS₀Z, hmeet⟩ := h.exists_germ hy hy0
  have hS₀e := heS S₀ hS₀ hS₀Z (hmeet _ heZ (he0 ▸ hcl))
  have hAe : A ⊆ e '' Ioo 0 1 := by
    obtain ⟨p, hp, hpA⟩ := hmeet A hAZ hyA
    exact heS A hA hAZ ⟨p, hpA, hS₀e hp⟩
  -- the other end of the arc is the other end of the half
  have hclA : closure A ⊆ e '' Icc 0 1 := closure_minimal
    (hAe.trans (image_mono Ioo_subset_Icc_self)) (isCompact_Icc.image_of_continuousOn hec).isClosed
  have hxe : e 1 = lowerRim P 0 := by
    obtain ⟨c, hc, hce⟩ := hclA hxA
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hc with rfl | rfl | hc
    · exact absurd (hP.injOn_lowerRim (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
        (he0.symm.trans hce)) one_ne_zero
    · exact hce
    · exact absurd (heZ ⟨c, hc, rfl⟩).1 (hce ▸ hx.2)
  obtain ⟨p, hpS, hpA⟩ := hne
  refine (heS S hS hSZ ⟨p, hpS, hAe hpA⟩).trans ?_
  rintro _ ⟨s, hs, rfl⟩
  by_contra hsA
  have hclosed : ∀ u v, 0 ≤ u → v ≤ 1 → IsClosed (e '' Icc u v) := fun u v hu hv =>
    (isCompact_Icc.image_of_continuousOn (hec.mono (Icc_subset_Icc hu hv))).isClosed
  have hcov : A ⊆ e '' Icc 0 s ∪ e '' Icc s 1 := by
    rw [← image_union, Icc_union_Icc_eq_Icc hs.1.le hs.2.le]
    exact hAe.trans (image_mono Ioo_subset_Icc_self)
  have hsep : A ∩ (e '' Icc 0 s ∩ e '' Icc s 1) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨hA', ⟨c, hc, rfl⟩, d, hd, hdc⟩
    have hdc' := hei ⟨hs.1.le.trans hd.1, hd.2⟩ ⟨hc.1, hc.2.trans hs.2.le⟩ hdc
    exact hsA (show e s ∈ A from le_antisymm hc.2 (hdc' ▸ hd.1) ▸ hA')
  have hend : ∀ u v q, 0 ≤ u → v ≤ 1 → q ∈ Icc (0 : ℝ) 1 → q ∉ Icc u v → e q ∈ closure A →
      ¬A ⊆ e '' Icc u v := fun u v q hu hv hq hqv hcl' hsub => by
    obtain ⟨c, hc, hce⟩ := closure_minimal hsub (hclosed u v hu hv) hcl'
    exact hqv (hei ⟨hu.trans hc.1, hc.2.trans hv⟩ hq hce ▸ hc)
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hA) _ _ (hclosed 0 s le_rfl hs.2.le)
    (hclosed s 1 hs.1.le le_rfl) hcov hsep with h₁ | h₁
  · exact hend 0 s 1 le_rfl hs.2.le (right_mem_Icc.2 zero_le_one)
      (fun h' => hs.2.not_ge h'.2) (hxe.symm ▸ hxA) h₁
  · exact hend s 1 0 hs.1.le le_rfl (left_mem_Icc.2 zero_le_one)
      (fun h' => hs.1.not_ge h'.1) (he0.symm ▸ hyA) h₁

/-- An inner point near an end of the upper half that is outside the disc is above the level. -/
theorem pos_of_notMem (hP : IsLowDisc Ω G P) (h : IsRegularLevel Ω G) {q : ℝ} (hq : q = 0 ∨ q = 1)
    {ψ : ℂ → ℂ} (hψ : IsOpenEmbedding ψ) (h0 : ψ 0 = lowerRim P q)
    (hΩ : ∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im) (hz : ∀ w, 0 ≤ w.im → (G (ψ w) = 0 ↔ w.re = 0))
    (hpos : ∀ w, 0 ≤ w.im → (0 < G (ψ w) ↔ 0 < w.re)) {w : ℂ} (hw : 0 < w.im)
    (hout : ψ w ∉ P '' closedBall 0 1) : 0 < G (ψ w) := by
  by_contra hle
  have hre : w.re ≤ 0 := not_lt.1 fun hr => hle ((hpos w hw.le).2 hr)
  have hint : ∀ v : ℂ, 0 < v.im → ψ v ∈ interior Ω := fun v hv =>
    (mem_interior_iff_of_chart hψ hΩ v).2 hv
  have hupA : ∀ r ∈ Ioo (0 : ℝ) 1, upperRim P r ∈ P '' closedBall 0 1 := fun r _ =>
    ⟨_, exp_mem_closedBall _, rfl⟩
  obtain ⟨-, -, hcl⟩ := hP.lowerRim_end hq
  rcases hre.eq_or_lt with hre | hre
  · -- the line of zeros is the upper half
    set L := ψ '' ({v : ℂ | v.re = 0} ∩ {v | 0 < v.im})
    have hL : IsPreconnected L := ((convex_hyperplane Complex.reLm.isLinear 0).inter
      (convex_halfSpace_im_gt 0)).isPreconnected.image _ hψ.continuous.continuousOn
    have hLZ : L ⊆ {z | z ∈ interior Ω ∧ G z = 0} := by
      rintro _ ⟨v, ⟨hv, hvi⟩, rfl⟩
      exact ⟨hint v hvi, (hz v (mem_ofPred.1 hvi).le).2 hv⟩
    obtain ⟨_, ⟨v, rfl⟩, r, hr, hrv⟩ :=
      mem_closure_iff_nhds.1 hcl _ (hψ.isOpen_range.mem_nhds ⟨0, h0⟩)
    have hvi := (mem_interior_iff_of_chart hψ hΩ v).1 (hrv ▸ hP.upper r hr)
    have hv0 := (hz v hvi.le).1 (hrv ▸ hP.upper_eq r (Ioo_subset_Icc_self hr))
    obtain ⟨r', hr', e⟩ := hP.subset_upper h hL hLZ ⟨ψ v, ⟨v, ⟨hv0, hvi⟩, rfl⟩, ⟨r, hr, hrv⟩⟩
      ⟨w, ⟨hre, hw⟩, rfl⟩
    exact hout (e ▸ hupA r' hr')
  · -- the quadrant below the level is in the disc
    set Q := ψ '' ({v : ℂ | v.re < 0} ∩ {v | 0 < v.im})
    have hQi : Q ⊆ interior Ω := by
      rintro _ ⟨v, hv, rfl⟩
      exact hint v hv.2
    have hQup : ∀ r ∈ Ioo (0 : ℝ) 1, upperRim P r ∉ Q := by
      rintro r hr ⟨v, ⟨hv, hvi⟩, e⟩
      exact (mem_ofPred.1 hv).ne
        ((hz v (mem_ofPred.1 hvi).le).1 (e ▸ hP.upper_eq r (Ioo_subset_Icc_self hr)))
    obtain ⟨_, ⟨v, rfl⟩, r, hr, hrv⟩ := mem_closure_iff_nhds.1
      (show lowerRim P q ∈ closure (lowerRim P '' Ioo 0 1) from
        ((hP.continuousOn_lowerRim.mono (closure_Ioo zero_ne_one).le).image_closure)
          ⟨q, (closure_Ioo zero_ne_one).ge (by rcases hq with rfl | rfl <;> simp), rfl⟩)
      _ (hψ.isOpen_range.mem_nhds ⟨0, h0⟩)
    have hvi : v.im = 0 :=
      (mem_frontier_iff_of_chart hψ hΩ h.isClosed v).1 (hrv ▸ hP.lower r (Ioo_subset_Icc_self hr))
    have hvG := hP.lower_neg r hr
    rw [hrv] at hvG
    have hvre : v.re < 0 := lt_of_le_of_ne (not_lt.1 fun hh => hvG.not_gt ((hpos v hvi.ge).2 hh))
      fun hh => hvG.ne ((hz v hvi.ge).2 hh)
    obtain ⟨δ, hδ, hball⟩ := hP.toIsSideDisc.exists_nhds_subset hr
      (ψ := ψ ∘ Homeomorph.addRight v) (hψ.comp (Homeomorph.isOpenEmbedding _)) (by simp [hrv])
      fun u => by simp [hΩ, hvi]
    have hmem : ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hsub := hP.toIsSideDisc.subset_image_ball (S := Q) (((convex_halfSpace_re_lt 0).inter
      (convex_halfSpace_im_gt 0)).isPreconnected.image _ hψ.continuous.continuousOn) hQi hQup
      ⟨_, ⟨((δ / 2 : ℝ) : ℂ) * Complex.I + v, by simp [hvre, hvi, half_pos hδ], rfl⟩,
        hball _ hmem (by simp [half_pos hδ])⟩
    exact hout (image_mono ball_subset_closedBall (hsub ⟨w, ⟨hre, hw⟩, rfl⟩))

variable {R : ℝ} {H : ℂ → ℂ}

/-- Just outside the upper half the function has one sign, which at the ends is positive. -/
theorem exists_nhds_outer (hP : IsLowDisc Ω G P) (h : IsRegularLevel Ω G) (hR : 1 < R)
    (hHc : ContinuousOn H (closedBall 0 R)) (hHi : InjOn H (closedBall 0 R))
    (hHP : EqOn H P (closedBall 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ w in 𝓝 (Circle.exp (π * r) : ℂ), 1 < ‖w‖ → H w ∈ interior Ω ∧ 0 < G (H w) := by
  let p : ℝ → ℂ := fun r => Circle.exp (π * r)
  have hp : ∀ r, p r ∈ ball (0 : ℂ) R := fun r =>
    mem_ball_zero_iff.2 ((Circle.norm_coe _).trans_lt hR)
  have hHp : ∀ r, H (p r) = upperRim P r := fun r => hHP (exp_mem_closedBall _)
  have hHat : ∀ r, ContinuousAt H (p r) := fun r =>
    (hHc.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds (hp r))
  have hout : ∀ w ∈ ball (0 : ℂ) R, 1 < ‖w‖ → H w ∉ P '' closedBall 0 1 := by
    rintro w hw h1 ⟨v, hv, e⟩
    rw [← hHP hv] at e
    exact h1.not_ge (mem_closedBall_zero_iff.1
      (hHi (closedBall_subset_closedBall hR.le hv) (ball_subset_closedBall hw) e ▸ hv))
  -- near each point one sign
  have hlocal : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∀ᶠ w in 𝓝 (p r), 1 < ‖w‖ → H w ∈ interior Ω ∧ 0 < G (H w)) ∨
        ∀ᶠ w in 𝓝 (p r), 1 < ‖w‖ → H w ∈ interior Ω ∧ G (H w) < 0 := by
    intro r hr
    obtain ⟨ψ, hψ, h0, hrange, hz⟩ :=
      h.exists_interior_chart _ (hP.upper r hr) (hP.upper_eq r (Ioo_subset_Icc_self hr))
    have hint : ∀ v, ψ v ∈ interior Ω := fun v =>
      interior_maximal hrange hψ.isOpen_range (mem_range_self v)
    set L := ψ '' {v : ℂ | v.re = 0}
    have hLA : L ⊆ upperRim P '' Ioo 0 1 := hP.subset_upper h
      ((convex_hyperplane Complex.reLm.isLinear 0).isPreconnected.image _
        hψ.continuous.continuousOn)
      (by rintro _ ⟨v, hv, rfl⟩; exact ⟨hint v, (hz v).2 hv⟩)
      ⟨ψ 0, ⟨0, rfl, rfl⟩, ⟨r, hr, h0.symm⟩⟩
    have hball : Disjoint (P '' ball 0 1) (upperRim P '' Ioo 0 1) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ ⟨s, -, e⟩
      have := hP.injOn (exp_mem_closedBall _) (ball_subset_closedBall hv) e
      rw [← this, mem_ball_zero_iff, Circle.norm_coe] at hv
      exact lt_irrefl _ hv
    -- one of the two halves is in the disc
    obtain ⟨σ, hσ, hin⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ v, 0 < σ * v.re → ψ v ∈ P '' ball 0 1 := by
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := mem_closure_iff_nhds.1
        (show upperRim P r ∈ closure (P '' ball 0 1) from
          (hP.continuousOn.mono closure_ball_subset_closedBall).image_closure
            ⟨_, (closure_ball (0 : ℂ) one_ne_zero).ge (exp_mem_closedBall _), rfl⟩)
        _ (hψ.isOpen_range.mem_nhds ⟨0, h0⟩)
      have hne : v.re ≠ 0 := fun h' => disjoint_left.1 hball hv (hLA ⟨v, h', rfl⟩)
      refine ⟨v.re, hne, fun u hu => ?_⟩
      have hhalf : IsPreconnected (ψ '' {u : ℂ | 0 < v.re * u.re}) :=
        (convex_halfSpace_gt (v.re • Complex.reLm).isLinear 0).isPreconnected.image _
          hψ.continuous.continuousOn
      refine hP.toIsSideDisc.subset_image_ball hhalf
        (by rintro _ ⟨u, -, rfl⟩; exact hint u) ?_
        ⟨ψ v, ⟨v, mul_self_pos.2 hne, rfl⟩, hv⟩ ⟨u, hu, rfl⟩
      rintro s hs ⟨u', hu', e⟩
      have := (hz u').1 (e ▸ hP.upper_eq s (Ioo_subset_Icc_self hs))
      simp [this] at hu'
    set V := ψ '' {v : ℂ | σ * v.re < 0}
    have hev : ∀ᶠ w in 𝓝 (p r), 1 < ‖w‖ → H w ∈ V := by
      filter_upwards [isOpen_ball.mem_nhds (hp r),
        (hHat r).preimage_mem_nhds (hψ.isOpen_range.mem_nhds ⟨0, h0.trans (hHp r).symm⟩)]
        with w hw hwr h1
      obtain ⟨v, hv⟩ := hwr
      refine ⟨v, ?_, hv⟩
      rcases lt_trichotomy (σ * v.re) 0 with h' | h' | h'
      · exact h'
      · obtain ⟨s, -, e⟩ := hLA ⟨v, (mul_eq_zero.1 h').resolve_left hσ, rfl⟩
        exact absurd ⟨_, exp_mem_closedBall _, e.trans hv⟩ (hout w hw h1)
      · exact absurd (hv ▸ image_mono ball_subset_closedBall (hin v h')) (hout w hw h1)
    have hV : IsPreconnected V := (convex_halfSpace_lt (σ • Complex.reLm).isLinear 0)
      |>.isPreconnected.image _ hψ.continuous.continuousOn
    have hVi : V ⊆ interior Ω := by rintro _ ⟨u, -, rfl⟩; exact hint u
    have hsign : (∀ z ∈ V, 0 < G z) ∨ ∀ z ∈ V, G z < 0 := by
      by_contra! hne
      obtain ⟨⟨z, hz₁, hz₁'⟩, z', hz₂, hz₂'⟩ := hne
      obtain ⟨z₀, hz₀, e⟩ := hV.intermediate_value hz₁ hz₂
        (h.continuousOn.mono (hVi.trans interior_subset)) ⟨hz₁', hz₂'⟩
      obtain ⟨u, hu, rfl⟩ := hz₀
      simp [(hz u).1 e] at hu
    exact hsign.imp (fun hs => hev.mono fun w hw h1 => ⟨hVi (hw h1), hs _ (hw h1)⟩)
      fun hs => hev.mono fun w hw h1 => ⟨hVi (hw h1), hs _ (hw h1)⟩
  have hpc : Continuous p := by fun_prop
  have hopen : ∀ S : Set ℂ, IsOpen {r | ∀ᶠ w in 𝓝 (p r), 1 < ‖w‖ → w ∈ S} := fun S =>
    isOpen_setOfPred_eventually_nhds.preimage hpc
  -- points just outside
  have happ : ∀ r, ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), 1 < ‖(t : ℂ) * p r‖ ∧ 1 < t := fun r =>
    eventually_nhdsWithin_of_forall fun t (ht : 1 < t) => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans ht)]
      exact ⟨ht, ht⟩
  have htend : ∀ r, Tendsto (fun t : ℝ => (t : ℂ) * p r) (𝓝[>] 1) (𝓝 (p r)) := fun r => by
    refine (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    have := (Complex.continuous_ofReal.mul (continuous_const (y := p r))).tendsto (1 : ℝ)
    simpa only [Pi.mul_def, Complex.ofReal_one, one_mul] using this
  rcases isPreconnected_Ioo.subset_or_subset (hopen {w | H w ∈ interior Ω ∧ 0 < G (H w)})
    (hopen {w | H w ∈ interior Ω ∧ G (H w) < 0})
    (disjoint_left.2 fun s h₁ h₂ => by
      obtain ⟨t, ⟨a, b⟩, ht, -⟩ :=
        ((((htend s).eventually h₁).and ((htend s).eventually h₂)).and (happ s)).exists
      linarith [(a ht).2, (b ht).2])
    (fun r hr => hlocal r hr) with hall | hall
  · exact hall hr
  -- near the end `1` it is positive
  exfalso
  obtain ⟨hy, hy0, -⟩ := hP.lowerRim_end (.inr rfl : (1 : ℝ) = 0 ∨ _)
  obtain ⟨ψ, hψ, h0, hΩ, hz, hpos, -⟩ := h.exists_frontier_chart _ hy hy0
  have hend : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧ H (p s) ∈ range ψ := by
    refine Filter.Eventually.and (Ioo_mem_nhdsGT one_pos) (nhdsWithin_le_nhds ?_)
    exact ((hHat 0).comp hpc.continuousAt).preimage_mem_nhds (hψ.isOpen_range.mem_nhds
      ⟨0, h0.trans ((hHp 0).trans (IsSideDisc.upperRim_zero P)).symm⟩)
  obtain ⟨s, hs, hsr⟩ := hend.exists
  obtain ⟨t, ⟨⟨hneg, hran⟩, hball⟩, ht, -⟩ :=
    (((((htend s).eventually (hall hs)).and
      ((htend s).eventually ((hHat s).preimage_mem_nhds (hψ.isOpen_range.mem_nhds hsr)))).and
      ((htend s).eventually (isOpen_ball.mem_nhds (hp s)))).and (happ s)).exists
  obtain ⟨hi, hG⟩ := hneg ht
  obtain ⟨v, hv⟩ := hran
  have := hP.pos_of_notMem h (.inr rfl) hψ h0 hΩ hz hpos
    ((mem_interior_iff_of_chart hψ hΩ v).1 (hv ▸ hi)) (hv ▸ hout _ hball ht)
  rw [hv] at this
  linarith

end IsLowDisc

/-! ### The robust disc -/

/-- Points off a closed disc in the plane are joined to any other by a path off it. -/
private theorem exists_compact_connected_avoiding {P : ℂ → ℂ}
    (hc : ContinuousOn P (closedBall 0 1)) (hi : InjOn P (closedBall 0 1)) {a b : ℂ}
    (ha : a ∉ P '' closedBall 0 1) (hb : b ∉ P '' closedBall 0 1) :
    ∃ C : Set ℂ, IsCompact C ∧ IsPreconnected C ∧ a ∈ C ∧ b ∈ C ∧
      Disjoint C (P '' closedBall 0 1) := by
  set K := P '' closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn hc
  have hlog : HasLogOn (fun z => (z - a) / (z - b)) K := by
    have hq : HasLogOn (fun w => (P w - a) / (P w - b)) (closedBall (0 : ℂ) 1) :=
      hasLogOn_of_convex (convex_closedBall _ _)
        ((hc.sub continuousOn_const).div (hc.sub continuousOn_const)
          fun w hw => sub_ne_zero.2 fun e => hb ⟨w, hw, e⟩)
        fun w hw => div_ne_zero (sub_ne_zero.2 fun e => ha ⟨w, hw, e⟩)
          (sub_ne_zero.2 fun e => hb ⟨w, hw, e⟩)
    refine (hq.comp (continuousOn_invFunOn_of_isCompact (isCompact_closedBall _ _) hc hi)
      fun z hz => Function.invFunOn_mem hz).congr fun z hz => ?_
    simp only [Function.comp_apply, Function.invFunOn_eq hz]
  have he := connectedComponentIn_eq_of_hasLogOn hK ha hb hlog
  have hopen : IsOpen (connectedComponentIn Kᶜ a) :=
    hK.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨γ, hγ⟩ := (hopen.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2
    ha)).joinedIn a (mem_connectedComponentIn ha) b (he ▸ mem_connectedComponentIn hb)
  exact ⟨range γ, isCompact_range γ.continuous, isPreconnected_range γ.continuous,
    ⟨0, γ.source⟩, ⟨1, γ.target⟩, disjoint_left.2 fun z ⟨t, ht⟩ hzK =>
      (connectedComponentIn_subset _ _ (ht ▸ hγ t) : z ∈ Kᶜ) hzK⟩

/-- The lower half of a robust disc: a piece of a low disc's lower half, lengthened beyond both
ends along the frontier. -/
private theorem exists_lower_arc (hP : IsLowDisc Ω G P) (h : IsRegularLevel Ω G) {ψ φ : ℂ → ℂ}
    (hψ : IsOpenEmbedding ψ) (hψ0 : ψ 0 = lowerRim P 0) (hψΩ : ∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im)
    (hψz : ∀ w, 0 ≤ w.im → (0 < G (ψ w) ↔ 0 < w.re)) (hψm : StrictMono fun s : ℝ => G (ψ s))
    (hφ : IsOpenEmbedding φ) (hφ0 : φ 0 = lowerRim P 1) (hφΩ : ∀ w, φ w ∈ Ω ↔ 0 ≤ w.im)
    (hφz : ∀ w, 0 ≤ w.im → (0 < G (φ w) ↔ 0 < w.re)) (hφm : StrictMono fun s : ℝ => G (φ s))
    {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (hde : ∀ s ∈ Icc (0 : ℝ) d, ∀ t ∈ Icc (0 : ℝ) e, ψ s ≠ φ t) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ InjOn L (Icc 0 1) ∧ L 0 = ψ d ∧ L 1 = φ e ∧
      (∀ r ∈ Icc (0 : ℝ) 1, L r ∈ frontier Ω) ∧
      (L '' Icc 0 1 ⊆ (fun s : ℝ => ψ s) '' Icc 0 d ∪ P '' closedBall 0 1 ∪
        (fun s : ℝ => φ s) '' Icc 0 e) ∧
      ∃ a a' b' b : ℝ, 0 < a ∧ a < a' ∧ a' ≤ b' ∧ b' < b ∧ b < 1 ∧
        StrictAntiOn (fun r => G (L r)) (Icc a a') ∧ StrictMonoOn (fun r => G (L r)) (Icc b' b) ∧
        (∀ r ∈ Icc 0 a, 0 < G (L r)) ∧ (∀ r ∈ Icc b 1, 0 < G (L r)) ∧
        ∀ r ∈ Icc a' b', G (L r) < 0 := by
  let L : ℝ → ℂ := fun r => if r ≤ 1 / 3 then ψ ((d * (1 - 3 * r) : ℝ) : ℂ) else
    if r ≤ 2 / 3 then lowerRim P (3 * r - 1) else φ ((e * (3 * r - 2) : ℝ) : ℂ)
  have h₁ : ∀ r ≤ (1 / 3 : ℝ), L r = ψ ((d * (1 - 3 * r) : ℝ) : ℂ) := fun r hr => if_pos hr
  have h₂ : ∀ r ∈ Icc (1 / 3 : ℝ) (2 / 3), L r = lowerRim P (3 * r - 1) := fun r hr => by
    rcases hr.1.eq_or_lt with rfl | hlt
    · rw [h₁ _ le_rfl]; norm_num [hψ0]
    · rw [show L r = _ from if_neg hlt.not_ge, if_pos hr.2]
  have h₃ : ∀ r, (2 / 3 : ℝ) ≤ r → L r = φ ((e * (3 * r - 2) : ℝ) : ℂ) := fun r hr => by
    rcases hr.eq_or_lt with rfl | hlt
    · rw [h₂ _ ⟨by norm_num, le_rfl⟩]; norm_num [hφ0]
    · rw [show L r = _ from if_neg (by linarith), if_neg hlt.not_ge]
  have h00 : G (lowerRim P 0) = 0 := (hP.lowerRim_end (.inl rfl)).2.1
  have h10 : G (lowerRim P 1) = 0 := (hP.lowerRim_end (.inr rfl)).2.1
  have hle : ∀ r ∈ Icc (0 : ℝ) 1, G (lowerRim P r) ≤ 0 := fun r hr => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr
    exacts [h00.le, h10.le, (hP.lower_neg r hr).le]
  have hp₁ : ∀ r < (1 / 3 : ℝ), 0 < G (L r) := fun r hr => by
    rw [h₁ r hr.le, hψz _ (by simp)]
    exact mul_pos hd (by linarith)
  have hp₃ : ∀ r, (2 / 3 : ℝ) < r → 0 < G (L r) := fun r hr => by
    rw [h₃ r hr.le, hφz _ (by simp)]
    exact mul_pos he (by linarith)
  have hp₂ : ∀ r ∈ Icc (1 / 3 : ℝ) (2 / 3), G (L r) ≤ 0 := fun r hr => by
    rw [h₂ r hr]
    exact hle _ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  -- along both ends the function is strictly monotone
  have hnear : ∀ {χ : ℂ → ℂ} (q : ℝ), (q = 0 ∨ q = 1) → IsOpenEmbedding χ → χ 0 = lowerRim P q →
      (∀ w, χ w ∈ Ω ↔ 0 ≤ w.im) → (∀ w, 0 ≤ w.im → (0 < G (χ w) ↔ 0 < w.re)) →
      ∃ (η : ℝ) (u : ℝ → ℝ), η ∈ Ioo (0 : ℝ) (1 / 2) ∧ u q = 0 ∧
        ContinuousOn u (Icc 0 1 ∩ closedBall q η) ∧ InjOn u (Icc 0 1 ∩ closedBall q η) ∧
        ∀ r ∈ Icc (0 : ℝ) 1 ∩ closedBall q η, lowerRim P r = χ (u r) ∧ u r ≤ 0 := by
    intro χ q hq hχ hχ0 hχΩ hχz
    have hqI : q ∈ Icc (0 : ℝ) 1 := by rcases hq with rfl | rfl <;> simp
    obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhdsWithin_iff.1
      ((hP.continuousOn_lowerRim q hqI).preimage_mem_nhdsWithin
        (hχ.isOpen_range.mem_nhds ⟨0, hχ0⟩))
    set η' := min (η / 2) (1 / 4)
    have hη' : 0 < η' := lt_min (half_pos hη) (by norm_num)
    set inv := Function.invFun χ
    have hmem : ∀ r ∈ Icc (0 : ℝ) 1 ∩ closedBall q η', lowerRim P r ∈ range χ := fun r hr =>
      hηsub ⟨closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hη)) hr.2, hr.1⟩
    have hre : ∀ r ∈ Icc (0 : ℝ) 1 ∩ closedBall q η',
        lowerRim P r = χ ((inv (lowerRim P r)).re : ℂ) ∧ (inv (lowerRim P r)).re ≤ 0 := by
      intro r hr
      have e := Function.invFun_eq (hmem r hr)
      have him := (mem_frontier_iff_of_chart hχ hχΩ h.isClosed _).1 (e.symm ▸ hP.lower r hr.1)
      have hw : inv (lowerRim P r) = ((inv (lowerRim P r)).re : ℂ) := Complex.ext rfl him
      refine ⟨(congrArg χ hw.symm).trans e |>.symm, not_lt.1 fun h' => ?_⟩
      exact (hle r hr.1).not_gt (e ▸ (hχz _ him.ge).2 h')
    refine ⟨η', fun r => (inv (lowerRim P r)).re, ⟨hη', (min_le_right _ _).trans_lt (by norm_num)⟩,
      ?_, ?_, fun r hr s hs e => ?_, hre⟩
    · simp [inv, ← hχ0, Function.leftInverse_invFun hχ.injective 0]
    · refine Complex.continuous_re.comp_continuousOn (ContinuousOn.comp' (t := range χ) ?_
        (hP.continuousOn_lowerRim.mono inter_subset_left) hmem)
      intro z hz
      refine ContinuousAt.continuousWithinAt ?_
      obtain ⟨v, rfl⟩ := hz
      exact hχ.continuousAt_iff.1 (by
        simp only [inv, Function.comp_def, Function.leftInverse_invFun hχ.injective _]
        exact continuousAt_id)
    · refine hP.injOn_lowerRim hr.1 hs.1 ?_
      rw [(hre r hr).1, (hre s hs).1]
      exact congrArg (fun x : ℝ => χ (x : ℂ)) e
  obtain ⟨η, u, hη, hu0, huc, hui, hu⟩ := hnear 0 (.inl rfl) hψ hψ0 hψΩ hψz
  obtain ⟨ζ, v, hζ, hv1, hvc, hvi, hv⟩ := hnear 1 (.inr rfl) hφ hφ0 hφΩ hφz
  have hIu : Icc 0 η ⊆ Icc (0 : ℝ) 1 ∩ closedBall 0 η := fun r hr =>
    ⟨⟨hr.1, by linarith [hr.2, hη.2]⟩, by simp [abs_of_nonneg hr.1, hr.2]⟩
  have hIv : Icc (1 - ζ) 1 ⊆ Icc (0 : ℝ) 1 ∩ closedBall 1 ζ := fun r hr =>
    ⟨⟨by linarith [hr.1, hζ.2], hr.2⟩, by
      simp [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hr.2)]
      linarith [hr.1]⟩
  have huA : StrictAntiOn u (Icc 0 η) := ContinuousOn.strictAntiOn_of_injOn_Icc hη.1.le
    (by rw [hu0]; exact (hu η (hIu (right_mem_Icc.2 hη.1.le))).2) (huc.mono hIu) (hui.mono hIu)
  have hvM : StrictMonoOn v (Icc (1 - ζ) 1) := ContinuousOn.strictMonoOn_of_injOn_Icc
    (by linarith [hζ.1]) (by rw [hv1]; exact (hv _ (hIv (left_mem_Icc.2 (by linarith [hζ.1])))).2)
    (hvc.mono hIv) (hvi.mono hIv)
  refine ⟨L, ?_, ?_, by rw [h₁ 0 (by norm_num)]; norm_num,
    by rw [h₃ 1 (by norm_num)]; norm_num, fun r hr => ?_, ?_,
    1 / 6, (1 + η) / 3, (2 - ζ) / 3, 5 / 6, by norm_num, by linarith [hη.1],
    by linarith [hη.2, hζ.2], by linarith [hζ.1], by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show Icc (0 : ℝ) 1 = Icc 0 (1 / 3) ∪ (Icc (1 / 3) (2 / 3) ∪ Icc (2 / 3) 1) by
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc
      isClosed_Icc) isClosed_Icc (isClosed_Icc.union isClosed_Icc)
    · exact (hψ.continuous.comp (by fun_prop)).continuousOn.congr fun r hr => h₁ r hr.2
    · exact (hP.continuousOn_lowerRim.comp (by fun_prop) fun r hr =>
        ⟨by linarith [hr.1], by linarith [hr.2]⟩).congr fun r hr => h₂ r hr
    · exact (hφ.continuous.comp (by fun_prop)).continuousOn.congr fun r hr => h₃ r hr.1
  · have key : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, r < s → L r ≠ L s := by
      intro r hr s hs hrs hrse
      rcases lt_or_ge s (1 / 3) with c | c
      · rw [h₁ r (by linarith), h₁ s c.le] at hrse
        have := hψ.injective hrse
        simp only [Complex.ofReal_inj, mul_eq_mul_left_iff] at this
        rcases this with h' | h' <;> linarith
      rcases le_or_gt s (2 / 3) with c' | c'
      · rcases lt_or_ge r (1 / 3) with c'' | c''
        · exact (hp₂ s ⟨c, c'⟩).not_gt (hrse ▸ hp₁ r c'')
        · rw [h₂ r ⟨c'', by linarith⟩, h₂ s ⟨c, c'⟩] at hrse
          have := hP.injOn_lowerRim ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hrse
          linarith
      rcases lt_or_ge r (1 / 3) with c'' | c''
      · rw [h₁ r c''.le, h₃ s c'.le] at hrse
        exact hde _ ⟨by nlinarith [hr.1], by nlinarith [hr.1]⟩ _
          ⟨by nlinarith, by nlinarith [hs.2]⟩ hrse
      rcases le_or_gt r (2 / 3) with c₃ | c₃
      · exact (hp₂ r ⟨c'', c₃⟩).not_gt (hrse ▸ hp₃ s c')
      · rw [h₃ r c₃.le, h₃ s c'.le] at hrse
        have := hφ.injective hrse
        simp only [Complex.ofReal_inj, mul_eq_mul_left_iff] at this
        rcases this with h' | h' <;> linarith
    intro r hr s hs hrse
    rcases lt_trichotomy r s with h' | h' | h'
    exacts [absurd hrse (key r hr s hs h'), h', absurd hrse.symm (key s hs r hr h')]
  · rcases le_or_gt r (1 / 3) with c | c
    · rw [h₁ r c]; exact (mem_frontier_iff_of_chart hψ hψΩ h.isClosed _).2 (by simp)
    rcases le_or_gt r (2 / 3) with c' | c'
    · rw [h₂ r ⟨c.le, c'⟩]; exact hP.lower _ ⟨by linarith, by linarith⟩
    · rw [h₃ r c'.le]; exact (mem_frontier_iff_of_chart hφ hφΩ h.isClosed _).2 (by simp)
  · rintro _ ⟨r, hr, rfl⟩
    rcases le_or_gt r (1 / 3) with c | c
    · exact .inl (.inl ⟨_, ⟨by nlinarith, by nlinarith [hr.1]⟩, (h₁ r c).symm⟩)
    rcases le_or_gt r (2 / 3) with c' | c'
    · exact .inl (.inr ⟨_, exp_mem_closedBall _, (h₂ r ⟨c.le, c'⟩).symm⟩)
    · exact .inr ⟨_, ⟨by nlinarith, by nlinarith [hr.2]⟩, (h₃ r c'.le).symm⟩
  · have A₁ : StrictAntiOn (fun r => G (L r)) (Icc (1 / 6) (1 / 3)) := fun r hr s hs hrs => by
      simp only [h₁ r hr.2, h₁ s hs.2]
      exact hψm (by nlinarith : d * (1 - 3 * s) < d * (1 - 3 * r))
    have A₂ : StrictAntiOn (fun r => G (L r)) (Icc (1 / 3) ((1 + η) / 3)) := fun r hr s hs hrs => by
      have I₁ : 3 * r - 1 ∈ Icc 0 η := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have I₂ : 3 * s - 1 ∈ Icc 0 η := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp only [h₂ r ⟨hr.1, by linarith [hr.2, hη.2]⟩, h₂ s ⟨hs.1, by linarith [hs.2, hη.2]⟩,
        (hu _ (hIu I₁)).1, (hu _ (hIu I₂)).1]
      exact hψm (huA I₁ I₂ (by linarith))
    rw [show Icc (1 / 6 : ℝ) ((1 + η) / 3) = Icc (1 / 6) (1 / 3) ∪ Icc (1 / 3) ((1 + η) / 3) by
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by linarith [hη.1])]]
    exact A₁.union A₂ (isGreatest_Icc (by norm_num)) (isLeast_Icc (by linarith [hη.1]))
  · have A₁ : StrictMonoOn (fun r => G (L r)) (Icc ((2 - ζ) / 3) (2 / 3)) := fun r hr s hs hrs => by
      have I₁ : 3 * r - 1 ∈ Icc (1 - ζ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have I₂ : 3 * s - 1 ∈ Icc (1 - ζ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp only [h₂ r ⟨by linarith [hr.1, hζ.2], hr.2⟩, h₂ s ⟨by linarith [hs.1, hζ.2], hs.2⟩,
        (hv _ (hIv I₁)).1, (hv _ (hIv I₂)).1]
      exact hφm (hvM I₁ I₂ (by linarith))
    have A₂ : StrictMonoOn (fun r => G (L r)) (Icc (2 / 3) (5 / 6)) := fun r hr s hs hrs => by
      simp only [h₃ r hr.1, h₃ s hs.1]
      exact hφm (by nlinarith : e * (3 * r - 2) < e * (3 * s - 2))
    rw [show Icc ((2 - ζ) / 3) (5 / 6 : ℝ) = Icc ((2 - ζ) / 3) (2 / 3) ∪ Icc (2 / 3) (5 / 6) by
      rw [Icc_union_Icc_eq_Icc (by linarith [hζ.1]) (by norm_num)]]
    exact A₁.union A₂ (isGreatest_Icc (by linarith [hζ.1])) (isLeast_Icc (by norm_num))
  · exact fun r hr => hp₁ r (by linarith [hr.2])
  · exact fun r hr => hp₃ r (by linarith [hr.1])
  · intro r hr
    rw [h₂ r ⟨by linarith [hr.1, hη.1], by linarith [hr.2, hζ.1]⟩]
    exact hP.lower_neg _ ⟨by linarith [hr.1, hη.1], by linarith [hr.2, hζ.1]⟩

/-- At a regular level a low disc gives a robust one, when the complement of the domain has
finitely many connected pieces. -/
theorem IsLowDisc.exists_isRobustLowDisc (hP : IsLowDisc Ω G P) (h : IsRegularLevel Ω G)
    {ι : Type*} [Finite ι] (A : ι → Set ℂ) (hA : ∀ i, IsPreconnected (A i))
    (hAΩ : Ωᶜ = ⋃ i, A i) : ∃ Q, IsRobustLowDisc Ω G Q := by
  classical
  obtain ⟨R, H, hR, hHc, hHi, hHP⟩ := exists_enlarged_disc hP.continuousOn hP.injOn
  have hK : IsCompact (P '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn hP.continuousOn
  have hKΩ : P '' closedBall 0 1 ⊆ Ω := by
    intro z hz
    rcases IsSideDisc.mem_image_cases P hz with ⟨w, hw, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    exacts [interior_subset (hP.mapsTo hw), interior_subset (hP.upper r hr),
      h.isClosed.frontier_subset (hP.lower r hr)]
  -- a neighbourhood of the disc in which no curve winds round a hole
  obtain ⟨M, hM, hKM⟩ := hK.isBounded.exists_pos_norm_lt
  set b : ℂ := ((M + 1 : ℝ) : ℂ)
  have hbn : ‖b‖ = M + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hbK : b ∉ P '' closedBall 0 1 := fun hb => by linarith [hKM _ hb]
  have hC : ∀ i, ∃ C : Set ℂ, IsCompact C ∧ Disjoint C (P '' closedBall 0 1) ∧
      ((A i).Nonempty → IsPreconnected C ∧ b ∈ C ∧ (C ∩ A i).Nonempty) := by
    intro i
    by_cases hne : (A i).Nonempty
    · obtain ⟨a, ha⟩ := hne
      have haΩ : a ∈ Ωᶜ := hAΩ ▸ mem_iUnion.2 ⟨i, ha⟩
      obtain ⟨C, hCc, hCp, haC, hbC, hCd⟩ := exists_compact_connected_avoiding hP.continuousOn
        hP.injOn (fun h' => haΩ (hKΩ h')) hbK
      exact ⟨C, hCc, hCd, fun _ => ⟨hCp, hbC, a, haC, ha⟩⟩
    · exact ⟨∅, isCompact_empty, empty_disjoint _, fun h' => absurd h' hne⟩
  choose C hCc hCd hCp using hC
  set N : Set ℂ := (⋃ i, C i)ᶜ ∩ ball 0 M
  have hN : IsOpen N :=
    (isCompact_iUnion hCc).isClosed.isOpen_compl.inter isOpen_ball
  have hKN : P '' closedBall 0 1 ⊆ N := fun z hz =>
    ⟨fun hz' => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
      exact disjoint_left.1 (hCd i) hi hz, mem_ball_zero_iff.2 (hKM z hz)⟩
  -- the two end charts, in small discs
  obtain ⟨hx, hx0, -⟩ := hP.lowerRim_end (.inl rfl : (0 : ℝ) = 0 ∨ _)
  obtain ⟨hy, hy0, -⟩ := hP.lowerRim_end (.inr rfl : (1 : ℝ) = 0 ∨ _)
  obtain ⟨ψ, hψ, hψ0, hψΩ, hψz, hψp, hψm⟩ := h.exists_frontier_chart _ hx hx0
  obtain ⟨φ, hφ, hφ0, hφΩ, hφz, hφp, hφm⟩ := h.exists_frontier_chart _ hy hy0
  have hxy : lowerRim P 0 ≠ lowerRim P 1 := fun e' => zero_ne_one
    (hP.injOn_lowerRim (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e')
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨δ, hδ, hδψ, hδφ⟩ : ∃ δ > 0, (∀ v ∈ ball (0 : ℂ) δ, ψ v ∈ U ∩ N) ∧
      ∀ v ∈ ball (0 : ℂ) δ, φ v ∈ V ∩ N := by
    have h₁ : ∀ᶠ v in 𝓝 (0 : ℂ), ψ v ∈ U ∩ N := hψ.continuous.continuousAt.preimage_mem_nhds
      ((hU.inter hN).mem_nhds ⟨hψ0 ▸ hxU, hψ0 ▸ hKN ⟨_, exp_mem_closedBall _, rfl⟩⟩)
    have h₂ : ∀ᶠ v in 𝓝 (0 : ℂ), φ v ∈ V ∩ N := hφ.continuous.continuousAt.preimage_mem_nhds
      ((hV.inter hN).mem_nhds ⟨hφ0 ▸ hyV, hφ0 ▸ hKN ⟨_, exp_mem_closedBall _, rfl⟩⟩)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (h₁.and h₂)
    exact ⟨δ, hδ, fun v hv => (hsub hv).1, fun v hv => (hsub hv).2⟩
  -- the pushed upper half
  obtain ⟨c, hc, hcN⟩ : ∃ c ∈ Ioo (0 : ℝ) (R - 1), ∀ w : ℂ, ‖w‖ ≤ 1 + c → H w ∈ N := by
    have hs : closedBall (0 : ℂ) 1 ⊆ ball 0 R ∩ H ⁻¹' N := fun w hw =>
      ⟨closedBall_subset_ball hR hw, show H w ∈ N from hHP hw ▸ hKN ⟨w, hw, rfl⟩⟩
    obtain ⟨c, hc, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
      ((hHc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hN) hs
    rw [cthickening_closedBall hc.le zero_le_one] at hsub
    refine ⟨min c ((R - 1) / 2), ⟨lt_min hc (by linarith),
      (min_le_right _ _).trans_lt (by linarith)⟩, fun w hw => (hsub ?_).2⟩
    exact mem_closedBall_zero_iff.2 (by linarith [min_le_left c ((R - 1) / 2)])
  set O : Set ℂ := interior {w | 1 < ‖w‖ → H w ∈ interior Ω ∧ 0 < G (H w)} ∩ ball 0 R
  have hO : IsOpen O := isOpen_interior.inter isOpen_ball
  have hOmem : ∀ r ∈ Ioo (0 : ℝ) 1, (Circle.exp (π * r) : ℂ) ∈ O := fun r hr =>
    ⟨mem_interior_iff_mem_nhds.2 (hP.exists_nhds_outer h hR hHc hHi hHP hr),
      mem_ball_zero_iff.2 ((Circle.norm_coe _).trans_lt hR)⟩
  have hOc : Oᶜ.Nonempty := ⟨(R : ℂ), fun h' => by
    simpa [abs_of_pos (zero_lt_one.trans hR)] using h'.2⟩
  let σ : ℝ → ℝ := fun r => min (c * r * (1 - r)) (infDist (Circle.exp (π * r) : ℂ) Oᶜ / 2)
  let γ : ℝ → ℂ := fun r => H (((1 + σ r : ℝ) : ℂ) * Circle.exp (π * r))
  have hσ : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ σ r ∧ σ r ≤ c := fun r hr =>
    ⟨le_min (mul_nonneg (mul_nonneg hc.1.le hr.1) (by linarith [hr.2]))
      (div_nonneg infDist_nonneg zero_le_two),
      (min_le_left _ _).trans ((mul_assoc c r (1 - r)).le.trans
        (mul_le_of_le_one_right hc.1.le (by nlinarith [hr.1, hr.2])))⟩
  have hσpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < σ r := fun r hr =>
    lt_min (mul_pos (mul_pos hc.1 hr.1) (by linarith [hr.2]))
      (half_pos ((hO.isClosed_compl.notMem_iff_infDist_pos hOc).1 fun h' => h' (hOmem r hr)))
  have hnorm : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖((1 + σ r : ℝ) : ℂ) * Circle.exp (π * r)‖ = 1 + σ r := fun r hr => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [(hσ r hr).1])]
  have hmemR : ∀ r ∈ Icc (0 : ℝ) 1,
      ((1 + σ r : ℝ) : ℂ) * Circle.exp (π * r) ∈ closedBall (0 : ℂ) R := fun r hr =>
    mem_closedBall_zero_iff.2 (by rw [hnorm r hr]; linarith [(hσ r hr).2, hc.2])
  have hγc : ContinuousOn γ (Icc 0 1) :=
    hHc.comp (Continuous.continuousOn (by
      have : Continuous fun r : ℝ => infDist (Circle.exp (π * r) : ℂ) Oᶜ :=
        (continuous_infDist_pt _).comp (by fun_prop)
      fun_prop)) hmemR
  have hγi : InjOn γ (Icc 0 1) := fun r hr s hs e => by
    have e' := hHi (hmemR r hr) (hmemR s hs) e
    have hn := congrArg norm e'
    rw [hnorm r hr, hnorm s hs] at hn
    rw [hn] at e'
    exact eq_of_exp_pi_eq (abs_lt.2 ⟨by linarith [hr.1, hs.2], by linarith [hr.2, hs.1]⟩)
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [(hσ s hs).1])) e')
  have hγgood : ∀ r ∈ Ioo (0 : ℝ) 1, γ r ∈ interior Ω ∧ 0 < G (γ r) := fun r hr => by
    set w := ((1 + σ r : ℝ) : ℂ) * Circle.exp (π * r)
    have hr' := Ioo_subset_Icc_self hr
    have hd : dist (Circle.exp (π * r) : ℂ) w < infDist (Circle.exp (π * r) : ℂ) Oᶜ := by
      rw [dist_eq_norm, show (Circle.exp (π * r) : ℂ) - w = -((σ r : ℝ) : ℂ) * Circle.exp (π * r)
        by simp only [w]; push_cast; ring, norm_mul, norm_neg, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hσpos r hr)]
      linarith [min_le_right (c * r * (1 - r)) (infDist (Circle.exp (π * r) : ℂ) Oᶜ / 2),
        hσpos r hr]
    have hw : w ∈ O := not_not.1 fun hw => (infDist_le_dist_of_mem hw).not_gt hd
    exact interior_subset hw.1 (by rw [hnorm r hr']; linarith [hσpos r hr])
  have hγends : γ 0 = φ 0 ∧ γ 1 = ψ 0 := by
    have hinf : ∀ x : ℝ, σ x = min 0 (infDist (Circle.exp (π * x) : ℂ) Oᶜ / 2) → σ x = 0 :=
      fun x hx => hx.trans (min_eq_left (div_nonneg infDist_nonneg zero_le_two))
    have s0 : σ 0 = 0 := hinf 0 (by simp [σ])
    have s1 : σ 1 = 0 := hinf 1 (by simp [σ])
    constructor
    · simp only [γ, s0, add_zero, Complex.ofReal_one, one_mul]
      rw [hHP (exp_mem_closedBall _), hφ0, ← IsSideDisc.upperRim_zero]; rfl
    · simp only [γ, s1, add_zero, Complex.ofReal_one, one_mul]
      rw [hHP (exp_mem_closedBall _), hψ0, ← IsSideDisc.upperRim_one]; rfl
  -- where the pushed half leaves the small discs
  have hexit : ∀ {χ : ℂ → ℂ} (q : ℝ), (q = 0 ∨ q = 1) → IsOpenEmbedding χ → γ q = χ 0 →
      (∀ w, χ w ∈ Ω ↔ 0 ≤ w.im) → (∀ w, 0 ≤ w.im → (0 < G (χ w) ↔ 0 < w.re)) →
      ∃ r ∈ Ioo (0 : ℝ) 1, ∃ v : ℂ, v ∈ ball (0 : ℂ) δ ∧ γ r = χ v ∧ 0 < v.re ∧ 0 < v.im := by
    intro χ q hq hχ hγq hχΩ hχp
    have hqc : q ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; rcases hq with rfl | rfl <;> simp
    obtain ⟨_, ⟨r, hr, rfl⟩, hp⟩ : (γ '' Ioo 0 1 ∩ χ '' ball 0 δ).Nonempty := by
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1
        ((hγc.mono (closure_Ioo zero_ne_one).le).image_closure ⟨q, hqc, hγq⟩)
        _ ((hχ.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem χ (mem_ball_self hδ)))
      exact ⟨z, hz', hz⟩
    obtain ⟨v, hv, hve⟩ := hp
    obtain ⟨hi, hG⟩ := hγgood r hr
    rw [← hve] at hi hG
    have him := (mem_interior_iff_of_chart hχ hχΩ v).1 hi
    exact ⟨r, hr, v, hv, hve.symm, (hχp v him.le).1 hG, him⟩
  obtain ⟨ry, hry, vy, hvy, hγy, hvyr, hvyi⟩ := hexit 0 (.inl rfl) hφ hγends.1 hφΩ hφp
  obtain ⟨rx, hrx, vx, hvx, hγx, hvxr, hvxi⟩ := hexit 1 (.inr rfl) hψ hγends.2 hψΩ hψp
  have hne : ry ≠ rx := fun e => disjoint_left.1 hUV (hδψ vx hvx).1 <| by
    rw [← hγx, ← e, hγy]; exact (hδφ vy hvy).1
  have hsegball : ∀ v : ℂ, v ∈ ball (0 : ℂ) δ → ∀ t ∈ Icc (0 : ℝ) v.im,
      (v.re : ℂ) + t * Complex.I ∈ ball (0 : ℂ) δ := fun v hv t ht => by
    refine mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 hv))
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith [ht.1, ht.2]
  let sy : ℝ → ℂ := fun t => φ ((vy.re : ℂ) + ((t * vy.im : ℝ) : ℂ) * Complex.I)
  let sx : ℝ → ℂ := fun t => ψ ((vx.re : ℂ) + (((1 - t) * vx.im : ℝ) : ℂ) * Complex.I)
  let m : ℝ → ℂ := fun t => γ (ry + t * (rx - ry))
  have hmI : ∀ t ∈ Icc (0 : ℝ) 1, ry + t * (rx - ry) ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem hry hrx ht
  -- the new upper half
  set S : Set ℂ := {z | (z ∈ interior Ω ∧ 0 < G z) ∨ z = φ vy.re ∨ z = ψ vx.re}
  have hsy : ∀ t ∈ Icc (0 : ℝ) 1, sy t ∈ N ∧ sy t ∈ V ∧ sy t ∈ S := fun t ht => by
    have hb := hδφ _ (hsegball vy hvy (t * vy.im) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
    refine ⟨hb.2, hb.1, ?_⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact .inr (.inl (by simp [sy]))
    · refine .inl ⟨(mem_interior_iff_of_chart hφ hφΩ _).2 (by simpa using mul_pos h0 hvyi), ?_⟩
      exact (hφp _ (by simpa using (mul_pos h0 hvyi).le)).2 (by simpa using hvyr)
  have hsx : ∀ t ∈ Icc (0 : ℝ) 1, sx t ∈ N ∧ sx t ∈ U ∧ sx t ∈ S := fun t ht => by
    have hb := hδψ _ (hsegball vx hvx ((1 - t) * vx.im)
      ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩)
    refine ⟨hb.2, hb.1, ?_⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact .inr (.inr (by simp [sx]))
    · have hpos' : 0 < (1 - t) * vx.im := mul_pos (by linarith) hvxi
      refine .inl ⟨(mem_interior_iff_of_chart hψ hψΩ _).2 (by simpa using hpos'), ?_⟩
      exact (hψp _ (by simpa using hpos'.le)).2 (by simpa using hvxr)
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, m t ∈ N ∧ (m t ∈ interior Ω ∧ 0 < G (m t)) := fun t ht =>
    ⟨hcN _ (by
      rw [hnorm _ (Ioo_subset_Icc_self (hmI t ht))]
      linarith [(hσ _ (Ioo_subset_Icc_self (hmI t ht))).2]), hγgood _ (hmI t ht)⟩
  have hfy : φ vy.re ∈ frontier Ω :=
    (mem_frontier_iff_of_chart hφ hφΩ h.isClosed _).2 (Complex.ofReal_im _)
  obtain ⟨u₁, hu₁c, hu₁i, hu₁0, hu₁1, hu₁s⟩ := exists_arc_join (u := sy) (v := m)
    (hφ.continuous.comp (by fun_prop)).continuousOn
    (fun s _ t _ e => by
      have := congrArg Complex.im (hφ.injective e)
      simpa [hvyi.ne'] using this)
    (hγc.comp (by fun_prop) fun t ht => Ioo_subset_Icc_self (hmI t ht))
    (fun s hs t ht e => by
      have := hγi (Ioo_subset_Icc_self (hmI s hs)) (Ioo_subset_Icc_self (hmI t ht)) e
      simp only [add_right_inj, mul_eq_mul_right_iff, sub_eq_zero] at this
      exact this.resolve_right hne.symm)
    (by
      simp only [sy, m, one_mul, zero_mul, add_zero]
      rw [hγy]
      exact congrArg φ (Complex.re_add_im vy))
    (by
      rintro ⟨t, ht, e⟩
      rw [show sy 0 = φ vy.re by simp [sy]] at e
      exact hfy.2 (e ▸ (hm t ht).2.1))
  obtain ⟨u, huc, hui, hu0, hu1, hus⟩ := exists_arc_join (u := u₁) (v := sx) hu₁c hu₁i
    (hψ.continuous.comp (by fun_prop)).continuousOn
    (fun s _ t _ e => by
      have := congrArg Complex.im (hψ.injective e)
      simpa [hvxi.ne'] using this)
    (by
      rw [hu₁1]
      simp only [sx, m, one_mul, sub_zero, add_sub_cancel]
      rw [hγx]
      exact congrArg ψ (Complex.re_add_im vx).symm)
    (by
      rintro ⟨t, ht, e⟩
      exact disjoint_left.1 hUV (hsx t ht).2.1
        (e.symm ▸ hu₁0 ▸ (hsy 0 (left_mem_Icc.2 zero_le_one)).2.1))
  have huS : ∀ r ∈ Icc (0 : ℝ) 1, u r ∈ N ∧ u r ∈ S := fun r hr => by
    rcases hus ⟨r, hr, rfl⟩ with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
    · rcases hu₁s ⟨t, ht, rfl⟩ with ⟨s, hs, e'⟩ | ⟨s, hs, e'⟩ <;> rw [← e, ← e']
      exacts [⟨(hsy s hs).1, (hsy s hs).2.2⟩, ⟨(hm s hs).1, .inl (hm s hs).2⟩]
    · rw [← e]
      exact ⟨(hsx t ht).1, (hsx t ht).2.2⟩
  have hu0' : u 0 = φ vy.re := by rw [hu0, hu₁0]; simp [sy]
  have hu1' : u 1 = ψ vx.re := by rw [hu1]; simp [sx]
  have hubase : ∀ r ∈ Ioo (0 : ℝ) 1, u r ∈ interior Ω := fun r hr => by
    rcases (huS r (Ioo_subset_Icc_self hr)).2 with ⟨hi, -⟩ | e | e
    · exact hi
    · exact absurd (hui (Ioo_subset_Icc_self hr) (left_mem_Icc.2 zero_le_one)
        (e.trans hu0'.symm)) hr.1.ne'
    · exact absurd (hui (Ioo_subset_Icc_self hr) (right_mem_Icc.2 zero_le_one)
        (e.trans hu1'.symm)) hr.2.ne
  have hbit : ∀ v : ℂ, v ∈ ball (0 : ℂ) δ → 0 < v.re → ∀ s ∈ Icc (0 : ℝ) v.re,
      (s : ℂ) ∈ ball (0 : ℂ) δ := fun v hv hr s hs => by
    refine mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 hv))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2.trans (Complex.re_le_norm v)
  obtain ⟨L, hLc, hLi, hL0, hL1, hLf, hLim, hdip⟩ := exists_lower_arc hP h hψ hψ0 hψΩ hψp hψm hφ
    hφ0 hφΩ hφp hφm hvxr hvyr fun s hs t ht e => disjoint_left.1 hUV
      (hδψ _ (hbit vx hvx hvxr s hs)).1 (e ▸ (hδφ _ (hbit vy hvy hvyr t ht)).1)
  -- the new disc
  have h₁ : u 1 = L 0 := hu1'.trans hL0.symm
  have h₂ : L 1 = u 0 := hL1.trans hu0'.symm
  obtain ⟨Q, hQc, hQi, hQ, hQo, hQb, hQf⟩ := exists_jordan_disc_param
    (continuous_joinCurve h₁ h₂ huc hLc) (injective_joinCurve h₁ h₂ hui hLi (fun s hs t ht e => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
      · exact hs.2.ne (hLi (Ioo_subset_Icc_self hs) (right_mem_Icc.2 zero_le_one) (e.trans h₂.symm))
      · exact hs.1.ne' (hLi (Ioo_subset_Icc_self hs) (left_mem_Icc.2 zero_le_one) (e.trans h₁))
      · exact (hLf s (Ioo_subset_Icc_self hs)).2 (e ▸ hubase t ht)))
  have htop : ∀ r ∈ Icc (0 : ℝ) 1, upperRim Q r = u r := fun r hr => by
    rw [upperRim, hQ, joinCurve_exp h₁ h₂ ⟨hr.1, by linarith [hr.2]⟩]
    simp [joinArcs, hr.2]
  have hbot : ∀ r ∈ Icc (0 : ℝ) 1, lowerRim Q r = L r := fun r hr => by
    rw [lowerRim, hQ, joinCurve_exp h₁ h₂ ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      joinArcs_one_add h₁ hr.1]
  have hJ : range (joinCurve u L) ⊆ N ∩ Ω := by
    rw [range_joinCurve h₁ h₂]
    rintro z (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · refine ⟨(huS r hr).1, ?_⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr
      · exact hu0' ▸ h.isClosed.frontier_subset hfy
      · exact h₁ ▸ h.isClosed.frontier_subset (hLf 0 (left_mem_Icc.2 zero_le_one))
      · exact interior_subset (hubase r hr)
    · refine ⟨?_, h.isClosed.frontier_subset (hLf r hr)⟩
      rcases hLim ⟨r, hr, rfl⟩ with (⟨s, hs, e⟩ | h') | ⟨s, hs, e⟩
      · exact e ▸ (hδψ _ (hbit vx hvx hvxr s hs)).2
      · exact hKN h'
      · exact e ▸ (hδφ _ (hbit vy hvy hvyr s hs)).2
  -- no hole is inside
  have hin : Q '' ball 0 1 ⊆ interior Ω := by
    refine interior_maximal (fun z hz => by_contra fun hzΩ => ?_) hQo
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hAΩ ▸ hzΩ : z ∈ ⋃ i, A i)
    obtain ⟨hCp', hbC, a, haC, haA⟩ := hCp i ⟨z, hi⟩
    have hAJ : ∀ w ∈ A i, w ∉ range (joinCurve u L) := fun w hw hwJ =>
      (hAΩ.symm ▸ mem_iUnion.2 ⟨i, hw⟩ : w ∈ Ωᶜ) (hJ hwJ).2
    have hCJ : ∀ w ∈ C i, w ∉ range (joinCurve u L) := fun w hw hwJ =>
      (hJ hwJ).1.1 (mem_iUnion.2 ⟨i, hw⟩)
    have hsub : A i ∪ C i ⊆ Q '' ball 0 1 := by
      refine ((hA i).union a haA haC hCp').subset_left_of_subset_union hQo
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (fun w hw => ?_) ⟨z, .inl hi, hz⟩
      by_cases hwc : w ∈ closure (Q '' ball 0 1)
      · rcases (closure_eq_self_union_frontier (Q '' ball 0 1) ▸ hwc) with h' | h'
        · exact .inl h'
        · rw [hQf] at h'
          exact absurd h' (hw.elim (hAJ w) (hCJ w))
      · exact .inr hwc
    have hb' : b ∈ closedBall (0 : ℂ) M := closure_subset_of_frontier_subset isBounded_closedBall
      (isPreconnected_compl_closedBall 0 M) hQo hQb
      (hQf ▸ fun w hw => ball_subset_closedBall (hJ hw).1.2)
      (subset_closure (hsub (.inr hbC)))
    rw [mem_closedBall_zero_iff, hbn] at hb'
    linarith
  obtain ⟨a, a', b', b₁, ha, haa, hab, hbb, hb1, hanti, hmono, hl, hr', hmid⟩ := hdip
  have hG : ∀ r ∈ Icc (0 : ℝ) 1, G (lowerRim Q r) = G (L r) := fun r hr => by rw [hbot r hr]
  refine ⟨Q, ⟨⟨hQc, hQi, mapsTo_iff_image_subset.2 hin,
    fun r hr => htop r (Ioo_subset_Icc_self hr) ▸ hubase r hr,
    fun r hr => hbot r hr ▸ hLf r hr⟩, fun r hr => ?_,
    a, a', b', b₁, ha, haa, hab, hbb, hb1,
    hanti.congr fun r hr => (hG r ⟨by linarith [hr.1], by linarith [hr.2]⟩).symm,
    hmono.congr fun r hr => (hG r ⟨by linarith [hr.1], by linarith [hr.2]⟩).symm,
    fun r hr => (hG r ⟨hr.1, by linarith [hr.2]⟩).symm ▸ hl r hr,
    fun r hr => (hG r ⟨by linarith [hr.1], hr.2⟩).symm ▸ hr' r hr,
    fun r hr => (hG r ⟨by linarith [hr.1], by linarith [hr.2]⟩).symm ▸ hmid r hr⟩⟩
  rw [htop r hr]
  rcases (huS r hr).2 with h' | e | e
  · exact h'.2
  · rw [e, hφp _ (by simp)]; simpa using hvyr
  · rw [e, hψp _ (by simp)]; simpa using hvxr

end Canon

end
