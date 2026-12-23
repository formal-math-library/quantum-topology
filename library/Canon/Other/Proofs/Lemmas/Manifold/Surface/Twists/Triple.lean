import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CornerLoopsFixing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.ShearedBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SlantedBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SlantedLoops
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.GluedTwist

/-!
# Exchanging two curves at a common crossing with a third

Three curves `a`, `b`, `y` meet pairwise at one point only. The inverse twist of `b` along `a`
misses `y` and crosses `a` once; the twist of `a` along it is carried to `b` by an isotopy fixing
every point of `y`, since the loops between them meet `y` only at the common point.

## Main results

* `Canon.exists_twist_image_eq_fixing`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- If `a`, `b` and `y` meet pairwise at one point only, transversely, a twist along a band off `y`
whose core crosses `a` once and an isotopy fixing every point of `y` carry `a` to `b`. -/
theorem exists_twist_image_eq_fixing (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b y : SimpleClosedCurve (𝓡 2) F} {q : F} (haU : a.range ⊆ U) (hbU : b.range ⊆ U)
    (hay : a.IsTransverse y) (hby : b.IsTransverse y) (hab : a.IsTransverse b)
    (hiay : a.range ∩ y.range = {q}) (hiby : b.range ∩ y.range = {q})
    (hiab : a.range ∩ b.range = {q}) :
    ∃ (β : ℝ × ℝ → F) (d g : SimpleClosedCurve (𝓡 2) F),
      IsAnnularBand (𝓡 2) β ∧ range β ⊆ U \ y.range ∧ (∀ x, β (x, 0) = d x) ∧
      d.IsTransverse g ∧ (d.range ∩ g.range).ncard = 1 ∧
      ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ EqOn h id y.range ∧
        h '' (Band.twist β 1 '' a.range) = b.range := by
  obtain ⟨a₁, b₁, y₁, e, w, η, L, ⟨hra, hrb, hry⟩, ⟨ha₁, hb₁, hy₁⟩, hes, hb, hcore, heU, hη, hL0,
    hL, hLw, hmeet⟩ := exists_slanted_band o hU haU hay hby hab hiay hiab
  have hw := hb.band.pos
  obtain ⟨r, hr, hrw⟩ : ∃ r, 0 < r ∧ r < w := ⟨w / 2, by positivity, by linarith⟩
  set P := squeezedStep r with hP
  have hLs : ∀ t ∈ Icc (-η) η, DifferentiableAt ℝ L t ∧ (deriv L t).1 < 0 ∧
      0 < (deriv L t).1 + (deriv L t).2 := fun t ht =>
    ⟨(hL t ht).1, (hL t ht).2.2.2.1, (hL t ht).2.2.2.2⟩
  -- the inverse twist of `b`
  obtain ⟨hβ, hβr⟩ := (hb.band.mono hr hrw.le).isBand_squeezeLine
  set β := fun q : ℝ × ℝ => e (q.1, squeezeLine r q.2)
  have htw : ∀ (n : ℤ) (x s : ℝ), |s| < w → Band.twist β n (e (x, s)) = e (x + n * P s, s) :=
    fun n x s hs => hb.band.twist_squeezeLine_apply hr hrw.le n hs
  set T := bandTwist hβ (-1)
  have hTout : ∀ p, p ∉ e '' strip r → T p = p := fun p hp =>
    Band.twist_of_notMem (hβr ▸ hp) _
  have hrw' : e '' strip r ⊆ e '' strip w :=
    image_mono fun p hp => lt_trans (show |p.2| < r from hp) hrw
  set d := b₁.mapDiffeomorph T
  have hTa : T '' a₁.range = a₁.range := by
    have key : ∀ x : ℝ, T (a₁ x) = a₁ (x - P 0) := fun x => by
      rw [← hcore, ← hcore]
      refine (htw (-1) x 0 (by simpa using hw)).trans ?_
      push_cast
      ring_nf
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, (key x).symm⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, ⟨x + P 0, rfl⟩, by rw [key, add_sub_cancel_right]⟩
  have hTU : T '' U = U := image_eq_of_eqOn_compl T.bijective fun p hp =>
    hTout p fun h => hp (heU (hrw' h))
  have hdfib : ∀ s, |s| < w → d s = e (0 - P s, s) := fun s hs => by
    change T (b₁ s) = _
    rw [← hb.fibre s hs]
    refine (htw (-1) 0 s hs).trans ?_
    push_cast
    ring_nf
  have hdU : d.range ⊆ U := by
    rw [b₁.range_mapDiffeomorph]
    exact (image_mono (hrb ▸ hbU)).trans hTU.subset
  -- it misses `y`
  have hdy : Disjoint d.range y.range := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ hz
    by_cases hmem : b₁ x ∈ e '' strip w
    · obtain ⟨s, hs, hxs⟩ := hb.exists_of_mem_strip hmem
      have hd' : d x = e (0 - P s, s) := by
        rw [← hdfib s hs]
        change T (b₁ x) = T (b₁ s)
        rw [hxs, hb.fibre s hs]
      obtain ⟨t, m, ht, hp⟩ := hmeet (0 - P s, s) hs (hd' ▸ hz)
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hp
      have htI : t ∈ Icc (-η) η := ⟨(abs_lt.1 ht).1.le, (abs_lt.1 ht).2.le⟩
      obtain ⟨k₁, k₂⟩ := slantedPath_mem_Ioo hr hL0 hLs htI (hL t htI).2.2.1
      rw [← h₂, ← hP] at k₁ k₂
      have e₁ : ((0 : ℤ) : ℝ) < -m := by push_cast; linarith
      have e₂ : (-m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have : (0 : ℤ) < -m ∧ -m < 1 := ⟨by exact_mod_cast e₁, by exact_mod_cast e₂⟩
      omega
    · have hTx : d x = b₁ x := hTout _ fun h => hmem (hrw' h)
      rw [show d.toFun x = b₁ x from hTx] at hz
      have : b₁ x ∈ b.range ∩ y.range := ⟨hrb ▸ ⟨x, rfl⟩, hz⟩
      rw [hiby, mem_singleton_iff] at this
      exact hmem ⟨(0, 0), mk_zero_mem_strip hw 0, by rw [hcore, ha₁, this]⟩
  -- it crosses `a` once, at its parameter zero
  obtain ⟨a₂, ha₂, hra₂, -⟩ := a₁.exists_shift (-(1 / 2))
  have hTq : T q = d 0 := congrArg T hb₁.symm
  have hda : d.IsTransverse a₂ := ((hab.of_range_eq hra hrb).symm.mapDiffeomorph T).of_range_eq rfl
    (by rw [hra₂, a₁.range_mapDiffeomorph, hTa])
  have hida : d.range ∩ a₂.range = {d 0} := by
    rw [hra₂, ← hTa, b₁.range_mapDiffeomorph, ← image_inter (f := ⇑T) T.injective, hrb, hra,
      inter_comm,
      hiab, image_singleton, hTq]
  have ha₂0 : a₂ 0 = d 0 := by
    rw [ha₂, zero_add, ← hcore, hdfib 0 (by simpa using hw), hP, squeezedStep_zero hr, zero_sub]
  -- the band of `a` sheared so that its fibre is the twisted curve
  set e₁ := fun q : ℝ × ℝ => e (q.1 + -P q.2, q.2) with he₁
  have hPs := contDiff_squeezedStep hr
  have hes₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e₁ :=
    hes.comp ((contDiff_fst.add (hPs.comp contDiff_snd).neg).prodMk contDiff_snd).contMDiff
  have hstrip : e₁ '' strip w ⊆ e '' strip w :=
    image_subset_iff.2 fun p hp => mem_image_of_mem e (show (p.1 + -P p.2, p.2) ∈ strip w from hp)
  have hb₁' : IsFibredBand e₁ d w :=
    { band := hb.band.shear hPs.neg
      width_lt := hb.width_lt
      fibre := fun s hs => by
        rw [hdfib s hs]
        simp [he₁, sub_eq_add_neg]
      avoid := fun s hs h => by
        have hout := hb.avoid s hs
        exact hout ((show d s = b₁ s from hTout _ fun h' => hout (hrw' h')) ▸ hstrip h) }
  have hcore₁ : ∀ x, e₁ (x, 0) = a₂ x := fun x => by
    rw [ha₂, ← hcore]
    simp [he₁, hP, squeezedStep_zero hr]
  -- the band about the twisted curve, off `y`
  obtain ⟨E, w', δ, hδ, hbE, hcoreE, hEU, hswap⟩ := exists_isFibredBand_swap o hes₁ hb₁' hcore₁
    (SimpleClosedCurve.exists_int_of_inter_subset (by rw [inter_comm, hida, ha₂0]))
    (hU.sdiff y.isCompact_range.isClosed) (subset_sdiff.2 ⟨hdU, hdy⟩)
  obtain ⟨r', hr', hr'w⟩ : ∃ r', 0 < r' ∧ r' < w' := ⟨w' / 2, half_pos hbE.band.pos,
    half_lt_self hbE.band.pos⟩
  obtain ⟨Φ, hΦ, hΦspec, hΦim⟩ := hb₁'.exists_twist_cornerRange hr hrw
  obtain ⟨Φ', hΦ', -, hΦ'im⟩ := hbE.exists_twist_cornerRange hr' hr'w
  obtain ⟨ε₀, hε₀, hsize⟩ := exists_cornerSize hη hr hL0 hLs
  obtain ⟨ε, hε, hεr, hεr', hεδ, hεε₀⟩ :
      ∃ ε, 0 < ε ∧ 2 * ε ≤ r ∧ 2 * ε ≤ r' ∧ 2 * ε < δ ∧ ε < ε₀ := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε ≤ r ∧ 2 * ε ≤ r' ∧ 2 * ε < δ ∧ ε < ε₀ := by
      have ht : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 0) :=
        (continuous_const.mul continuous_id).tendsto' 0 0 (by simp)
      exact nhdsWithin_le_nhds ((ht.eventually (eventually_le_nhds hr)).and
        ((ht.eventually (eventually_le_nhds hr')).and
          ((ht.eventually (gt_mem_nhds hδ)).and (gt_mem_nhds hε₀))))
    obtain ⟨ε, h, hε⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have hw8 := hb.width_lt
  have hw8' := hbE.width_lt
  have hy₁y : y₁.range = y.range := hry
  -- the loops in the band about the twisted curve
  have hcp' := isCornerPath_cornerPath hε hεr' (show r' < 1 / 4 by linarith)
  obtain ⟨k, hk, hkim, hkfix⟩ := hbE.exists_isIsotopicToIdIn_cornerLoops_fixing o hU
    (hEU.trans sdiff_subset) (hra₂ ▸ hra ▸ haU) hΦ' hcp' hr'w (y := y₁) (t₀ := -(1 / 4))
    ⟨le_rfl, by norm_num⟩ fun θ hθ => by
      have hval : a₂ (2 * -(1 / 4) - 1) = q := by
        rw [ha₂, show (2 * -(1 / 4) - 1 + -(1 / 2) : ℝ) = 0 - (2 : ℤ) by push_cast; ring,
          show (0 : ℝ) - ((2 : ℤ) : ℝ) = 0 - (2 : ℤ) * 1 by ring, a₁.periodic.sub_int_mul_eq, ha₁]
      have hout : (2 * -(1 / 4) : ℝ) ∉ Ioo (-w') (1 + w') := fun h => by linarith [h.1]
      refine ⟨by rw [cornerCurve, if_neg hout, hval, hy₁], fun t ht htmem => ?_, ?_⟩
      · rw [cornerCurve] at htmem
        split_ifs at htmem with hin
        · exact absurd (hy₁y ▸ htmem)
            (hEU (mem_image_of_mem E ((hΦ'.combination hcp' hθ.1 hθ.2).mem_strip hr'w hin))).2
        · have hmem : a₂ (2 * t - 1) ∈ a.range ∩ y.range :=
            ⟨hra ▸ hra₂ ▸ ⟨_, rfl⟩, hy₁y ▸ htmem⟩
          rw [hiay, mem_singleton_iff] at hmem
          obtain ⟨m, hm⟩ := a₂.injective_mod _ _ (hmem.trans hval.symm)
          have h1 : ((-2 : ℤ) : ℝ) < m ∧ (m : ℝ) < ((1 : ℤ) : ℝ) := by
            push_cast
            constructor <;> linarith [ht.1, ht.2]
          have : -2 < m ∧ m < 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
          obtain rfl | rfl : m = 0 ∨ m = -1 := by omega
          · push_cast at hm
            linarith
          · push_cast at hm
            exact absurd ⟨by linarith [hbE.band.pos], by linarith [hbE.band.pos]⟩ hin
      · have hev : cornerCurve E a₂ w' (fun v => (1 - θ) * Φ' v + θ * cornerPath ε v) =ᶠ[𝓝
          (-(1 / 4))]
            fun t => a₂ (2 * t + -1) := by
          filter_upwards [gt_mem_nhds (show (-(1 / 4) : ℝ) < -(1 / 8) by norm_num)] with t ht
          rw [cornerCurve, if_neg fun h => by linarith [h.1], sub_eq_add_neg]
        have hv : (mfderiv 𝓘(ℝ) (𝓡 2)
          (cornerCurve E a₂ w' fun v => (1 - θ) * Φ' v + θ * cornerPath ε v)
            (-(1 / 4)) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
            (2 : ℝ) • a₂.velocity (2 * -(1 / 4) + -1) := by
          rw [hev.mfderiv_eq]
          exact a₂.mfderiv_affine_comp 2 (-1) (-(1 / 4))
        refine Eq.trans (congrArg
          (fun v : EuclideanSpace ℝ (Fin 2) => Submodule.span ℝ {y₁.velocity 0, v}) hv) ?_
        rw [pair_comm, SimpleClosedCurve.span_smul_pair two_ne_zero]
        exact (hay.of_range_eq (hra₂.trans hra) hy₁y) _ 0
          (by rw [← sub_eq_add_neg, hval, hy₁])
  -- the loops in the sheared band
  have hcp := isCornerPath_cornerPath hε hεr (show r < 1 / 4 by linarith)
  have hhalf : ∀ θ : ℝ, (1 - θ) * Φ (1 / 2) + θ * cornerPath ε (1 / 2) = 1 / 2 := fun θ => by
    have hP0 : Φ (1 / 2) = 1 / 2 := by
      have h := hΦspec (1 / 2)
      rcases lt_trichotomy (Φ (1 / 2)) (1 / 2) with hlt | heq | hlt
      · linarith [monotone_squeezedStep hr (show (0 : ℝ) ≤ 1 / 2 - Φ (1 / 2) by linarith),
          squeezedStep_zero hr]
      · exact heq
      · linarith [monotone_squeezedStep hr (show 1 / 2 - Φ (1 / 2) ≤ 0 by linarith),
          squeezedStep_zero hr]
    rw [hP0, cornerPath_of_ge hε (by linarith), cornerRise_of_le hε (by linarith)]
    ring
  obtain ⟨j, hj, hjim, hjfix⟩ := hb₁'.exists_isIsotopicToIdIn_cornerLoops_fixing o hU
    (hstrip.trans heU) hdU hcp hΦ hrw (y := y₁) (t₀ := 1 / 4)
    ⟨by norm_num, by norm_num⟩ fun θ hθ => by
      have hθ' : (1 : ℝ) - θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      have hin : (2 * (1 / 4) : ℝ) ∈ Ioo (-w) (1 + w) := ⟨by linarith, by linarith⟩
      have hrev : (1 - θ) * cornerPath ε (1 / 2) + θ * Φ (1 / 2) = 1 / 2 := by
        linarith [hhalf (1 - θ)]
      refine ⟨?_, fun t ht htmem => ?_, ?_⟩
      · rw [cornerCurve, if_pos hin, show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num, hrev]
        simp [he₁, hP, squeezedStep_zero hr, hcore, ha₁, hy₁]
      · rw [cornerCurve] at htmem
        split_ifs at htmem with hin'
        · have hmix := hcp.combination hΦ hθ.1 hθ.2
          set u := 2 * t with hu
          set c := (1 - θ) * cornerPath ε u + θ * Φ u with hc
          obtain ⟨τ, m, hτ, hp⟩ := hmeet (c + -P (u - c), u - c) (hmix.mem_strip hrw hin')
            (hy₁y ▸ htmem)
          obtain ⟨h₁, h₂⟩ := Prod.mk.inj hp
          have hτI : τ ∈ Icc (-η) η := ⟨(abs_lt.1 hτ).1.le, (abs_lt.1 hτ).2.le⟩
          obtain ⟨k₁, k₂⟩ := slantedPath_mem_Ioo hr hL0 hLs hτI (hL τ hτI).2.2.1
          obtain ⟨c₁, c₂⟩ : c ∈ Icc (0 : ℝ) 1 := hmix.mem_Icc u
          rw [h₂] at h₁
          simp only [← hP] at k₁ k₂
          have h1 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by constructor <;> linarith
          have : -1 < m ∧ m < 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
          obtain rfl : m = 0 := by omega
          push_cast at h₁
          have hceq : c = (L τ).1 + P (L τ).2 := by linarith
          obtain rfl := hsize ε hε hεε₀ Φ hΦspec (1 - θ) hθ' τ hτI u
            (by linarith) (by linarith [hceq, hc])
          simp only [hL0, hP, squeezedStep_zero hr] at hceq h₂
          linarith
        · exact absurd (hy₁y ▸ htmem) (disjoint_left.1 hdy ⟨_, rfl⟩)
      · -- the loop crosses the slanted path
        set c : ℝ → ℝ := fun v => (1 - θ) * cornerPath ε v + θ * Φ v with hc
        set p : ℝ → ℝ × ℝ := fun v => (c (2 * v) + -P (2 * v - c (2 * v)), 2 * v - c (2 * v))
          with hp
        have hp0 : p (1 / 4) = (0, 0) := by
          simp only [hp, show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num, hc, hrev, sub_self, hP,
            squeezedStep_zero hr, add_neg_cancel]
        have hD : HasDerivAt P (deriv P 0) 0 := ((hPs.differentiable (by simp)) 0).hasDerivAt
        set D := deriv P 0
        have hD0 : 0 ≤ D := (monotone_squeezedStep hr).deriv_nonneg
        set x := deriv Φ (1 / 2)
        have hΦd : HasDerivAt Φ x (1 / 2) :=
          ((hΦ.contDiff.differentiable (by simp)) (1 / 2)).hasDerivAt
        have hxD : x = D * (1 - x) := by
          have h : HasDerivAt (fun u => P (u - Φ u)) (D * (1 - x)) (1 / 2) := by
            have hz : (1 / 2 : ℝ) - Φ (1 / 2) = 0 := by linarith [hhalf 0]
            exact HasDerivAt.comp (1 / 2 : ℝ) (h₂ := P) (h := fun u => u - Φ u)
              (show HasDerivAt P D (1 / 2 - Φ (1 / 2)) by rw [hz]; exact hD)
              ((hasDerivAt_id' (1 / 2 : ℝ)).sub hΦd)
          rw [show (fun u => P (u - Φ u)) = Φ from funext hΦspec] at h
          exact hΦd.unique h
        have hcpd : HasDerivAt (cornerPath ε) 1 (1 / 2) := by
          refine (hasDerivAt_id' (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
            (show (1 / 2 : ℝ) < 3 / 4 by norm_num)] with u hu
          rw [cornerPath_of_ge hε (by linarith [hu.1]),
            cornerRise_of_le hε (by linarith [hu.2]), sub_zero]
        have hcd : HasDerivAt c ((1 - θ) * 1 + θ * x) (1 / 2) :=
          (hcpd.const_mul _).add (hΦd.const_mul _)
        have h2 : HasDerivAt (fun v : ℝ => 2 * v) 2 (1 / 4) := by
          simpa using (hasDerivAt_id' (1 / 4 : ℝ)).const_mul 2
        have hcd' : HasDerivAt (fun v => c (2 * v)) (((1 - θ) * 1 + θ * x) * 2) (1 / 4) :=
          HasDerivAt.comp (1 / 4 : ℝ) (h₂ := c) (h := fun v : ℝ => 2 * v)
            (show HasDerivAt c ((1 - θ) * 1 + θ * x) (2 * (1 / 4)) by
              rw [show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num]; exact hcd) h2
        set z := ((1 - θ) * 1 + θ * x) * 2 with hz
        have hpd : HasDerivAt p (z + -(D * (2 - z)), 2 - z) (1 / 4) := by
          have h0 : (fun v : ℝ => 2 * v - c (2 * v)) (1 / 4) = 0 := (Prod.mk.inj hp0).2
          exact (hcd'.add (HasDerivAt.comp (1 / 4) (h0.symm ▸ hD) (h2.sub hcd')).neg).prodMk
            (h2.sub hcd')
        have hev : ∀ᶠ v in 𝓝 (1 / 4 : ℝ), cornerCurve e₁ d w c v = e (p v) := by
          filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
            (isOpen_Ioo.mem_nhds hin)] with v hv
          exact if_pos hv
        have hev' : cornerCurve e₁ d w c =ᶠ[𝓝 (1 / 4)] e ∘ p := hev
        have hv₀ : y₁.velocity 0 = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 0) (deriv L 0) := by
          have h0I : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη.le⟩
          rw [hb.band.velocity_eq (hL 0 h0I).1 (hL0 ▸ mk_zero_mem_strip hw 0) (by
            filter_upwards [hLw, Icc_mem_nhds (show -η < 0 by linarith) hη] with t _ ht
            exact (hL t ht).2.1), hL0]
        have hv₁ : (mfderiv 𝓘(ℝ) (𝓡 2) (cornerCurve e₁ d w c) (1 / 4) (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2)) =
              mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 0) (z + -(D * (2 - z)), 2 - z) := by
          rw [hev'.mfderiv_eq, mfderiv_comp (1 / 4 : ℝ) (hes.mdifferentiableAt (by simp))
            hpd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hpd.hasFDerivAt.fderiv, hp0]
          change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 0)
            ((1 : ℝ) • (z + -(D * (2 - z)), 2 - z)) = _
          rw [one_smul]
        rw [hv₀, hv₁]
        set D₀ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 0)
        have hD₀ : Bijective D₀ := hb.band.bijective_mfderiv _ (mk_zero_mem_strip hw 0)
        refine (span_image_pair_eq_top_iff hD₀ _ _).2 fun hzero => ?_
        obtain ⟨l₁, l₂⟩ := hLs 0 ⟨by linarith, hη.le⟩ |>.2
        change (deriv L 0).1 * (2 - z) - (deriv L 0).2 * (z + -(D * (2 - z))) = 0 at hzero
        have hx1 : 1 - x = 1 / (1 + D) := by
          rw [eq_div_iff (by linarith)]
          linear_combination -hxD
        have hx : 0 < 1 - x := by rw [hx1]; positivity
        have hzD : z + -(D * (2 - z)) = 2 * (1 - θ) := by rw [hz]; linear_combination (2 * θ) * hxD
        have hzz : 2 - z = 2 * θ * (1 - x) := by rw [hz]; ring
        rw [hzD, hzz] at hzero
        rcases hθ.1.eq_or_lt with h0 | h0
        · rw [← h0] at hzero
          linarith
        · nlinarith [mul_pos (mul_pos h0 hx) (neg_pos.2 l₁), mul_nonneg (show (0 : ℝ) ≤ 1 - θ by
            linarith [hθ.2]) (show (0 : ℝ) ≤ (deriv L 0).2 by linarith)]
  -- the sheared band gives back `b`
  obtain ⟨hβ₁, hβ₁r⟩ := (hb₁'.band.mono hr hrw.le).isBand_squeezeLine
  have hback : Band.twist (fun q : ℝ × ℝ => e₁ (q.1,
    squeezeLine r q.2)) 1 '' d.range = b₁.range := by
    have hsame : ∀ p, Band.twist (fun q : ℝ × ℝ => e₁ (q.1, squeezeLine r q.2)) 1 p =
        Band.twist β 1 p := fun p => by
      by_cases hp : p ∈ e '' strip w
      · obtain ⟨⟨x, s⟩, hs, rfl⟩ := hp
        rw [htw 1 x s hs, show e (x, s) = e₁ (x + P s, s) by simp [he₁],
          hb₁'.band.twist_squeezeLine_apply hr hrw.le 1 hs]
        simp only [he₁, Int.cast_one, one_mul, hP]
        ring_nf
      · rw [Band.twist_of_notMem, Band.twist_of_notMem (fun h => hp (hrw' (hβr ▸ h)))]
        rw [hβ₁r]
        exact fun h => hp (hstrip (image_mono
          (fun q hq => lt_trans (show |q.2| < r from hq) hrw) h))
    rw [b₁.range_mapDiffeomorph, image_image]
    refine (image_congr fun p _ => ?_).trans (image_id' _)
    rw [hsame]
    change Band.twist β 1 (Band.twist β (-1) p) = p
    rw [← Band.twist_add hβ, add_neg_cancel, Band.twist_zero hβ]
  -- assembly
  obtain ⟨hE, hEr⟩ := (hbE.band.mono hr' hr'w.le).isBand_squeezeLine
  refine ⟨_, d, a₂, hE, ?_, fun x => by simp [squeezeLine, hcoreE], hda, ?_, j ∘ k, hj.comp hk,
    fun z hz => ?_, ?_⟩
  · rw [hEr]
    exact (image_mono fun q hq => lt_trans (show |q.2| < r' from hq) hr'w).trans hEU
  · rw [hida, ncard_singleton]
  · rw [comp_apply, hkfix (hy₁y ▸ hz)]
    exact hjfix (hy₁y ▸ hz)
  · rw [image_comp, ← hra, ← hra₂, hΦ'im, hkim,
      cornerRange_comm hb₁' hbE hcore₁ hcoreE hswap hε (by linarith) (by linarith) hεδ, hjim,
      ← hΦim, hback, hrb]

end Canon
