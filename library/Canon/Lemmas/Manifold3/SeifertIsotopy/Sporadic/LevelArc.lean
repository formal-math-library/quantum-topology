/-
Smooth embedded arcs in a level near a simple path.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RadialEnd
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Topology.TietzeExtension

/-!
# Arcs near a simple path

A regular embedded arc of a level can be truncated where it first crosses a circle of a disc and
continued to the centre. So the ends of a simple path of the level are joined by such an arc in
any open set round the path. The points near the path are pulled back to it along short tracks in
the level, so an arc near the path runs homotopically to it.

## Main results

* `Manifold3.SeifertIsotopy.IsLevelCurve.exists_first_crossing`
* `Manifold3.SeifertIsotopy.exists_levelCurve_join`
* `Manifold3.SeifertIsotopy.exists_pullback_to_path`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {T R : ℝ} {q : ℂ → M} {Q : M → ℂ} {O : Set M} {A : ℝ → M} {J : Set ℝ}

/-- The same disc with another centre. -/
theorem IsLevelDisc.translate (hq : IsLevelDisc h T q Q O R) {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hle : ‖ζ‖ + r ≤ R) :
    IsLevelDisc h T (fun z => q (z + ζ)) (fun y => Q y - ζ) (O ∩ Q ⁻¹' ball ζ r) r := by
  have hsub : ∀ z ∈ ball (0 : ℂ) r, z + ζ ∈ ball (0 : ℂ) R := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    linarith [norm_add_le z ζ]
  refine ⟨hr, hq.smooth_inv.continuousOn.isOpen_inter_preimage hq.isOpen isOpen_ball,
    hq.smooth.comp ((contDiff_id.add contDiff_const).contMDiff.contMDiffOn) fun z hz => hsub z hz,
    fun y hy => (hq.smooth_inv y hy.1).mono inter_subset_left |>.sub contMDiffWithinAt_const,
    fun z hz => ⟨(hq.mem _ (hsub z hz)).1, (hq.mem _ (hsub z hz)).2, ?_⟩, fun z hz => ?_,
    fun y hy hyT => ⟨?_, ?_⟩⟩
  · rw [mem_preimage, hq.left_inv _ (hsub z hz), mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact mem_ball_zero_iff.1 hz
  · simp [hq.left_inv _ (hsub z hz)]
  · rw [mem_ball_zero_iff, ← dist_eq_norm]
    exact mem_ball.1 hy.2
  · simp [(hq.right_inv y hy.1 hyT).2]

/-- The curve run backwards. -/
theorem IsLevelCurve.comp_neg (hA : IsLevelCurve h T A J) :
    IsLevelCurve h T (fun u => A (-u)) ((fun u => -u) ⁻¹' J) where
  isOpen := hA.isOpen.preimage continuous_neg
  smooth := hA.smooth.comp (contDiff_neg.contMDiff.contMDiffOn) fun u hu => hu
  level u hu := hA.level (-u) hu
  injOn u hu r hr he := neg_inj.1 (hA.injOn hu hr he)
  velocity u hu := by
    rw [curveVelocity_comp ((hA.smooth.contMDiffAt (hA.isOpen.mem_nhds hu)).mdifferentiableAt
      (by simp)) (hasDerivAt_neg u), show (-1 : ℝ) = (-1 : ℝ) • (1 : ℝ) by simp]
    exact ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero (by norm_num) (hA.velocity (-u) hu))

/-- **A first crossing of a circle.** A curve that ends inside a disc and begins outside it first
meets some concentric circle at a time at which it crosses it inwards. -/
theorem IsLevelCurve.exists_first_crossing [T2Space M] (hA : IsLevelCurve h T A J)
    (hq : IsLevelDisc h T q Q O R) {a b ρ₁ ρ₂ : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J)
    (h₀ : 0 ≤ ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < R) (hbeg : A a ∉ q '' closedBall 0 ρ₂)
    (hend : A b ∈ q '' closedBall 0 ρ₁) :
    ∃ ρ ∈ Ioo ρ₁ ρ₂, ∃ v ∈ Ioo a b, A v ∈ O ∧ ‖Q (A v)‖ = ρ ∧
      deriv (fun u => ‖Q (A u)‖) v < 0 ∧ ∀ u ∈ Ico a v, A u ∉ q '' closedBall 0 ρ := by
  set z : ℝ → ℂ := fun u => Q (A u)
  set N₀ := J ∩ A ⁻¹' O
  have hN₀ : IsOpen N₀ := hA.smooth.continuousOn.isOpen_inter_preimage hA.isOpen hq.isOpen
  have hzs : ContDiffOn ℝ ∞ z N₀ := contMDiffOn_iff_contDiffOn.1
    (hq.smooth_inv.comp (hA.smooth.mono inter_subset_left) fun u hu => hu.2)
  set N := N₀ ∩ z ⁻¹' {0}ᶜ
  have hN : IsOpen N := hzs.continuousOn.isOpen_inter_preimage hN₀ isOpen_compl_singleton
  have hfs : ContDiffOn ℝ 1 (fun u => ‖z u‖) N := fun u hu => ((contDiffAt_norm ℝ hu.2).comp u
    ((hzs.contDiffAt (hN₀.mem_nhds hu.1)).of_le (by simp))).contDiffWithinAt
  obtain ⟨ρ, hρ, hreg⟩ := exists_mem_Ioo_forall_deriv_ne_zero hN hfs h₁₂
  set S := Icc a b ∩ A ⁻¹' (q '' closedBall 0 ρ)
  have hρR : ρ < R := hρ.2.trans h₂
  have hS : IsClosed S := (hA.smooth.continuousOn.mono hJ).preimage_isClosed_of_isClosed
    isClosed_Icc (hq.isCompact_image hρR).isClosed
  have hbS : b ∈ S := ⟨right_mem_Icc.2 hab,
    image_mono (closedBall_subset_closedBall hρ.1.le) hend⟩
  set v := sInf S
  have hvS : v ∈ S := hS.csInf_mem ⟨b, hbS⟩ (bddBelow_Icc.mono inter_subset_left)
  have hlt : ∀ u ∈ Ico a v, A u ∉ q '' closedBall 0 ρ := fun u hu hm =>
    (csInf_le (bddBelow_Icc.mono inter_subset_left)
      ⟨⟨hu.1, hu.2.le.trans hvS.1.2⟩, hm⟩).not_gt hu.2
  have hav : a < v := hvS.1.1.lt_of_ne fun he => hbeg
    (image_mono (closedBall_subset_closedBall hρ.2.le) (he ▸ hvS.2))
  obtain ⟨y, hy, hyv⟩ := hvS.2
  have hy' : y ∈ ball (0 : ℂ) R := closedBall_subset_ball hρR hy
  have hzy : z v = y := by
    show Q (A v) = y
    rw [← hyv, hq.left_inv y hy']
  have hvO : A v ∈ O := hyv ▸ (hq.mem y hy').2
  have hvJ : v ∈ J := hJ hvS.1
  have hzc : ContinuousAt z v := (hzs.contDiffAt (hN₀.mem_nhds ⟨hvJ, hvO⟩)).continuousAt
  -- left of the crossing the radius is larger
  have hleft : ∀ᶠ u in 𝓝[<] v, ρ ≤ ‖z u‖ := by
    filter_upwards [nhdsWithin_le_nhds (hN₀.mem_nhds ⟨hvJ, hvO⟩), Ioo_mem_nhdsLT hav] with u hu hu'
    by_contra hlt'
    refine hlt u ⟨hu'.1.le, hu'.2⟩ ⟨z u, mem_closedBall_zero_iff.2 (not_le.1 hlt').le, ?_⟩
    exact (hq.right_inv _ hu.2 (hA.level u hu.1)).2
  have hyρ : ‖y‖ = ρ := le_antisymm (mem_closedBall_zero_iff.1 hy) (by
    have := ge_of_tendsto ((hzc.norm.mono_left nhdsWithin_le_nhds)) hleft
    simpa only [hzy] using this)
  have hzv : z v ≠ 0 := by
    rw [hzy, ← norm_ne_zero_iff, hyρ]
    linarith [hρ.1]
  have hvb : v < b := hvS.1.2.lt_of_ne fun he => by
    obtain ⟨y', hy'', he'⟩ := hend
    have hzz : z v = y' := by
      show Q (A v) = y'
      rw [he, ← he', hq.left_inv y' (closedBall_subset_ball (h₁₂.trans h₂) hy'')]
    rw [hzy] at hzz
    rw [hzz] at hyρ
    rw [mem_closedBall_zero_iff] at hy''
    linarith [hρ.1]
  refine ⟨ρ, hρ, v, ⟨hav, hvb⟩, hvO, ?_, lt_of_le_of_ne ?_ ?_, hlt⟩
  · show ‖z v‖ = ρ
    rw [hzy, hyρ]
  · have hd := ((hfs.contDiffAt (hN.mem_nhds ⟨⟨hvJ, hvO⟩, hzv⟩)).differentiableAt
      one_ne_zero).hasDerivAt
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ (show Iio v ⊆ {v}ᶜ from fun u hu => ne_of_lt hu))) ?_
    filter_upwards [hleft, self_mem_nhdsWithin] with u hu (hu' : u < v)
    rw [slope_def_field]
    refine div_nonpos_of_nonneg_of_nonpos ?_ (by linarith)
    show 0 ≤ ‖z u‖ - ‖z v‖
    rw [hzy, hyρ]
    linarith
  · exact hreg v ⟨⟨hvJ, hvO⟩, hzv⟩ (by rw [hzy, hyρ])

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- An arc that ends in a disc and begins outside it is continued to the centre. -/
theorem IsLevelCurve.exists_extend (hA : IsLevelCurve h T A J) (hq : IsLevelDisc h T q Q O R)
    {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J) {W : Set M} (hW : ∀ u ∈ Icc a b, A u ∈ W)
    (hqW : q '' ball 0 R ⊆ W) (hbeg : A a ∉ q '' ball 0 R) (hend : A b ∈ q '' ball 0 R) :
    ∃ (A' : ℝ → M) (J' : Set ℝ) (c : ℝ), IsLevelCurve h T A' J' ∧ a < c ∧ Icc a c ⊆ J' ∧
      A' a = A a ∧ A' c = q 0 ∧ ∀ u ∈ Icc a c, A' u ∈ W := by
  obtain ⟨y, hy, hyb⟩ := hend
  rw [mem_ball_zero_iff] at hy
  set ρ₂ := (‖y‖ + R) / 2
  have h2 : ‖y‖ < ρ₂ ∧ ρ₂ < R := ⟨by simp only [ρ₂]; linarith, by simp only [ρ₂]; linarith⟩
  obtain ⟨ρ, hρ, v, hv, hvO, hvρ, hd, hout⟩ := hA.exists_first_crossing hq hab hJ (norm_nonneg y)
    h2.1 h2.2 (fun hm => hbeg (image_mono (closedBall_subset_ball h2.2) hm))
    ⟨y, mem_closedBall_zero_iff.2 le_rfl, hyb⟩
  obtain ⟨w, hw, hwO, hw0, hend'⟩ := hA.exists_radialEnd hq (w₀ := a) le_rfl hv.1
    ((Icc_subset_Icc le_rfl hv.2.le).trans hJ) (lt_of_le_of_lt (norm_nonneg y) hρ.1)
    (hρ.2.trans h2.2) le_rfl hvO hvρ hd hout
  obtain ⟨A', J', c, κ, Λ, hA', hvc, hcJ, -, hkeep, hA'c, hA'in, -, -, -, -⟩ :=
    hend' (Complex.log (Q (A w))) (Complex.exp_log hw0) 0
  refine ⟨A', J', c, hA', hv.1.trans hvc, hcJ, hkeep a hw.1.le, hA'c, fun u hu => ?_⟩
  rcases le_or_gt u w with h' | h'
  · rw [hkeep u h']
    exact hW u ⟨hu.1, by linarith [hw.2, hv.2]⟩
  · exact hqW (hA'in u ⟨h'.le, hu.2⟩)

/-- **The ends of a simple path are joined by a smooth arc** in any open set round it. -/
theorem exists_levelCurve_join (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = T → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) {x : ℝ → M} {e₀ e₁ : ℝ} (he : e₀ < e₁)
    (hx : ContinuousOn x (Icc e₀ e₁)) (hxt : ∀ u ∈ Icc e₀ e₁, h (x u) = T)
    (hxi : InjOn x (Icc e₀ e₁)) {W : Set M} (hW : IsOpen W) (hxW : ∀ u ∈ Icc e₀ e₁, x u ∈ W) :
    ∃ (A : ℝ → M) (J : Set ℝ) (a b : ℝ), IsLevelCurve h T A J ∧ a < b ∧ Icc a b ⊆ J ∧
      A a = x e₀ ∧ A b = x e₁ ∧ ∀ u ∈ Icc a b, A u ∈ W := by
  -- discs round the points inside the open set
  have hdisc : ∀ u ∈ Icc e₀ e₁, ∃ (q : ℂ → M) (Q : M → ℂ) (O : Set M) (R : ℝ),
      IsLevelDisc h T q Q O R ∧ q 0 = x u ∧ q '' ball 0 R ⊆ W ∧
        (u ≠ e₀ → x e₀ ∉ q '' ball 0 R) := by
    intro u hu
    obtain ⟨q, Q, O, R, hq, hq0, -⟩ := exists_levelDisc hh (hxt u hu) (hreg _ (hxt u hu))
    have hV : ∃ V : Set M, IsOpen V ∧ x u ∈ V ∧ V ⊆ W ∧ (u ≠ e₀ → x e₀ ∉ V) := by
      by_cases h' : u = e₀
      · exact ⟨W, hW, hxW u hu, subset_rfl, fun hne => absurd h' hne⟩
      · exact ⟨W ∩ {x e₀}ᶜ, hW.inter isOpen_compl_singleton, ⟨hxW u hu, fun hm =>
          h' (hxi hu (left_mem_Icc.2 he.le) hm)⟩, inter_subset_left, fun _ hm => hm.2 rfl⟩
    obtain ⟨V, hV, hxV, hVW, hVe⟩ := hV
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1
      ((hq.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hq.pos))).preimage_mem_nhds
        (hV.mem_nhds (hq0 ▸ hxV)))
    refine ⟨q, Q, _, min r R, hq.shrink (lt_min hr hq.pos) (min_le_right _ _), hq0, ?_, ?_⟩
    · exact (image_subset_iff.2 ((ball_subset_ball (min_le_left _ _)).trans hrV)).trans hVW
    · exact fun hne hm => hVe hne
        ((image_subset_iff.2 ((ball_subset_ball (min_le_left r R)).trans hrV)) hm)
  set P : ℝ → Prop := fun u => ∃ (A : ℝ → M) (J : Set ℝ) (a b : ℝ), IsLevelCurve h T A J ∧
    a < b ∧ Icc a b ⊆ J ∧ A a = x e₀ ∧ A b = x u ∧ ∀ v ∈ Icc a b, A v ∈ W
  -- two points in one small disc are reached together
  have hiff : ∀ u ∈ Ioc e₀ e₁, ∀ᶠ u' in 𝓝[Ioc e₀ e₁] u, P u ↔ P u' := by
    intro u hu
    obtain ⟨q, Q, O, R, hq, hq0, hqW, hqe⟩ := hdisc u (Ioc_subset_Icc_self hu)
    have hxO : x u ∈ O := hq0 ▸ (hq.mem 0 (mem_ball_self hq.pos)).2
    have hQu : Q (x u) = 0 := by rw [← hq0, hq.left_inv 0 (mem_ball_self hq.pos)]
    have hev : ∀ᶠ u' in 𝓝[Ioc e₀ e₁] u, x u' ∈ O ∧ ‖Q (x u')‖ < R / 4 := by
      have hc := (hx u (Ioc_subset_Icc_self hu)).mono Ioc_subset_Icc_self
      have hopen : IsOpen (O ∩ Q ⁻¹' ball 0 (R / 4)) :=
        hq.smooth_inv.continuousOn.isOpen_inter_preimage hq.isOpen isOpen_ball
      filter_upwards [hc.preimage_mem_nhdsWithin (hopen.mem_nhds ⟨hxO, by
        rw [mem_preimage, hQu]; exact mem_ball_self (by linarith [hq.pos])⟩)] with u' hu'
      exact ⟨hu'.1, mem_ball_zero_iff.1 hu'.2⟩
    filter_upwards [hev, self_mem_nhdsWithin] with u' hu' hu'I
    set ζ := Q (x u')
    obtain ⟨hζ1, hζ2⟩ := hq.right_inv _ hu'.1 (hxt u' (Ioc_subset_Icc_self hu'I))
    have hne := hqe hu.1.ne'
    constructor
    · rintro ⟨A, J, a, b, hA, hab, hJ, ha, hb, hAW⟩
      have hq' := hq.translate (ζ := ζ) (r := R / 2) (by linarith [hq.pos])
        (show ‖Q (x u')‖ + R / 2 ≤ R by linarith [hu'.2, hq.pos])
      have hsub : (fun z => q (z + ζ)) '' ball 0 (R / 2) ⊆ q '' ball 0 R := by
        rintro _ ⟨z, hz, rfl⟩
        refine mem_image_of_mem q (mem_ball_zero_iff.2 ?_)
        rw [mem_ball_zero_iff] at hz
        linarith [norm_add_le z ζ, show ‖ζ‖ < R / 4 from hu'.2, hq.pos]
      obtain ⟨A', J', c, hA', hc, hcJ, h1, h2, h3⟩ := hA.exists_extend hq' hab.le hJ hAW
        (hsub.trans hqW) (fun hm => hne (hsub (ha ▸ hm))) (by
          rw [hb]
          exact ⟨-ζ, mem_ball_zero_iff.2 (by rw [norm_neg]; linarith [hu'.2, hq.pos]), by simp [hq0]⟩)
      refine ⟨A', J', a, c, hA', hc, hcJ, h1.trans ha, h2.trans ?_, h3⟩
      simp [ζ, hζ2]
    · rintro ⟨A, J, a, b, hA, hab, hJ, ha, hb, hAW⟩
      obtain ⟨A', J', c, hA', hc, hcJ, h1, h2, h3⟩ := hA.exists_extend hq hab.le hJ hAW hqW
        (fun hm => hne (ha ▸ hm)) (hb ▸ ⟨ζ, hζ1, hζ2⟩)
      exact ⟨A', J', a, c, hA', hc, hcJ, h1.trans ha, h2.trans hq0, h3⟩
  -- near the start the arc is straight
  obtain ⟨u₁, hu₁, hP₁⟩ : ∃ u₁ ∈ Ioc e₀ e₁, P u₁ := by
    obtain ⟨q, Q, O, R, hq, hq0, hqW, -⟩ := hdisc e₀ (left_mem_Icc.2 he.le)
    have hev : ∀ᶠ u in 𝓝[>] e₀, x u ∈ O ∧ ‖Q (x u)‖ < R / 4 := by
      have hopen : IsOpen (O ∩ Q ⁻¹' ball 0 (R / 4)) :=
        hq.smooth_inv.continuousOn.isOpen_inter_preimage hq.isOpen isOpen_ball
      have hmem : x e₀ ∈ O ∩ Q ⁻¹' ball 0 (R / 4) := by
        rw [← hq0]
        refine ⟨(hq.mem 0 (mem_ball_self hq.pos)).2, ?_⟩
        rw [mem_preimage, hq.left_inv 0 (mem_ball_self hq.pos)]
        exact mem_ball_self (by linarith [hq.pos])
      filter_upwards [(nhdsWithin_le_iff.2 (Icc_mem_nhdsGT he))
        ((hx e₀ (left_mem_Icc.2 he.le)).preimage_mem_nhdsWithin (hopen.mem_nhds hmem))] with u hu
      exact ⟨hu.1, mem_ball_zero_iff.1 hu.2⟩
    obtain ⟨u, ⟨huO, huζ⟩, hu⟩ := (hev.and (Ioc_mem_nhdsGT he)).exists
    set ζ := Q (x u)
    obtain ⟨-, hζ⟩ := hq.right_inv _ huO (hxt u (Ioc_subset_Icc_self hu))
    have hζ0 : ζ ≠ 0 := fun h0 => hu.1.ne'
      (hxi (Ioc_subset_Icc_self hu) (left_mem_Icc.2 he.le) (hζ.symm.trans ((congrArg q h0).trans hq0)))
    have hin : ∀ v ∈ Ioo (-1 : ℝ) 2, v • ζ ∈ ball (0 : ℂ) R := fun v hv => by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      nlinarith [abs_le.2 ⟨by linarith [hv.1] , hv.2.le⟩, norm_nonneg ζ, hq.pos,
        abs_nonneg v]
    refine ⟨u, hu, fun v => q (v • ζ), Ioo (-1) 2, 0, 1, ⟨isOpen_Ioo,
      hq.smooth.comp ((contDiff_id.smul contDiff_const).contMDiff.contMDiffOn) hin,
      fun v hv => (hq.mem _ (hin v hv)).1,
      fun v hv => hq.curveVelocity_comp_ne_zero (by fun_prop) (by
        rw [((hasDerivAt_id' v).smul_const ζ).deriv]
        simp [hζ0]) (hin v hv),
      fun v hv r hr he' => smul_left_injective ℝ hζ0 (hq.injOn (hin v hv) (hin r hr) he')⟩,
      zero_lt_one, Icc_subset_Ioo (by norm_num) (by norm_num), by simp [hq0], (congrArg q (one_smul ℝ ζ)).trans hζ,
      fun v hv => hqW (mem_image_of_mem q (hin v ⟨by linarith [hv.1], by linarith [hv.2]⟩))⟩
  have hall := isPreconnected_Ioc.induction₂' (fun u u' => P u ↔ P u') (s := Ioc e₀ e₁)
    (fun u hu => (hiff u hu).mono fun u' h' => ⟨h', h'.symm⟩)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) hu₁ (right_mem_Ioc.2 he)
  exact hall.1 hP₁

/-- **Points near a simple path of a level are pulled back to it** along short tracks in the level,
which miss a closed set off the path and stay in an open set while they begin in a closed one. -/
theorem exists_pullback_to_path [CompactSpace M] {Θ : ℝ → M → M} {δ : ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΘs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ : IsBandFlow h Θ T δ) {x : ℝ → M} {e₀ e₁ : ℝ} (he : e₀ ≤ e₁)
    (hx : ContinuousOn x (Icc e₀ e₁)) (hxt : ∀ u ∈ Icc e₀ e₁, h (x u) = T)
    (hxi : InjOn x (Icc e₀ e₁)) {V : Set (M × M)} (hV : IsOpen V)
    (hxV : ∀ u ∈ Icc e₀ e₁, (x u, x u) ∈ V) :
    ∃ (N : Set M) (τ : M → ℝ) (F : ℝ × M → M), IsOpen N ∧ (∀ u ∈ Icc e₀ e₁, x u ∈ N) ∧
      Continuous τ ∧ (∀ y, τ y ∈ Icc e₀ e₁) ∧ (∀ u ∈ Icc e₀ e₁, τ (x u) = u) ∧
      ContinuousOn F (Icc 0 1 ×ˢ N) ∧ (∀ y ∈ N, h y = T → F (0, y) = y) ∧
      (∀ y ∈ N, F (1, y) = x (τ y)) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ N, h (F (s, y)) = T) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ N, (y, F (s, y)) ∈ V := by
  classical
  have : Nonempty M := ⟨x e₀⟩
  -- the parameter of the nearest point
  set f : Icc e₀ e₁ → M := fun u => x u
  have hfe : IsClosedEmbedding f :=
    (continuousOn_iff_continuous_domRestrict.1 hx).isClosedEmbedding
      fun u v huv => Subtype.ext (hxi u.2 v.2 huv)
  obtain ⟨g, hg, hge⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding
    ⟨fun u : Icc e₀ e₁ => (u : ℝ), continuous_subtype_val⟩ (t := Icc e₀ e₁) (fun u => u.2)
    (nonempty_Icc.2 he) hfe
  have hgx : ∀ u ∈ Icc e₀ e₁, g (x u) = u := fun u hu => congrArg (fun F => F ⟨u, hu⟩) hge
  obtain ⟨d, ι, U, r, Y, hι, hU, hr, -, hY, hinv⟩ :=
    Manifold.exists_smooth_retraction_near_isCompact (I := 𝓡 3) (isCompact_univ (X := M))
  set π : M → M := fun y => Θ (T - h y) y
  have hπ : Continuous π :=
    (hΘs.comp ((contMDiff_const.sub hh).prodMk contMDiff_id)).continuous
  have hr' : ContinuousOn r U := hr.continuousOn
  have hxc : Continuous fun y => x (g y) := hx.comp_continuous g.continuous hg
  set seg : ℝ × M → EuclideanSpace ℝ (Fin d) := fun p =>
    (1 - p.1) • ι p.2 + p.1 • ι (x (g p.2))
  have hseg : Continuous seg :=
    ((continuous_const.sub continuous_fst).smul (hι.continuous.comp continuous_snd)).add
      (continuous_fst.smul (hι.continuous.comp (hxc.comp continuous_snd)))
  set F : ℝ × M → M := fun p => π (r (seg p))
  set D₁ := seg ⁻¹' U
  have hD₁ : IsOpen D₁ := hU.preimage hseg
  have hrs : ContinuousOn (fun p => r (seg p)) D₁ := hr'.comp hseg.continuousOn fun p hp => hp
  set D₂ := D₁ ∩ (fun p => |h (r (seg p)) - T|) ⁻¹' Iio δ
  have hD₂ : IsOpen D₂ := ((hh.continuous.comp_continuousOn hrs).sub continuousOn_const).abs
    |>.isOpen_inter_preimage hD₁ isOpen_Iio
  have hFc : ContinuousOn F D₂ := hπ.comp_continuousOn (hrs.mono inter_subset_left)
  set D₃ := D₂ ∩ (fun p : ℝ × M => (p.2, F p)) ⁻¹' V
  have hD₃ : IsOpen D₃ := (continuous_snd.continuousOn.prodMk hFc).isOpen_inter_preimage hD₂ hV
  set N := {y : M | ∀ s ∈ Icc (0 : ℝ) 1, (s, y) ∈ D₃}
  have hN : IsOpen N := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    obtain ⟨u, v, -, hv, hsu, hyv, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ)))
      (isCompact_singleton (x := y)) hD₃ (by
        rintro ⟨s, y'⟩ ⟨hs, rfl : y' = y⟩
        exact hy s hs)
    exact mem_of_superset (hv.mem_nhds (hyv rfl)) fun y' hy' s hs => huv ⟨hsu hs, hy'⟩
  have hιinv : ∀ y, ι y ∈ U ∧ r (ι y) = y := fun y => hinv y (hY (mem_univ y))
  have hxD : ∀ u ∈ Icc e₀ e₁, ∀ s : ℝ, seg (s, x u) = ι (x u) ∧ F (s, x u) = x u := by
    intro u hu s
    have h1 : seg (s, x u) = ι (x u) := by
      simp only [seg, hgx u hu]
      rw [← add_smul, sub_add_cancel, one_smul]
    refine ⟨h1, ?_⟩
    simp only [F, h1, (hιinv _).2, π, hxt u hu, sub_self, hΘ.map_zero]
  refine ⟨N, g, F, hN, fun u hu s _ => ?_, g.continuous, hg, hgx,
    hFc.mono fun p hp => (hp.2 p.1 hp.1).1, fun y hy hyT => ?_, fun y hy => ?_,
    fun s hs y hy => hΘ.height_of_foot (hy s hs).1.2.le, fun s hs y hy => (hy s hs).2⟩
  · obtain ⟨h1, h2⟩ := hxD u hu s
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show seg (s, x u) ∈ U
      rw [h1]
      exact (hιinv _).1
    · show |h (r (seg (s, x u))) - T| < δ
      rw [h1, (hιinv _).2, hxt u hu, sub_self, abs_zero]
      exact hΘ.pos
    · show (x u, F (s, x u)) ∈ V
      rw [h2]
      exact hxV u hu
  · simp [F, seg, π, (hιinv y).2, hyT, hΘ.map_zero]
  · simp [F, seg, π, (hιinv (x (g y))).2, hxt _ (hg y), hΘ.map_zero]

end Manifold3.SeifertIsotopy
