import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.Disjoint
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.DualSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.OppositeCrossings

/-!
# Curves crossing a third once and one another once

Two curves cross `y` once each and one another once, off `y`. A twist of the first along `y` in
the right sense crosses the second twice in opposite senses, and surgery gives a curve crossing
`y` once and disjoint from parallels of both.

## Main results

* `Canon.IsFibredBand.exists_height_sense`
* `Canon.CarriedKeeping.of_one_crossing`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A derivative along a curve depends on the point of the curve only. -/
theorem SimpleClosedCurve.deriv_comp_eq (c : SimpleClosedCurve (𝓡 2) F) (f : F → ℝ) {s t : ℝ}
    (h : c s = c t) : deriv (fun u => f (c u)) s = deriv (fun u => f (c u)) t := by
  obtain ⟨m, hm⟩ := c.injective_mod s t h
  rw [hm, ← deriv_comp_add_const (fun u => f (c u)) (m : ℝ)]
  refine congrArg (deriv · s) (funext fun u => congrArg f ?_)
  simpa using (c.periodic.int_mul m u).symm

/-- The height in the image of a band. -/
theorem SignedBand.bandHeight_map (b : SignedBand F) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (x : F) :
    bandHeight (b.map φ).band (φ x) = bandHeight b.band x := by
  by_cases h : ∃ q, b.band q = x
  · obtain ⟨q, rfl⟩ := h
    exact ((b.map φ).isAnnularBand.bandHeight_apply q).trans
      (b.isAnnularBand.bandHeight_apply q).symm
  · have h' : ¬ ∃ q, (b.map φ).band q = φ x := fun ⟨q, hq⟩ => h ⟨q, φ.injective hq⟩
    simp [bandHeight, extend_apply' _ _ _ h, extend_apply' _ _ _ h']

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Along a fibre of a band the height in a band about the fibre changes with the first variable
in one sense. -/
theorem IsFibredBand.exists_height_sense {e ea : ℝ × ℝ → F} {a : SimpleClosedCurve (𝓡 2) F}
    {w : ℝ} (hb : IsFibredBand e a w) (he : IsAnnularBand (𝓡 2) ea) (hea : he.parallel 0 = a) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ {P : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t s : ℝ}, HasDerivAt P v t → P t = (0, s) →
      |s| < w → v.1 ≠ 0 → 0 < σ * v.1 * deriv (fun u => bandHeight ea (e (P u))) t := by
  set G : ℝ × ℝ → ℝ := fun q => bandHeight ea (e q)
  have hw := hb.band.pos
  have hfib : ∀ s, |s| < w → e (0, s) = ea (s, 0) := fun s hs => by
    rw [hb.fibre s hs, ← hea]
    rfl
  have hin : ∀ s, |s| < w → ((0 : ℝ), s) ∈ strip w := fun s hs => hs
  have hG : ∀ s, |s| < w → ContDiffAt ℝ ∞ G (0, s) := fun s hs =>
    contMDiffAt_iff_contDiffAt.1 (((hfib s hs).symm ▸ he.contMDiffAt_bandHeight (s, 0)).comp _
      (hb.band.contMDiffAt _ (hin s hs)))
  have hzero : ∀ s, |s| < w → fderiv ℝ G (0, s) (0, 1) = 0 := fun s hs => by
    have hd : HasDerivAt (fun u : ℝ => ((0, u) : ℝ × ℝ)) (0, 1) s :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    refine (((hG s hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hd).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_abs.tendsto s).eventually (gt_mem_nhds hs)] with u hu
    simp [G, hfib u hu, he.bandHeight_apply]
  set g : ℝ → ℝ := fun s => fderiv ℝ G (0, s) (1, 0)
  have hne : ∀ s, |s| < w → g s ≠ 0 := fun s hs h => by
    obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, s) v :
        EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ea (s, 0) (0, 1) :=
      (hb.band.bijective_mfderiv _ (hin s hs)).2 _
    have hc := mfderiv_comp (I' := 𝓡 2) ((0, s) : ℝ × ℝ) (g := bandHeight ea) (f := e)
      (((hfib s hs).symm ▸ he.contMDiffAt_bandHeight (s, 0)).mdifferentiableAt (by simp))
      ((hb.band.contMDiffAt _ (hin s hs)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    have h1 : fderiv ℝ G (0, s) v = 1 := by
      refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) hc).trans ?_
      change mfderiv (𝓡 2) 𝓘(ℝ) (bandHeight ea) (e (0, s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, s) v) = 1
      rw [show (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, s) v : EuclideanSpace ℝ (Fin 2)) = _ from hv,
        hfib s hs]
      exact he.mfderiv_bandHeight _ _
    rw [show v = v.1 • (1, 0) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add, map_smul,
      map_smul, hzero s hs, show fderiv ℝ G (0, s) (1, 0) = 0 from h] at h1
    simp at h1
  have hcont : ContinuousOn g (Ioo (-w) w) := fun s hs => by
    refine ContinuousAt.continuousWithinAt ?_
    exact ((((hG s (abs_lt.2 hs)).fderiv_right (m := ∞) (by simp)).continuousAt.comp
      (f := fun u : ℝ => ((0 : ℝ), u)) (by fun_prop)).clm_apply continuousAt_const)
  have h0 : (0 : ℝ) ∈ Ioo (-w) w := ⟨by linarith, hw⟩
  have hsame : ∀ s, |s| < w → 0 < g 0 * g s := fun s hs => by
    by_contra! hle
    have hsub : uIcc 0 s ⊆ Ioo (-w) w := fun u hu =>
      ordConnected_Ioo.uIcc_subset h0 (abs_lt.1 hs) hu
    obtain ⟨u, hu, hu'⟩ : (0 : ℝ) ∈ g '' uIcc 0 s := intermediate_value_uIcc (hcont.mono hsub) (by
      rcases mul_nonpos_iff.1 hle with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact mem_uIcc.2 (.inr ⟨h₂, h₁⟩)
      · exact mem_uIcc.2 (.inl ⟨h₁, h₂⟩))
    exact hne u (abs_lt.2 (hsub hu)) hu'
  refine ⟨g 0, hne 0 (by simpa using hw), fun {P v t s} hP hPt hs hv => ?_⟩
  have hd : HasDerivAt (fun u => bandHeight ea (e (P u))) (fderiv ℝ G (0, s) v) t := by
    have := (hPt.symm ▸ ((hG s hs).differentiableAt (by simp)).hasFDerivAt :
      HasFDerivAt G (fderiv ℝ G (0, s)) (P t)).comp_hasDerivAt t hP
    exact this
  have hfv : fderiv ℝ G (0, s) v = v.1 * g s := by
    conv_lhs => rw [show v = v.1 • (1, 0) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul, hzero s hs]
    simp [g]
  rw [hd.deriv, hfv, show g 0 * v.1 * (v.1 * g s) = g 0 * g s * (v.1 * v.1) by ring]
  exact mul_pos (hsame s hs) (mul_self_pos.2 hv)

namespace CarriedKeeping

variable [ConnectedSpace F]

/-- Curves crossing `y` once each and one another once, off `y`, are carried to one another
keeping `y`. -/
theorem of_one_crossing (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b y : SimpleClosedCurve (𝓡 2) F} (hyU : y.range ⊆ U) (haU : a.range ⊆ U)
    (hbU : b.range ⊆ U) (hay : a.MeetsOnce y) (hby : b.MeetsOnce y) (ht : a.IsTransverse b) {p : F}
    (hp : a.range ∩ b.range = {p}) (hpy : p ∉ y.range) : CarriedKeeping o U y a b := by
  obtain ⟨p₀, hp₀⟩ := ncard_eq_one.1 hay.2
  obtain ⟨p₁, hp₁⟩ := ncard_eq_one.1 hby.2
  have hne : p₀ ≠ p₁ := by
    rintro rfl
    obtain ⟨h₁, h₂⟩ : p₀ ∈ a.range ∩ y.range := hp₀ ▸ mem_singleton p₀
    exact hpy ((hp.subset ⟨h₁, (hp₁ ▸ mem_singleton p₀ : p₀ ∈ b.range ∩ y.range).1⟩ : p₀ = p) ▸ h₂)
  -- bands about `y` keep off the crossing
  obtain ⟨O, V, hO, hV, hyO, hpV, hOV⟩ := SeparatedNhds.of_isCompact_isCompact y.isCompact_range
    isCompact_singleton (disjoint_singleton_right.2 hpy)
  have hpV : p ∈ V := hpV rfl
  obtain ⟨a', b', y', e, w, η, μ, C, L, ⟨hra, hrb, hry⟩, ⟨ha0, hb0⟩, hB, heUO⟩ :=
    exists_isDualBand o (hU.inter hO) (subset_inter hyU hyO) hay.1 hby.1 hp₀ hp₁ hne
      (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
  have heU : e '' strip w ⊆ U := heUO.trans inter_subset_left
  have heV : ∀ x ∈ V, x ∉ e '' strip w := fun x hx h => disjoint_left.1 hOV (heUO h).2 hx
  have hw := hB.fibred.band.pos
  have hay' : a'.IsTransverse y' := hay.1.of_range_eq hra hry
  have hby' : b'.MeetsOnce y' := ⟨hby.1.of_range_eq hrb hry, by rw [hrb, hry, hby.2]⟩
  obtain ⟨ea, hea, hea0, heaU⟩ := exists_annularBand_subset o hU (hra ▸ haU : a'.range ⊆ U)
  obtain ⟨σ, hσ, hsense⟩ := hB.fibred.exists_height_sense hea hea0
  -- the sense of the crossing at `p` chooses the sense of the twist
  obtain ⟨⟨sp, hsp⟩, tp, htp⟩ : p ∈ a'.range ∩ b'.range := by
    rw [hra, hrb, hp]
    exact mem_singleton p
  set dp := deriv (fun u => bandHeight ea (b' u)) tp with hdpdef
  have hdp : dp ≠ 0 := by
    have hm := hea.mem_range_parallel_iff.1 (show b' tp ∈ (hea.parallel 0).range from
      hea0.symm ▸ ⟨sp, hsp.trans htp.symm⟩)
    exact (hea.isTransverse_parallel_iff b' 0).1 (hea0.symm ▸ ht.of_range_eq hra hrb) tp hm.1 hm.2
  obtain ⟨n, hn⟩ : ∃ n : ℤˣ, 0 < ((n : ℤ) : ℝ) * (σ * dp) := by
    rcases (mul_ne_zero hσ hdp).lt_or_gt with h | h
    · exact ⟨-1, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩
  obtain ⟨r, hr, hrw, htw⟩ := (hB.eventually_twist n).exists
  obtain ⟨hband, hrange⟩ := (hB.fibred.band.mono hr hrw.le).isBand_squeezeLine
  obtain ⟨t₀, j, ht₀, hin, hval, hpos, hq, hmeet⟩ := htw hband
  obtain ⟨hcarry, hTy, hTU, hTfix⟩ := hB.carriedKeeping_twist o heU hay'
    (by rw [hra, hry]; exact hay.2) hr hrw hband n
  set T := bandTwist hband (n : ℤ)
  set γ := a'.mapDiffeomorph T
  have hstrip : e '' strip r ⊆ e '' strip w := image_mono fun q hq =>
    lt_trans (show |q.2| < r from hq) hrw
  have hTV : ∀ x ∈ V, T x = x := fun x hx => hTfix x fun h => heV x hx (hstrip h)
  have hTe : ∀ x s, |s| < w → T (e (x, s)) = e (x + (n : ℤ) * squeezedStep r s, s) := fun x s hs =>
    hB.fibred.band.twist_squeezeLine_apply hr hrw.le n hs
  have ht₀' : t₀ ∈ Icc (-η) η := ⟨(abs_lt.1 ht₀).1.le, (abs_lt.1 ht₀).2.le⟩
  have hin' : |(L t₀).2| < w := hin.trans hrw
  have hqs : b' t₀ ∈ e '' strip w := ⟨L t₀, hin', (hB.path t₀ ht₀').2.1⟩
  -- the band about the twisted curve
  set f : SignedBand F := (⟨ea, hea, 1⟩ : SignedBand F).map T
  have hfa := f.isAnnularBand
  have hf0 : hfa.parallel 0 = γ := SimpleClosedCurve.ext_toFun (funext fun x => by
    change T (ea (x, 0)) = T (a' x)
    rw [← hea0]
    rfl)
  have hfU : range f.band ⊆ U := by
    change range (T ∘ ea) ⊆ U
    rw [range_comp, ← hTU]
    exact image_mono heaU
  have hh : ∀ x, bandHeight f.band x = bandHeight ea (T.symm x) := fun x => by
    conv_lhs => rw [← T.apply_symm_apply x]
    exact (⟨ea, hea, 1⟩ : SignedBand F).bandHeight_map T _
  set D := fun t => deriv (fun u => bandHeight f.band (b' u)) t
  have hDp : ∀ t, b' t = p → D t = dp := fun t h => by
    refine (b'.deriv_comp_eq (bandHeight f.band) (h.trans htp.symm)).trans
      (EventuallyEq.deriv_eq ?_)
    filter_upwards [b'.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
      (hV.mem_nhds (show b' tp ∈ V from htp.symm ▸ hpV))] with u hu
    rw [hh]
    exact congrArg (bandHeight ea) ((congrArg T.symm (hTV _ hu)).symm.trans (T.symm_apply_apply _))
  have hDq : dp * D t₀ < 0 := by
    set P : ℝ → ℝ × ℝ := fun u =>
      ((L u).1 + j - (n : ℤ) * squeezedStep r (L u).2, (L u).2) with hPdef
    have hL := (hB.path t₀ ht₀').1.hasDerivAt
    have hL₁ : HasDerivAt (fun u => (L u).1) (deriv L t₀).1 t₀ := hL.fst
    have hL₂ : HasDerivAt (fun u => (L u).2) (deriv L t₀).2 t₀ := hL.snd
    have hPs : HasDerivAt (fun u => squeezedStep r (L u).2)
        (deriv (squeezedStep r) (L t₀).2 * (deriv L t₀).2) t₀ :=
      ((contDiff_squeezedStep hr).differentiable (by simp) _).hasDerivAt.comp t₀ hL₂
    have hP : HasDerivAt P ((deriv L t₀).1 -
        (n : ℤ) * (deriv (squeezedStep r) (L t₀).2 * (deriv L t₀).2), (deriv L t₀).2) t₀ :=
      ((hL₁.add_const (j : ℝ)).fun_sub (hPs.const_mul _)).prodMk hL₂
    have hP0 : P t₀ = (0, (L t₀).2) := by simp [hPdef, hval]
    set v := (deriv L t₀).1 - (n : ℤ) * (deriv (squeezedStep r) (L t₀).2 * (deriv L t₀).2)
    have hnv : ((n : ℤ) : ℝ) * v < 0 := by
      rcases Int.units_eq_one_or n with rfl | rfl <;> simp [v] at hpos ⊢ <;> linarith
    have hs := hsense hP hP0 hin' (by rintro (h : v = 0); simp [h] at hnv)
    have hev : (fun u => bandHeight f.band (b' u)) =ᶠ[𝓝 t₀] fun u => bandHeight ea (e (P u)) := by
      filter_upwards [Icc_mem_nhds (abs_lt.1 ht₀).1 (abs_lt.1 ht₀).2,
        ((continuous_abs.tendsto _).comp hL.continuousAt.snd).eventually (gt_mem_nhds hin')]
        with u hu hu'
      have he : T (e (P u)) = b' u := by
        rw [hPdef]
        refine (hTe _ _ hu').trans ?_
        rw [sub_add_cancel, hB.fibred.band.apply_add_int, ← (hB.path u hu).2.1]
      rw [hh]
      exact congrArg (bandHeight ea)
        ((congrArg T.symm he).symm.trans (T.symm_apply_apply _))
    rw [show D t₀ = _ from hev.deriv_eq]
    by_contra! h
    have h1 := mul_nonneg (mul_self_nonneg σ) h
    nlinarith [mul_pos hn hs]
  -- the two common points of the twisted curve and `b`
  have hpq : b' tp ≠ b' t₀ := fun h => heV _ (htp.symm ▸ hpV) (h ▸ hqs)
  have hpair : ∀ x ∈ γ.range ∩ b'.range, x = b' tp ∨ x = b' t₀ := by
    rintro x ⟨⟨s, rfl⟩, t, hst⟩
    by_cases hm : b' t ∈ e '' strip w
    · exact .inr (hst ▸ (hmeet s t hst.symm hm).1)
    have hs : a' s ∉ e '' strip r := fun hm' => by
      obtain ⟨⟨x, v⟩, hv, hxv⟩ := hm'
      refine hm ?_
      rw [hst]
      change T (a' s) ∈ _
      have hv' : |v| < w := lt_trans (show |v| < r from hv) hrw
      rw [← hxv]
      exact ⟨_, show ((x + (n : ℤ) * squeezedStep r v, v) : ℝ × ℝ) ∈ strip w from hv',
        (hTe x v hv').symm⟩
    have hmem : T (a' s) ∈ a.range ∩ b.range :=
      ⟨(hTfix _ hs).symm ▸ hra ▸ ⟨s, rfl⟩, hrb ▸ ⟨t, hst⟩⟩
    exact .inl (((hp.subset hmem : T (a' s) = p)).trans htp.symm)
  have hγp : b' tp ∈ γ.range := ⟨sp, by
    change T (a' sp) = _
    rw [hsp, htp, hTV p hpV]⟩
  have hγb : γ.IsTransverse b' := by
    rw [← hf0, hfa.isTransverse_parallel_iff]
    intro t h₁ h₂
    have hmem := hfa.mem_range_parallel_iff.2 ⟨h₁, h₂⟩
    rw [hf0] at hmem
    rcases hpair _ ⟨hmem, t, rfl⟩ with h | h
    · rw [show deriv (fun u => bandHeight f.band (b' u)) t = dp from hDp t (h.trans htp)]
      exact hdp
    · rw [b'.deriv_comp_eq (bandHeight f.band) h]
      exact right_ne_zero_of_mul hDq.ne
  -- the twisted curve crosses `y` off `b`
  have hTp : T p₀ ∉ b'.range := fun h => by
    have hTy₀ : T p₀ ∈ y'.range :=
      hTy.subset ⟨p₀, hry.symm ▸ (hp₀ ▸ mem_singleton p₀ : p₀ ∈ a.range ∩ y.range).2, rfl⟩
    have he1 : T p₀ = e ((n : ℤ) * squeezedStep r 0, 0) := by
      rw [← ha0, ← hB.fibred.fibre 0 (by simpa using hw), hTe 0 0 (by simpa using hw), zero_add]
    have he2 : p₁ = e (1 / 4, 0) := by
      rw [← hb0, ← (hB.path 0 ⟨by linarith [hB.pos], hB.pos.le⟩).2.1, hB.start]
    have h' : T p₀ = p₁ := (hp₁.subset ⟨hrb ▸ h, hry ▸ hTy₀⟩ : T p₀ = p₁)
    obtain ⟨-, m, hm⟩ := hB.fibred.band.injective_mod _ (mk_zero_mem_strip hw _) _
      (mk_zero_mem_strip hw _) (he1.symm.trans (h'.trans he2))
    simp only [squeezedStep_zero hr] at hm
    rcases Int.units_eq_one_or n with rfl | rfl <;> push_cast at hm
    · have : (-1 : ℝ) < m ∧ (m : ℝ) < 0 := by constructor <;> linarith
      have : -1 < m ∧ m < 0 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
    · have : (0 : ℝ) < m ∧ (m : ℝ) < 1 := by constructor <;> linarith
      have : 0 < m ∧ m < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
  have hγy : γ.MeetsOnce y' ∧ γ.range ∩ y'.range = {T p₀} := by
    have h : γ.range ∩ y'.range = {T p₀} := by
      rw [a'.range_mapDiffeomorph, ← hTy, ← image_inter (f := ⇑T) T.injective, hra, hry, hp₀,
        image_singleton]
    exact ⟨⟨(hay'.mapDiffeomorph T).of_range_eq rfl (by rw [y'.range_mapDiffeomorph, hTy]),
      by rw [h, ncard_singleton]⟩, h⟩
  have hoff : Disjoint (γ.range ∩ b'.range) y'.range := disjoint_left.2 fun x hx hxy =>
    hTp ((hγy.2.subset ⟨hx.1, hxy⟩ : x = T p₀) ▸ hx.2)
  have h2 : 2 ≤ (γ.range ∩ b'.range).ncard := by
    refine (ncard_pair hpq).symm.le.trans ?_
    exact ncard_le_ncard (insert_subset ⟨hγp, tp, rfl⟩ (singleton_subset_iff.2 ⟨hq, t₀, rfl⟩))
      (finite_inter_range o hγb)
  obtain ⟨x₀, x₁, φ₀, φ₁, hx, hx', hφ, hφ', hends, hfree, hyarc⟩ :=
    γ.exists_dual_arcs o hγb hγy.1 hby' hoff h2
  have hmemφ : b' φ₀ ∈ γ.range ∧ b' φ₁ ∈ γ.range := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;>
      first
      | exact ⟨⟨_, e₀⟩, _, e₁⟩
      | exact ⟨⟨_, e₁⟩, _, e₀⟩
  have hdist : b' φ₀ ≠ b' φ₁ := fun h => hφ.ne
    (b'.injOn_Ico φ₀ ⟨le_rfl, by linarith⟩ ⟨hφ.le, hφ'⟩ h)
  have hDopp : D φ₀ * D φ₁ < 0 := by
    have hq' : ∀ t, b' t = b' t₀ → D t = D t₀ := fun t h => b'.deriv_comp_eq _ h
    rcases hpair _ ⟨hmemφ.1, φ₀, rfl⟩ with h | h <;> rcases hpair _ ⟨hmemφ.2, φ₁, rfl⟩ with h' | h'
    · exact absurd (h.trans h'.symm) hdist
    · rwa [hDp _ (h.trans htp), hq' _ h']
    · rwa [hDp _ (h'.trans htp), hq' _ h, mul_comm]
    · exact absurd (h.trans h'.symm) hdist
  -- the arc of the twisted curve is free of `b` and crosses it in opposite senses at its ends
  obtain ⟨eb, heb, heb0, hebU⟩ := exists_annularBand_subset o hU (hrb ▸ hbU : b'.range ⊆ U)
  have hcore : ∀ x, f.band (x, 0) = γ x := fun x => by rw [← hf0]; rfl
  have hcoreb : ∀ x, eb (x, 0) = b' x := fun x => by rw [← heb0]; rfl
  have hγopp : deriv (fun u => bandHeight eb (γ u)) x₀ *
      deriv (fun u => bandHeight eb (γ u)) x₁ < 0 := by
    have key : ∀ {s s' t t'}, γ s = b' t → γ s' = b' t' → D t * D t' < 0 →
        deriv (fun u => bandHeight eb (γ u)) s * deriv (fun u => bandHeight eb (γ u)) s' < 0 := by
      intro s s' t t' h h' hD
      have := hfa.deriv_height_mul_mul_pos o heb (by rw [hf0, heb0]; exact hγb.symm)
        (s₀ := s) (t₀ := t) (s₁ := s') (t₁ := t') (by rw [hcore, hcoreb, h])
        (by rw [hcore, hcoreb, h'])
      simp only [hcore, hcoreb] at this
      by_contra! hle
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hD.le hle]
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · exact key e₀ e₁ hDopp
    · exact key e₀ e₁ (by rwa [mul_comm])
  have hγfree : ∀ x ∈ Ioo x₀ x₁, γ x ∉ (heb.parallel 0).range := fun x hxI hxb => by
    rw [heb0] at hxb
    have h := hpair _ ⟨⟨x, rfl⟩, hxb⟩
    have hor : γ x = b' φ₀ ∨ γ x = b' φ₁ := by
      rcases hpair _ ⟨hmemφ.1, φ₀, rfl⟩ with h₀ | h₀ <;>
        rcases hpair _ ⟨hmemφ.2, φ₁, rfl⟩ with h₁ | h₁ <;> rcases h with h | h <;>
        first
        | exact absurd (h₀.trans h₁.symm) hdist
        | exact .inl (h.trans h₀.symm)
        | exact .inr (h.trans h₁.symm)
    have hinj : ∀ z ∈ Icc x₀ x₁, γ x = γ z → x = z := fun z hz h =>
      γ.injOn_Ico x₀ ⟨hxI.1.le, by linarith [hxI.2]⟩ ⟨hz.1, by linarith [hz.2]⟩ h
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rcases hor with h | h
    all_goals
      first
      | exact hxI.1.ne' (hinj x₀ (left_mem_Icc.2 hx.le) (h.trans e₀.symm))
      | exact hxI.2.ne (hinj x₁ (right_mem_Icc.2 hx.le) (h.trans e₁.symm))
  -- parallels missing the arcs, and the surgery
  have hp₀b : b' t₀ ∈ b'.range := ⟨t₀, rfl⟩
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (hfa.eventually_meetsOnce o hf0 hγy.1 (p := p₁) (fun h => hTp
      ((hγy.2.subset ⟨h, hry.symm ▸ (hp₁ ▸ mem_singleton p₁ : p₁ ∈ b.range ∩ y.range).2⟩ :
        p₁ = T p₀) ▸ hrb.symm ▸ (hp₁ ▸ mem_singleton p₁ : p₁ ∈ b.range ∩ y.range).1)))
  obtain ⟨r₁, hr₁, hr₁δ, hγ't, hγ'arc⟩ := hfa.exists_parallel_disjoint_arc o (g := b')
    (hf0.symm ▸ hγb) (hf0.symm ▸ hmemφ.1) (fun t h => hf0.symm ▸ hfree t h) hDopp hδ
  obtain ⟨hγ'y, -⟩ := hev (show dist r₁ 0 < δ by rwa [Real.dist_eq, sub_zero])
  obtain ⟨δ', hδ', hev'⟩ := Metric.eventually_nhds_iff.1
    (heb.eventually_ncard_eq o (g := y') (heb0.symm ▸ hby'.1))
  have hx₀b : γ x₀ ∈ (heb.parallel 0).range := by
    rcases hends with ⟨e₀, -⟩ | ⟨e₀, -⟩ <;> rw [heb0, e₀] <;> exact ⟨_, rfl⟩
  obtain ⟨r₂, hr₂, hr₂δ, hb't, hb'arc⟩ := heb.exists_parallel_disjoint_arc o (g := γ)
    (heb0.symm ▸ hγb.symm) hx₀b hγfree hγopp hδ'
  obtain ⟨hb'y, hb'card⟩ := hev' (show dist r₂ 0 < δ' by rwa [Real.dist_eq, sub_zero])
  rw [heb0, hby'.2] at hb'card
  have hsub : ∀ {g : ℝ × ℝ → F} (hg : IsAnnularBand (𝓡 2) g) (s : ℝ), range g ⊆ U →
      (hg.parallel s).range ⊆ U := fun {g} hg s h =>
    ((range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ : (hg.parallel s).range ⊆ range g)).trans h
  have hγU : γ.range ⊆ U := by rw [← hf0]; exact hsub hfa 0 hfU
  have hdisγ : Disjoint γ.range (hfa.parallel r₁).range := hf0 ▸ hfa.disjoint_parallel hr₁.symm
  have hdisb : Disjoint b'.range (heb.parallel r₂).range := heb0 ▸ heb.disjoint_parallel hr₂.symm
  obtain ⟨c, hcU, hcy, -, -, hcγ, -, hcb⟩ := γ.exists_dual_surgery o hU hγU (hrb ▸ hbU) hγb
    hγy.1.1 hby' hoff hx hx' hφ hφ' hends hfree hyarc hdisγ hdisb hγ't.symm hb't.symm
  have hyU' : y'.range ⊆ U := hry ▸ hyU
  have h₁ := of_disjoint o hU hyU' hγU (hsub hfa r₁ hfU) hγy.1 hγ'y hdisγ
  have h₂ := of_disjoint o hU hyU' (hsub hfa r₁ hfU) hcU hγ'y hcy (by
    rw [disjoint_iff_inter_eq_empty, inter_comm, hcγ, inter_comm, hγ'arc.inter_eq])
  have h₃ := of_disjoint o hU hyU' hcU (hsub heb r₂ hebU) hcy ⟨hb'y, hb'card⟩ (by
    rw [disjoint_iff_inter_eq_empty, hcb, inter_comm, hb'arc.inter_eq])
  have h₄ := of_disjoint o hU hyU' (hsub heb r₂ hebU) (hrb ▸ hbU) ⟨hb'y, hb'card⟩ hby' hdisb.symm
  exact (hcarry.trans (h₁.trans (h₂.trans (h₃.trans h₄)))).congr_range hra hrb hry

end CarriedKeeping

end Canon
