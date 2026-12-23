import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.LocalFraming
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteSlideData

/-!
# Framings and slides at a straight crossing

A link in general position with a straight crossing that nothing else comes near carries framings
that make the crossing a wide site, blackboard on the lower component and with any numbers on the
others. At every wide site some link is the slide there, also with components and directions.

## Main results

* `Canon.Link.exists_wideSite`: the framings.
* `Canon.SpatialFramedLink.WideSite.exists_isOrientedSlideAt`: the slide.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open BandAxes Skein.Slide SpatialFramedLink

/-- The change of parameter at a site moves a parameter only inside one window of radius `3/8`
about the site, and within that window. -/
lemma siteTime_zero_cases {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 16) (t : ℝ) :
    siteTime κ 0 t = t ∨ ∃ n : ℤ, |t - 1 / 8 - n| < 3 / 8 ∧
      |siteTime κ 0 t - 1 / 8 - n| < 3 / 8 := by
  set n := ⌊t + 3 / 8⌋
  have h0 : siteOffset t = siteOffset (t - n) := by
    have := siteOffset_periodic.sub_int_mul_eq n (x := t)
    rw [mul_one] at this
    exact this.symm
  have hmem : t - n + 3 / 8 ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [Int.floor_le (t + 3 / 8)], by linarith [Int.lt_floor_add_one (t + 3 / 8)]⟩
  set x := t - 1 / 8 - n
  have hoff : siteOffset t = x * Real.smoothTransition (2 - 64 * x ^ 2) := by
    rw [h0, siteOffset, periodicContinuation_eq one_pos _ hmem, siteBump,
      show t - n + 3 / 8 - 1 / 2 = x by simp only [x]; ring]
  rcases le_or_gt (3 / 8) |x| with hx | hx
  · left
    have : 9 / 64 ≤ x ^ 2 := by
      rw [← sq_abs]
      nlinarith
    rw [siteTime, hoff, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · refine .inr ⟨n, hx, ?_⟩
    rw [show siteTime κ 0 t - 1 / 8 - n =
      x * (1 + (16 * κ - 1) * Real.smoothTransition (2 - 64 * x ^ 2)) by
        rw [siteTime, hoff]; simp only [x]; ring, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg x) ?_).trans_lt hx
    have h1 := Real.smoothTransition.nonneg (2 - 64 * x ^ 2)
    have h2 := Real.smoothTransition.le_one (2 - 64 * x ^ 2)
    rw [abs_le]
    constructor <;> nlinarith

namespace Link

variable {M : Link} {i j : Fin M.numComponents}

/-- Along a straight stretch of radius `3/8` the velocity is the direction of the line. -/
lemma deriv_of_straight {v P : E3}
    (hl : ∀ s, |s| ≤ 3 / 8 → M.curve i (1 / 8 + s) = P + s • v) {t : ℝ} {n : ℤ}
    (h : |t - 1 / 8 - n| < 3 / 8) : deriv (M.curve i) t = v := by
  have hev : M.curve i =ᶠ[𝓝 t] fun u => P + (u - 1 / 8 - n) • v := by
    filter_upwards [(((continuous_id.sub continuous_const).sub continuous_const).abs.continuousAt
      (x := t)).eventually_lt_const (show |t - 1 / 8 - (n : ℝ)| < 3 / 8 from h)] with u hu
    have hp := (M.periodic i).sub_int_mul_eq n (x := u)
    rw [mul_one] at hp
    simp only [Pi.sub_apply, id] at hu
    rw [← hp, ← hl _ hu.le]
    congr 1
    simp
    ring
  refine (HasDerivAt.congr_of_eventuallyEq ?_ hev).deriv
  simpa using (((hasDerivAt_id t).sub_const (1 / 8 : ℝ)).sub_const
    (n : ℝ)).smul_const v |>.const_add P

/-- A straight crossing that nothing else comes near becomes a wide site with framings that have
the blackboard field on the lower component and given numbers on the others. -/
theorem exists_wideSite (hg : M.IsGeneric) (hij : i ≠ j)
    (hu : ∀ s, |s| ≤ 3 / 8 → M.curve i (1 / 8 + s) = !₂[s, s, 1])
    (hl : ∀ s, |s| ≤ 3 / 8 → M.curve j (1 / 8 + s) = !₂[-s, s, -1])
    (hclear : ∀ k t, M.curve k t ∈ crossingBand 0 (1 / 16) '' bandCube →
      ∃ s, |s| ≤ 1 / 8 ∧ ∃ m : ℤ, t = 1 / 8 + s + m ∧ (k = i ∨ k = j))
    (a : Fin M.numComponents → ℤ) :
    ∃ (v : Fin M.numComponents → ℝ → E3) (hv : ∀ k, IsFraming (M.curve k) (v k)),
      (⟨M, v, hv⟩ : SpatialFramedLink).WideSite i j ∧ v j = blackboardField (M.curve j) ∧
      ∀ k, k ≠ j → (⟨M, v, hv⟩ : SpatialFramedLink).framingNumber k = a k := by
  classical
  have hui : ∀ s, |s| ≤ 3 / 8 → M.curve i (1 / 8 + s) = !₂[0, 0, 1] + s • (!₂[1, 1, 0] : E3) :=
    fun s hs => by rw [hu s hs]; ext k; fin_cases k <;> simp
  have hlj : ∀ s, |s| ≤ 3 / 8 → M.curve j (1 / 8 + s) = !₂[0, 0, -1] + s • (!₂[-1, 1, 0] : E3) :=
    fun s hs => by rw [hl s hs]; ext k; fin_cases k <;> simp
  have hvi : deriv (M.curve i) (1 / 8) = !₂[1, 1, 0] :=
    deriv_of_straight hui (n := 0) (by norm_num)
  obtain ⟨w, hw, hwn, δ, hδ, hwA⟩ := M.exists_hasPushOffLinking_eq_near (k := i) (a i) (1 / 8)
    (A := !₂[1, -1, 0]) fun c e => by
      rw [hvi] at e
      have h0 := congrArg (fun p : E3 => p 0) e
      have h1 := congrArg (fun p : E3 => p 1) e
      simp at h0 h1
      linarith
  -- squeeze the constant stretch of the framing onto the whole side
  set κ := min (1 / 16) (δ / 2)
  have hκ : 0 < κ := lt_min (by norm_num) (half_pos hδ)
  set T := Real.smoothTransition
  let K : ℝ → ℝ := fun u => 1 / 16 + T u * (κ - 1 / 16)
  have hK : ∀ u, 0 < K u ∧ K u ≤ 1 / 16 := fun u => by
    have h0 : 0 ≤ T u := Real.smoothTransition.nonneg u
    have h1 : T u ≤ 1 := Real.smoothTransition.le_one u
    have h2 : κ ≤ 1 / 16 := min_le_left _ _
    constructor <;> simp only [K] <;> nlinarith
  have hWf : ∀ u, IsFraming (M.curve i) fun t => w (siteTime (K u) 0 t) := fun u => by
    refine ⟨hw.smooth.comp (siteReparam (hK u).1 (hK u).2 0).smooth, fun t => ?_, fun t c e => ?_⟩
    · show w ((siteReparam (hK u).1 (hK u).2 0).toFun (t + 1)) = _
      rw [CircleReparam.map_add_one, hw.periodic]
      rfl
    · refine hw.ne_smul_deriv _ c (e.trans ?_)
      rcases siteTime_zero_cases (hK u).1 (hK u).2 t with h | ⟨n, h₁, h₂⟩
      · rw [h]
      · rw [deriv_of_straight hui h₁, deriv_of_straight hui h₂]
  have hWs : ContDiff ℝ ∞ (uncurry fun u t => w (siteTime (K u) 0 t)) := by
    refine hw.smooth.comp ?_
    have hT : ContDiff ℝ ∞ fun z : ℝ × ℝ => T z.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    show ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      z.2 + (16 * (1 / 16 + T z.1 * (κ - 1 / 16)) - 1) * siteOffset z.2 - 0
    exact (contDiff_snd.add (((contDiff_const.mul (contDiff_const.add (hT.mul contDiff_const))).sub
      contDiff_const).mul (contDiff_siteOffset.comp contDiff_snd))).sub contDiff_const
  have hn1 : HasPushOffLinking (M.curve i) (fun t => w (siteTime (K 1) 0 t)) (a i) :=
    HasPushOffLinking.of_family (Γ := fun _ => M.curve i) ((M.smooth i).comp contDiff_snd) hWs
      (fun _ => M.periodic i) (fun _ s t h => (M.eq_imp i i s t h).2) (fun _ => M.deriv_ne_zero i)
      hWf (k := a i) (by
        rw [show (fun t => w (siteTime (K 0) 0 t)) = w from funext fun t => by
          rw [show K 0 = 1 / 16 by simp [K, T, Real.smoothTransition.zero], siteTime_origin]]
        exact hwn)
  obtain ⟨v₀, hv₀, hn₀⟩ := exists_framingNumber_eq_apply M a
  let v : Fin M.numComponents → ℝ → E3 := fun k =>
    if k = i then fun t => w (siteTime (K 1) 0 t)
    else if k = j then blackboardField (M.curve j) else v₀ k
  have hvI : v i = fun t => w (siteTime (K 1) 0 t) := if_pos rfl
  have hvJ : v j = blackboardField (M.curve j) := (if_neg hij.symm).trans (if_pos rfl)
  have hv : ∀ k, IsFraming (M.curve k) (v k) := fun k => by
    rcases eq_or_ne k i with rfl | hki
    · rw [hvI]; exact hWf 1
    rcases eq_or_ne k j with rfl | hkj
    · rw [hvJ]; exact (M.blackboard hg.immersed).isFraming k
    · simp only [v, if_neg hki, if_neg hkj]; exact hv₀ k
  refine ⟨v, hv, ⟨hij, fun s hs => ⟨hu s (hs.trans (by norm_num)), ?_⟩,
    fun s hs => ⟨hl s (hs.trans (by norm_num)), ?_⟩, hclear⟩, hvJ, fun k hkj => ?_⟩
  · show v i _ = _
    rw [hvI]
    obtain ⟨s0, s1⟩ := abs_le.1 hs
    simp only
    rw [siteTime_of_mem _ _ ⟨by linarith, by linarith⟩]
    refine hwA _ ?_
    have hK1 : K 1 = κ := by simp [K, T, Real.smoothTransition.one]
    rw [hK1, show 1 / 8 + (16 * κ * (1 / 8 + s - 1 / 8) - 0) - 1 / 8 = 16 * κ * s by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 16 * κ)]
    have : κ ≤ δ / 2 := min_le_right _ _
    nlinarith [abs_nonneg s]
  · show v j _ = _
    rw [hvJ, blackboardField, deriv_of_straight hlj (n := 0)
      (by simp; exact hs.trans_lt (by norm_num))]
    ext m
    fin_cases m <;> simp
  · rcases eq_or_ne k i with rfl | hki
    · refine framingNumber_eq_of_hasPushOffLinking _ _ ?_
      show HasPushOffLinking (M.curve k) (v k) _
      rw [hvI]
      exact hn1
    · refine framingNumber_eq_of_hasPushOffLinking _ _ ?_
      show HasPushOffLinking (M.curve k) (v k) _
      have h := hasPushOffLinking_framingNumber ⟨M, v₀, hv₀⟩ k
      rw [hn₀ k] at h
      simpa only [v, if_neg hki, if_neg hkj] using h

end Link

namespace SpatialFramedLink

variable {L : SpatialFramedLink} {i j : Fin L.numComponents}

/-- At a wide site some link is the slide of the upper component over the lower one, keeping
components and directions. -/
theorem WideSite.exists_isOrientedSlideAt (h : L.WideSite i j) :
    ∃ (B : SpatialFramedLink) (τ : Fin L.numComponents ≃ Fin B.numComponents),
      L.IsOrientedSlideAt i j 0 B τ := by
  classical
  obtain ⟨σ, hσ⟩ := h.exists_isThinWidth
  have hp : IsSiteBand σ (1 / 16) 0 σ :=
    ⟨by norm_num, le_rfl, hσ.pos.le, hσ.pos, le_rfl, .inl ⟨rfl, le_rfl⟩⟩
  set D := h.slideData hσ hp
  let cf : Fin L.numComponents → ℝ := fun k => if k = i ∨ k = j then 1 / 40 else 1
  have hcf : ∀ k, 0 < cf k := fun k => by simp only [cf]; split_ifs <;> norm_num
  -- the stretched link with the component slid over lowered
  let L₀ := L.reparameterised (fun _ => .id) cf hcf
  have hspec : ∀ k, k ≠ i → k ≠ j → ∀ u, L.curve k u ∈ spectators L i j := fun k h₁ h₂ u =>
    mem_iUnion.2 ⟨⟨k, h₁, h₂⟩, u, rfl⟩
  have hDb : D.b = L.curve j := funext fun t => by
    show L.pushOff j 0 (siteTime (1 / 16) 0 t) = _
    rw [siteTime_origin]
    simp [pushOff]
  have hDvb : D.vb = L₀.framing j := funext fun t => by
    show (2 * (1 / 16) / 5 : ℝ) • L.framing j (siteTime (1 / 16) 0 t) =
      cf j • L.framing j t
    rw [siteTime_origin, show cf j = 1 / 40 from if_pos (.inr rfl)]
    norm_num
  have hfit : FitsAt L₀ j (fun t => D.b t - D.width • D.vb t) D.vb :=
    { smooth := D.smooth_b.sub (D.smooth_vb.const_smul _)
      periodic := fun t => by simp only [D.periodic_b t, D.periodic_vb t]
      deriv_ne_zero := fun t => (D.independent_b _ (right_mem_Icc.2 D.width_pos.le) t).ne_zero 0
      eq_imp := fun s t e => (D.injective_annulus _ (right_mem_Icc.2 D.width_pos.le) _
        (right_mem_Icc.2 D.width_pos.le) s t e).2
      ne_curve := fun k hk s t e => by
        rcases eq_or_ne k i with hki | hki
        · refine D.annulus_ne_a _ (right_mem_Icc.2 D.width_pos.le) s t (e.trans ?_)
          show L.curve k t = L.curve i (siteTime (1 / 16) 0 t)
          rw [siteTime_origin, hki]
        · refine D.spectators_annulus _ (right_mem_Icc.2 D.width_pos.le) s ?_
          rw [e]
          exact hspec k hki hk t
      isFraming := ⟨D.smooth_vb, D.periodic_vb, fun t a e => by
        have := (LinearIndependent.pair_iff.1
          (D.independent_b _ (right_mem_Icc.2 D.width_pos.le) t) a (-1)
          (by rw [e]; module)).2
        norm_num at this⟩ }
  set L₁ := replace hfit
  have hcj : L₁.curve j = fun t => D.b t - D.width • D.vb t := replace_curve_self hfit
  have hfj : L₁.framing j = D.vb := replace_framing_self hfit
  have hck : ∀ k, k ≠ j → L₁.curve k = L.curve k := fun k hk =>
    (replace_curve_of_ne hfit hk).trans rfl
  have hfk : ∀ k, k ≠ j → L₁.framing k = fun t => cf k • L.framing k t := fun k hk =>
    (replace_framing_of_ne hfit hk).trans rfl
  obtain ⟨B, e, φ, hband, hcs, hfs⟩ := D.exists_isBandedAlong (L := L₁) h.ne
    isBandCap_bandCap isBandCap_bandCap
    (fun k h₁ h₂ => range_subset_iff.2 fun u => by rw [hck k h₂]; exact hspec k h₁ h₂ u)
    (funext fun t => by
      rw [hck i h.ne]
      show L.curve i (siteTime (1 / 16) 0 t) = _
      rw [siteTime_origin])
    (funext fun t => by
      rw [hfk i h.ne]
      show (2 * (1 / 16) / 5 : ℝ) • L.framing i (siteTime (1 / 16) 0 t) = cf i • L.framing i t
      rw [siteTime_origin, show cf i = 1 / 40 from if_pos (.inl rfl)]
      norm_num)
    (funext fun t => by
      show D.b t = L₁.curve j t + D.width • L₁.framing j t
      rw [hcj, hfj]
      module)
    hfj.symm
  obtain ⟨-, -, -, -, -, hsame, -⟩ := id hband
  refine ⟨B, e, h.isOrientedSlideAt hσ hp isBandCap_bandCap isBandCap_bandCap (M := B) (f := e)
    ⟨h.ne, hcs, hfs, ?_, ?_, fun k hki hkj => ?_, fun k hki hkj => ?_⟩
    ((show e.symm.trans e = Equiv.refl _ from Equiv.symm_trans_self e) ▸ isIsotopicVia_refl B)⟩
  · exact (hsame j h.ne.symm).1.trans hcj
  · exact (hsame j h.ne.symm).2.trans hfj
  · exact (hsame k hki).1.trans (hck k hkj)
  · refine (hsame k hki).2.trans ((hfk k hkj).trans (funext fun t => ?_))
    rw [show cf k = 1 from if_neg (by simp [hki, hkj]), one_smul]

/-- At a wide site some link is the slide of the upper component over the lower one. -/
theorem WideSite.exists_isSlideAt (h : L.WideSite i j) : ∃ B, L.IsSlideAt i j 0 B :=
  let ⟨B, _, hB⟩ := h.exists_isOrientedSlideAt
  ⟨B, hB.isSlideAt (isIsotopic_refl B).isIsotopicUnoriented⟩

end SpatialFramedLink

end Canon

end
