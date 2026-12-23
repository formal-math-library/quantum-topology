import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentPassage
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.TangencyMove

/-!
# The top passing a critical point of the level

Over every small disc such a passage has a stretch with a second move in which the top slides:
every crossing over the disc is a crossing of the top.

## Main results

* `Link.FarArc.IsPassage.isSlideStretch`;
* `Link.FarArc.IsTurnPair.eventually_exists_slide_of_tangency`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real
open Real (sin cos)

namespace Canon

open LinkHomology

namespace Link.FarArc

variable {L : Link} {F : L.FarArc}

/-- A parameter has a window on which one property holds, and a second one off the parameter. -/
theorem exists_window {P Q : ℝ → Prop} {t : ℝ} (hP : ∀ᶠ s in 𝓝 t, P s)
    (hQ : ∀ᶠ s in 𝓝[≠] t, Q s) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (∀ d, |d| ≤ 2 * ρ → P (t + d)) ∧ ∀ d, |d| = ρ → Q (t + d) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hP.and (eventually_nhdsWithin_iff.1 hQ))
  filter_upwards [(eventually_lt_nhds (half_pos hε)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ρ hρ (hρ₀ : 0 < ρ)
  have hd : ∀ d, |d| ≤ 2 * ρ → dist (t + d) t < ε := fun d hd => by
    rw [Real.dist_eq, add_sub_cancel_left]
    linarith
  refine ⟨fun d hd' => (hball (hd d hd')).1, fun d hd' => (hball (hd d (by linarith))).2 ?_⟩
  intro h
  rw [show d = 0 by simpa using h, abs_zero] at hd'
  linarith

variable {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {a b e c r s₀ s₁ τ : ℝ} {q : ℝ × ℝ}

namespace IsPassage

variable (hP : F.IsPassage θ d e c q r s₀ s₁ τ)

include hP

/-- In a passage a drawn second or third move with the top sliding makes a slide stretch. -/
theorem isSlideStretch (h : F.IsBend π θ d) (hr : 0 < r) (hqR : |q.1| + r < F.radius)
    (hout : ∀ i, ∃ t, r < |L.curve i t 0 - q.1|) {u v : ℝ} (hu : s₀ ≤ u) (hv : v ≤ s₁)
    (huv : u ≤ v) (σ : Bool) {D D' : LinkDiagram}
    (V : D.Drawing ((cond σ h.neg.stage h.stage) u))
    (V' : D'.Drawing ((cond σ h.neg.stage h.stage) v))
    (hm : (∃ m, m.IsDrawnOver V V' (openRoundDisc q r) ∧ F.SlidesTop a b V V' m) ∨
      ∃ m, m.IsDrawnOver V' V (openRoundDisc q r) ∧ F.SlidesTop a b V' V m) :
    F.IsSlideStretch a b h u v := by
  have hI : ∀ s ∈ Icc u v, s ∈ Icc s₀ s₁ := fun s hs => ⟨hu.trans hs.1, hs.2.trans hv⟩
  have hmem := fun s (hs : s ∈ Icc u v) => hP.eq_or_mem (σ := θ) (fun _ => .inl rfl)
    (fun s hs => (hP.angle s hs).trans (hP.angle τ hP.mem_Icc).symm) hr.le hqR (hI s hs)
  refine ⟨σ, fun s hs => hP.angle s (hI s hs), q, r, hr, fun s hs i t => ?_, fun i => ?_,
    D, D', V, V', fun p hp => ?_, hm⟩
  · rcases hmem s hs i t with e | ⟨e₁, e₂⟩ <;>
      rcases hmem u (left_mem_Icc.2 huv) i t with e' | ⟨e₁', e₂'⟩
    · exact .inl (e.trans e'.symm)
    · refine .inr ⟨?_, e₁'⟩
      show (F.bentCurve (θ s) (d s) i t 0, F.bentCurve (θ s) (d s) i t 1) ∈ _
      rw [e]
      exact e₂'
    · refine .inr ⟨e₁, ?_⟩
      show (F.bentCurve (θ u) (d u) i t 0, F.bentCurve (θ u) (d u) i t 1) ∈ _
      rw [e']
      exact e₂
    · exact .inr ⟨e₁, e₁'⟩
  · obtain ⟨t, ht⟩ := hout i
    refine ⟨t, fun hin => ?_⟩
    have hx := abs_sub_le_of_mem_roundDisc hr.le (closure_openRoundDisc_subset q r hin)
    change |F.bentCurve (θ u) (d u) i t 0 - q.1| ≤ r at hx
    erw [bentCurve_apply_zero] at hx
    linarith
  · linarith [abs_sub_le_of_mem_openRoundDisc hr.le hp, abs_sub_abs_le_abs_sub p.1 q.1]

omit hP in
/-- A crossing over a small disc that is not a crossing of the top is a double point of the
rest. -/
theorem isTopCrossing_or_double (hT : F.IsTurnPair a b) (hr : 0 ≤ r)
    (hqR : |q.1| + r < F.radius) {β : ℝ} {σ : ℝ → ℝ} (h : F.IsBend β σ d) {s : ℝ}
    {D : LinkDiagram} (V : D.Drawing (h.stage s)) {k : Fin D.numCrossings}
    (hk : V.crossingPoint k ∈ openRoundDisc q r) :
    F.IsTopCrossing a b V k ∨ ∃ p p' : Fin L.numComponents × ℝ, ¬SameParam p p' ∧
      ¬F.OnArc p.1 p.2 ∧ ¬F.OnArc p'.1 p'.2 ∧ L.shadow p.1 p.2 = L.shadow p'.1 p'.2 ∧
        L.shadow p.1 p.2 ∈ openRoundDisc q r := by
  have hx : ∀ β', |L.curve (V.strand (k, β')).1 (V.strand (k, β')).2 0| ≤ F.radius := fun β' => by
    have hin : (h.stage s).shadow (V.strand (k, β')).1 (V.strand (k, β')).2 ∈
        openRoundDisc q r := by
      cases β'
      exacts [V.meets k ▸ hk, hk]
    have := abs_sub_le_of_mem_openRoundDisc hr hin
    change |F.bentCurve (σ s) (d s) (V.strand (k, β')).1 (V.strand (k, β')).2 0 - q.1| ≤ r at this
    erw [bentCurve_apply_zero] at this
    linarith [abs_sub_abs_le_abs_sub
      (L.curve (V.strand (k, β')).1 (V.strand (k, β')).2 0) q.1]
  by_cases htop : ∃ β', F.OnArc (L := L) (V.strand (k, β')).1 (V.strand (k, β')).2
  · obtain ⟨β', hβ⟩ := htop
    exact .inl ⟨β', hT.onTop_of_onArc hβ (hx β')⟩
  simp only [not_exists] at htop
  have hs : ∀ β', (h.stage s).shadow (V.strand (k, β')).1 (V.strand (k, β')).2 =
      L.shadow (V.strand (k, β')).1 (V.strand (k, β')).2 := fun β' =>
    F.shadow_bentLink_of_not_onArc (htop β')
  refine .inr ⟨V.strand (k, true), V.strand (k, false), fun hsame => ?_, htop _, htop _,
    (hs true).symm.trans ((V.meets k).trans (hs false)), hs true ▸ hk⟩
  have := V.higher k
  obtain ⟨e₁, j, hj⟩ := hsame
  rw [← e₁, hj, (h.stage s).curve_add_int] at this
  exact lt_irrefl _ this

end IsPassage

/-- A passage of a critical point that is no double point has, if its disc is small, a stretch
with a second move in which the top slides. -/
theorem IsTurnPair.eventually_exists_slide_of_tangency (hT : F.IsTurnPair a b) (hL : L.IsGeneric)
    {i : Fin L.numComponents} {t : ℝ} (ht : ¬F.OnArc i t) (hq : L.shadow i t = q)
    (hqR : |q.1| < F.radius) (hc : F.levelCoord e i t = c)
    (h₁ : deriv (F.levelCoord e i) t = 0) (h₂ : deriv (deriv (F.levelCoord e i)) t ≠ 0)
    (huniq : ∀ j t', ¬F.OnArc j t' → L.shadow j t' = q → SameParam (i, t) (j, t')) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (h : F.IsBend π θ d) (s₀ s₁ τ : ℝ),
      F.IsPassage θ d e c q r s₀ s₁ τ →
        ∃ u v, s₀ ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ s₁ ∧ F.IsSlideStretch a b h u v := by
  obtain ⟨w, hw, hwx⟩ := hT.exists_top hqR.le
  have hxt : |L.curve i t 0| < F.radius := by
    rw [show L.curve i t 0 = q.1 from congrArg Prod.fst hq]
    exact hqR
  -- windows on the two branches
  have hwin : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ((∀ δ, |δ| ≤ 2 * ρ → F.OnArc F.component (w + δ)) ∧
        ∀ δ, |δ| = ρ → L.curve F.component (w + δ) 0 ≠ q.1) ∧
      (∀ δ, |δ| ≤ 2 * ρ → ¬F.OnArc i (t + δ)) ∧ ∀ δ, |δ| = ρ → L.shadow i (t + δ) ≠ q :=
    (exists_window (F.eventually_onArc hw)
        (((F.contDiff_axisCoord.differentiable (by simp) w).hasDerivAt).eventually_ne
          (straight_of_onArc hw (hwx ▸ hqR.le)).2)).and
      (exists_window (eventually_not_onArc ht hxt)
        ((((L.contDiff_shadow_infty i).differentiable (by simp) t).hasDerivAt).eventually_ne
          (hL.immersed i t)))
  obtain ⟨ρ, ⟨⟨⟨hwarc, hwne⟩, htarc, htne⟩, hρ4⟩, hρ⟩ := ((hwin.and
    ((eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num)).filter_mono
      nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  replace hρ : (0 : ℝ) < ρ := hρ
  choose o ho using fun i => exists_apply_zero_ne hL i q.1
  have hsmall : ∀ {x : ℝ}, 0 < x → ∀ᶠ r in 𝓝[>] (0 : ℝ), r < x := fun hx =>
    (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_notMem_roundDisc_double hL q, hsmall (sub_pos.2 hqR),
    eventually_all.2 fun i => hsmall (abs_pos.2 (sub_ne_zero.2 (ho i))),
    eventually_all.2 fun neg : Bool => hsmall (abs_pos.2 (sub_ne_zero.2
      (hwne (cond neg (-ρ) ρ) (by cases neg <;> simp [abs_of_pos hρ])))),
    eventually_all.2 fun neg : Bool => eventually_notMem_roundDisc
      (htne (cond neg (-ρ) ρ) (by cases neg <;> simp [abs_of_pos hρ])),
    self_mem_nhdsWithin] with r hdbl hrR hout hwend htend (hr : 0 < r)
    θ d h s₀ s₁ τ hP
  have hqR' : |q.1| + r < F.radius := by linarith
  set G := F.bentFamily h.contDiff_angle h.contDiff_bend h.fits
  have hτ : τ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hP.nonneg.trans_lt hP.mem.1, hP.mem.2.trans_le hP.le_one⟩
  have hstage : ∀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1), G.link hs = h.stage s := fun hs =>
    F.link_bentFamily _ _ _ hs
  have hev := hP.clearAway.isTangencyAt (hθ := h.contDiff_angle) (hd := h.contDiff_bend)
    (hf := h.fits) hT hL hP.eventually_cos_eq_zero hqR hP.line hP.speed hw hwx ht hq hc h₁ h₂ huniq
  have hat : G.plane F.component (τ, w) = q :=
    shadow_top_eq (hd := h.contDiff_bend) (hf := h.fits) (hP.cos_eq_zero hP.mem_Icc) hqR hP.line
      hq hc hw hwx
  have hcl : ∀ y, y ∈ closure (openRoundDisc q r) → y ∈ roundDisc q r :=
    closure_openRoundDisc_subset q r
  obtain ⟨s, s', hs, hs', D, D', V, V', hsδ, hsτ, hτs', hs'δ, hm⟩ :=
    hev.exists_isDrawnOver hτ (U := openRoundDisc q r) (isOpen_lt (by fun_prop) continuous_const)
      (show G.plane F.component (τ, w) ∈ _ by
        rw [hat]
        show (q.1 - q.1) ^ 2 + (q.2 - q.2) ^ 2 < r ^ 2
        simpa using pow_pos hr 2)
      (fun p p' hm hne hin => hP.notMem_roundDisc (σ := θ) hT (fun _ => .inl rfl)
        (hd := h.contDiff_apply τ) (hf := h.fits τ) hr.le hqR' hdbl hm.2 hm.1
        (fun e => hne (e.trans hat.symm)) (hcl _ hin))
      ⟨ρ, hρ, hρ4, fun δ hδ => not_sameParam_of_onArc (p := (F.component, w + δ)) (r := (i, t))
          (hwarc δ hδ) ht,
        fun k δ hδ hin => by
          obtain ⟨neg, rfl⟩ : ∃ neg : Bool, δ = cond neg (-ρ) ρ := by
            rcases (abs_eq hρ.le).1 hδ with e | e
            exacts [⟨false, e⟩, ⟨true, e⟩]
          cases k
          · refine htend neg ?_
            rw [← F.shadow_bentLink_of_not_onArc (hd := h.contDiff_apply τ) (hf := h.fits τ)
              (htarc _ (by cases neg <;> simp [abs_of_pos hρ] <;> linarith))]
            exact hcl _ hin
          · have := abs_sub_le_of_mem_roundDisc hr.le (hcl _ hin)
            change |F.bentCurve (θ τ) (d τ) F.component (w + cond neg (-ρ) ρ) 0 - q.1| ≤ r at this
            rw [bentCurve_apply_zero] at this
            linarith [hwend neg]⟩
      (fun j => ⟨o j, fun hin => by
        have := abs_sub_le_of_mem_roundDisc hr.le (hcl _ hin)
        change |F.bentCurve (θ τ) (d τ) j (o j) 0 - q.1| ≤ r at this
        erw [bentCurve_apply_zero] at this
        linarith [hout j]⟩)
      (by
        filter_upwards [Icc_mem_nhds hP.mem.1 hP.mem.2] with s hs hs'
        rw [hstage, hstage]
        exact hP.image_diff_eq (fun _ => .inl rfl)
          (fun s hs => (hP.angle s hs).trans (hP.angle τ hP.mem_Icc).symm) h hr.le hqR' hs)
      (min (τ - s₀) (s₁ - τ)) (lt_min (sub_pos.2 hP.mem.1) (sub_pos.2 hP.mem.2))
  have hlo : s₀ ≤ s := by linarith [min_le_left (τ - s₀) (s₁ - τ)]
  have hhi : s' ≤ s₁ := by linarith [min_le_right (τ - s₀) (s₁ - τ)]
  refine ⟨s, s', hlo, hsτ, hτs', hhi, ?_⟩
  have key : ∀ {K K' : Link}, K = h.stage s → K' = h.stage s' →
      ∀ (V : D.Drawing K) (V' : D'.Drawing K'),
        ((∃ M : ReidemeisterTwoData D D',
            (ReidemeisterMove.two M).IsDrawnOver V V' (openRoundDisc q r)) ∨
          ∃ M : ReidemeisterTwoData D' D,
            (ReidemeisterMove.two M).IsDrawnOver V' V (openRoundDisc q r)) →
        F.IsSlideStretch a b h s s' := by
    rintro K K' rfl rfl V V' hm
    refine hP.isSlideStretch h hr hqR' (fun j => ⟨o j, hout j⟩) hlo hhi (hsτ.trans hτs').le false
      V V' ?_
    have htop : ∀ {E : LinkDiagram} {v : ℝ} (W : E.Drawing (h.stage v)) {k : Fin E.numCrossings},
        W.crossingPoint k ∈ openRoundDisc q r → F.IsTopCrossing a b W k := fun W k hk =>
      (IsPassage.isTopCrossing_or_double hT hr.le hqR' h W hk).resolve_right
        fun ⟨p, p', hne, hp, hp', he, hin⟩ => hne (by
          have hpq : L.shadow p.1 p.2 = q := by
            by_contra hpq
            exact hdbl p p' hne he hpq (hcl _ (subset_closure hin))
          exact (huniq _ _ hp hpq).symm.trans (huniq _ _ hp' (he.symm.trans hpq)))
    rcases hm with ⟨M, hM⟩ | ⟨M, hM⟩
    · exact .inl ⟨_, hM, htop V' (hM.1.2.2.1 _ (by simp)), htop V' (hM.1.2.2.1 _ (by simp))⟩
    · exact .inr ⟨_, hM, htop V (hM.1.2.2.1 _ (by simp)), htop V (hM.1.2.2.1 _ (by simp))⟩
  exact key (hstage hs) (hstage hs') V V' hm

end Link.FarArc

end Canon

end
