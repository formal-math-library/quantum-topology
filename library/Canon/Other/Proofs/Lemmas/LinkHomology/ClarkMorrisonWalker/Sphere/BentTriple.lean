import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentTangency
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.TripleMove

/-!
# The top passing a double point of the rest

Over every small disc such a passage has a stretch with a third move in which the top slides: with
the sign of the angle chosen so that the top is the sliding strand, the kept corner is the double
point of the rest.

## Main results

* `Link.FarArc.IsTurnPair.eventually_exists_slide_of_double`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real
open Real (sin cos)

namespace Canon

open LinkHomology

namespace Link.FarArc

variable {L : Link} {F : L.FarArc} {a b e c : ℝ} {q : ℝ × ℝ}

open CurveFamily (IsNearParam)

theorem exists_passage_windows (hT : F.IsTurnPair a b) (hL : L.IsGeneric) {w : ℝ}
    (hw : F.OnArc F.component w) (hwx : L.curve F.component w 0 = q.1) (hqR : |q.1| < F.radius)
    {v v' : Fin L.numComponents × ℝ} (hv : ¬F.OnArc v.1 v.2) (hv' : ¬F.OnArc v'.1 v'.2)
    (hvq : L.shadow v.1 v.2 = q) (hv'q : L.shadow v'.1 v'.2 = q) (hne : ¬SameParam v v') :
    ∃ ρ > 0, ρ ≤ 1 / 4 ∧
      ((∀ δ, |δ| ≤ ρ → F.OnTop a b F.component (w + δ)) ∧
        ∀ δ, |δ| = ρ → L.curve F.component (w + δ) 0 ≠ q.1) ∧
      (∀ p ∈ [v, v'], (∀ δ, |δ| ≤ ρ → ¬F.OnArc p.1 (p.2 + δ)) ∧
        ∀ δ, |δ| = ρ → L.shadow p.1 (p.2 + δ) ≠ q) ∧
      ∀ u u', |u - v.2| ≤ ρ → |u' - v'.2| ≤ ρ → ¬SameParam (v.1, u) (v'.1, u') := by
  have top : ∀ᶠ s in 𝓝 w, F.OnTop a b F.component s := by
    filter_upwards [F.eventually_onArc hw,
      F.contDiff_axisCoord.continuous.abs.continuousAt.eventually
        (eventually_lt_nhds (hwx ▸ hqR))] with s hs hsR using hT.onTop_of_onArc hs hsR.le
  have rest : ∀ p ∈ [v, v'], ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (∀ δ, |δ| ≤ 2 * ρ → ¬F.OnArc p.1 (p.2 + δ)) ∧
        ∀ δ, |δ| = ρ → L.shadow p.1 (p.2 + δ) ≠ q := fun p hp => by
    obtain ⟨hpa, hpq⟩ : ¬F.OnArc p.1 p.2 ∧ L.shadow p.1 p.2 = q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [⟨hv, hvq⟩, ⟨hv', hv'q⟩]
    refine exists_window (eventually_not_onArc hpa ?_)
      ((((L.contDiff_shadow_infty p.1).differentiable (by simp) _).hasDerivAt).eventually_ne
        (hL.immersed p.1 p.2))
    rw [show L.curve p.1 p.2 0 = q.1 from congrArg Prod.fst hpq]
    exact hqR
  obtain ⟨ρ₀, hρ₀, hsep⟩ := exists_pos_forall_not_sameParam hne
  have htopw := exists_window top (((F.contDiff_axisCoord.differentiable (by simp) w).hasDerivAt
    ).eventually_ne (c := q.1) (straight_of_onArc hw (hwx ▸ hqR.le)).2)
  have hle : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ min (1 / 4) ρ₀ :=
    (eventually_le_nhds (lt_min (by norm_num) hρ₀)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, ⟨⟨htop, htop'⟩, hr₁, hr₂, hρle⟩, hρ⟩ := ((htopw.and ((rest v (by simp)).and
    ((rest v' (by simp)).and hle))).and self_mem_nhdsWithin).exists
  replace hρ : (0 : ℝ) < ρ := hρ
  refine ⟨ρ, hρ, hρle.trans (min_le_left _ _),
    ⟨fun δ hδ => htop δ (by linarith), htop'⟩, fun p hp => ?_,
    fun u u' hu hu' => hsep u u' (hu.trans (hρle.trans (min_le_right _ _)))
      (hu'.trans (hρle.trans (min_le_right _ _)))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  exacts [⟨fun δ hδ => hr₁.1 δ (by linarith), hr₁.2⟩, ⟨fun δ hδ => hr₂.1 δ (by linarith), hr₂.2⟩]

/-- A passage of a double point of the rest has, if its disc is small, a stretch with a third
move in which the top slides. -/
theorem IsTurnPair.eventually_exists_slide_of_double (hT : F.IsTurnPair a b) (hL : L.IsGeneric)
    {v v' : Fin L.numComponents × ℝ} (hv : ¬F.OnArc v.1 v.2) (hv' : ¬F.OnArc v'.1 v'.2)
    (hvq : L.shadow v.1 v.2 = q) (hv'q : L.shadow v'.1 v'.2 = q)
    (hlt : L.curve v'.1 v'.2 2 < L.curve v.1 v.2 2) (hqR : |q.1| < F.radius)
    (hc : F.levelCoord e v.1 v.2 = c) (hv₁ : deriv (F.levelCoord e v.1) v.2 ≠ 0)
    (hv'₁ : deriv (F.levelCoord e v'.1) v'.2 ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (h : F.IsBend π θ d) (s₀ s₁ τ : ℝ),
      F.IsPassage θ d e c q r s₀ s₁ τ →
        ∃ u u', s₀ ≤ u ∧ u < τ ∧ τ < u' ∧ u' ≤ s₁ ∧ F.IsSlideStretch a b h u u' := by
  obtain ⟨w, hw, hwx⟩ := hT.exists_top hqR.le
  have hne : ¬SameParam v v' := fun hs => by
    obtain ⟨e₁, k, hk⟩ := hs
    rw [← e₁, hk, L.curve_add_int] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨ρ, hρ, hρ4, ⟨htop, htop'⟩, hrest, hsep⟩ :=
    exists_passage_windows hT hL hw hwx hqR hv hv' hvq hv'q hne
  choose o ho using fun i => exists_apply_zero_ne hL i q.1
  have hsmall : ∀ {x : ℝ}, 0 < x → ∀ᶠ r in 𝓝[>] (0 : ℝ), r < x := fun hx =>
    (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds
  have habs : ∀ neg : Bool, |cond neg (-ρ) ρ| = ρ := fun neg => by
    cases neg <;> simp [abs_of_pos hρ]
  filter_upwards [eventually_notMem_roundDisc_double hL q, hsmall (sub_pos.2 hqR),
    eventually_all.2 fun i => hsmall (abs_pos.2 (sub_ne_zero.2 (ho i))),
    eventually_all.2 fun neg : Bool => hsmall (abs_pos.2 (sub_ne_zero.2 (htop' _ (habs neg)))),
    eventually_all.2 fun neg : Bool => eventually_notMem_roundDisc
      ((hrest v (by simp)).2 _ (habs neg)),
    eventually_all.2 fun neg : Bool => eventually_notMem_roundDisc
      ((hrest v' (by simp)).2 _ (habs neg)),
    self_mem_nhdsWithin] with r hdbl hrR hout hwend hvend hv'end (hr : 0 < r) θ d h s₀ s₁ τ hP
  have hqR' : |q.1| + r < F.radius := by linarith
  have hτ : τ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hP.nonneg.trans_lt hP.mem.1, hP.mem.2.trans_le hP.le_one⟩
  have hδ : 0 < min (τ - s₀) (s₁ - τ) := lt_min (sub_pos.2 hP.mem.1) (sub_pos.2 hP.mem.2)
  have hsin : sin (θ τ) = 1 := by rw [hP.angle τ hP.mem_Icc, Real.sin_pi_div_two]
  set z : Fin L.numComponents × ℝ := (F.component, w)
  have hzv : ¬SameParam z v := not_sameParam_of_onArc hw hv
  have hzv' : ¬SameParam z v' := not_sameParam_of_onArc hw hv'
  -- the kept corner is the rest
  have nearTop : ∀ {β : ℝ} {σ : ℝ → ℝ} {hb : F.IsBend β σ d} {s : ℝ} {hs : s ∈ Icc (0 : ℝ) 1}
      {D : LinkDiagram}
      {V : D.Drawing ((F.bentFamily hb.contDiff_angle hb.contDiff_bend hb.fits).link hs)}
      {k : Fin D.numCrossings} {β' : Bool},
      IsNearParam ρ (V.strand (k, β')) z → F.IsTopCrossing a b V k := by
    rintro β σ hb s hs D V k β' ⟨u, hu, hi, j, hj⟩
    obtain ⟨-, m, hm⟩ := htop (u - w) hu
    refine ⟨β', congrArg Fin.val hi, j + m, ?_⟩
    change u = _ at hj
    rw [show w + (u - w) = u by ring, hj] at hm
    rwa [Int.cast_add, ← add_assoc]
  have nearRest : ∀ {β : ℝ} {σ : ℝ → ℝ} {hb : F.IsBend β σ d} {s : ℝ} {hs : s ∈ Icc (0 : ℝ) 1}
      {D : LinkDiagram}
      {V : D.Drawing ((F.bentFamily hb.contDiff_angle hb.contDiff_bend hb.fits).link hs)}
      {k : Fin D.numCrossings},
      IsNearParam ρ (V.strand (k, true)) v → IsNearParam ρ (V.strand (k, false)) v' →
      ¬F.IsTopCrossing a b V k := by
    rintro β σ hb s hs D V k ⟨u, hu, hi, j, hj⟩ ⟨u', hu', hi', j', hj'⟩ ⟨β', hk⟩
    have key : ∀ {p : Fin L.numComponents × ℝ} {x : Fin L.numComponents × ℝ} {u : ℝ}
        {j : ℤ}, p ∈ [v, v'] → (x.1 : ℕ) = p.1 → u = x.2 + j → |u - p.2| ≤ ρ →
        ¬F.OnTop a b x.1 x.2 := by
      intro p x u j hp hi hj hu hk
      obtain ⟨hc', m, hm⟩ := hk
      refine (hrest p hp).1 (u - p.2) hu ⟨Fin.ext (hi.symm.trans hc'), m - j, ?_⟩
      rw [add_sub_cancel, hj,
        show x.2 + (j : ℝ) + ((m - j : ℤ) : ℝ) = x.2 + m by push_cast; ring]
      exact ⟨hT.first_lt.trans hm.1, hm.2.trans hT.lt_last⟩
    cases β'
    exacts [key (p := v') (by simp) (congrArg Fin.val hi') hj' hu' hk,
      key (p := v) (by simp) (congrArg Fin.val hi) hj hu hk]
  -- for both signs of the angle the hypotheses of the move hold
  have move : ∀ (σ : ℝ → ℝ) (β : ℝ) (hb : F.IsBend β σ d), (∀ s, σ s = θ s ∨ σ s = -θ s) →
      (∀ s ∈ Icc s₀ s₁, σ s = σ τ) → ∀ x y z' : Fin L.numComponents × ℝ,
      (F.bentFamily hb.contDiff_angle hb.contDiff_bend hb.fits).IsTripleAt τ x y z' →
      (∀ p ∈ [x, y, z'], p ∈ [z, v, v']) →
      (F.bentLink (σ τ) (d τ) (hb.contDiff_apply τ) (hb.fits τ)).shadow x.1 x.2 = q →
      (x = z ∧ y = v ∧ z' = v' ∧
          (F.bentFamily hb.contDiff_angle hb.contDiff_bend hb.fits).tripleParity τ x y z' = false ∨
        x = v ∧ y = v' ∧ z' = z ∧
          (F.bentFamily hb.contDiff_angle hb.contDiff_bend hb.fits).tripleParity τ x y z' = true) →
      ∃ (s s' : ℝ) (D D' : LinkDiagram) (V : D.Drawing (hb.stage s))
        (V' : D'.Drawing (hb.stage s')), s₀ ≤ s ∧ s < τ ∧ τ < s' ∧ s' ≤ s₁ ∧
        ∃ m, m.IsDrawnOver V V' (openRoundDisc q r) ∧ F.SlidesTop a b V V' m := by
    intro σ β hb hσ hσc x y z' hev hperm hx hcase
    set G := F.bentFamily hb.contDiff_angle hb.contDiff_bend hb.fits
    have hat : G.plane x.1 (τ, x.2) = q := hx
    have hstage : ∀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1), G.link hs = hb.stage s := fun hs =>
      F.link_bentFamily _ _ _ hs
    have hends : ∀ p ∈ [z, v, v'], ∀ neg : Bool,
        G.plane p.1 (τ, p.2 + cond neg (-ρ) ρ) ∉ roundDisc q r := by
      intro p hp neg hin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp <;> subst p
      · have := abs_sub_le_of_mem_roundDisc hr.le hin
        change |F.bentCurve (σ τ) (d τ) F.component (w + cond neg (-ρ) ρ) 0 - q.1| ≤ r at this
        rw [bentCurve_apply_zero] at this
        linarith [hwend neg]
      · refine hvend neg ?_
        rw [← F.shadow_bentLink_of_not_onArc (hd := hb.contDiff_apply τ) (hf := hb.fits τ)
          ((hrest v (by simp)).1 _ (habs neg).le)]
        exact hin
      · refine hv'end neg ?_
        rw [← F.shadow_bentLink_of_not_onArc (hd := hb.contDiff_apply τ) (hf := hb.fits τ)
          ((hrest v' (by simp)).1 _ (habs neg).le)]
        exact hin
    have hsep' : ∀ p ∈ [z, v, v'], ∀ p' ∈ [z, v, v'], ¬SameParam p p' →
        ∀ u u', |u - p.2| ≤ ρ → |u' - p'.2| ≤ ρ → ¬SameParam (p.1, u) (p'.1, u') := by
      have mixed : ∀ p ∈ [v, v'], ∀ u u', |u - w| ≤ ρ → |u' - p.2| ≤ ρ →
          ¬SameParam (F.component, u) (p.1, u') := fun p hp u u' hu hu' =>
        not_sameParam_of_onArc (p := (F.component, u)) (r := (p.1, u'))
          (by simpa using hT.onArc_of_onTop (htop (u - w) hu))
          (by simpa using (hrest p hp).1 (u' - p.2) hu')
      intro p hp p' hp' hne' u u' hu hu'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hp'
      rcases hp with hp | hp | hp <;> subst p <;> rcases hp' with hp' | hp' | hp' <;> subst p' 
      · exact absurd ⟨rfl, 0, by simp⟩ hne'
      · exact mixed v (by simp) u u' hu hu'
      · exact mixed v' (by simp) u u' hu hu'
      · exact fun hs => mixed v (by simp) u' u hu' hu hs.symm
      · exact absurd ⟨rfl, 0, by simp⟩ hne'
      · exact hsep u u' hu hu'
      · exact fun hs => mixed v' (by simp) u' u hu' hu hs.symm
      · exact fun hs => hsep u' u hu' hu hs.symm
      · exact absurd ⟨rfl, 0, by simp⟩ hne'
    obtain ⟨s, s', hs, hs', D, D', V, V', hsδ, hsτ, hτs', hs'δ, hm⟩ :=
      hev.exists_three hτ hr
        (fun p p' hm hne hin => by
          rw [hat] at hin hne
          exact hP.notMem_roundDisc (σ := σ) hT hσ (hd := hb.contDiff_apply τ) (hf := hb.fits τ)
            hr.le hqR' hdbl hm.2 hm.1 hne hin)
        (fun j => ⟨o j, fun hin => by
          rw [hat] at hin
          have := abs_sub_le_of_mem_openRoundDisc hr.le hin
          change |F.bentCurve (σ τ) (d τ) j (o j) 0 - q.1| ≤ r at this
          erw [bentCurve_apply_zero] at this
          linarith [hout j]⟩)
        hρ hρ4
        (fun p hp => by
          rw [hat, sub_eq_add_neg]
          exact ⟨hends p (hperm p hp) true, hends p (hperm p hp) false⟩)
        (fun p hp p' hp' => hsep' p (hperm p hp) p' (hperm p' hp'))
        (by
          filter_upwards [Icc_mem_nhds hP.mem.1 hP.mem.2] with s hs hs'
          rw [hat, hstage, hstage]
          exact hP.image_diff_eq hσ hσc hb hr.le hqR' hs)
        hδ
    rw [hat] at hm
    have hm' : ∃ m : ReidemeisterMove D D', m.IsDrawnOver V V' (openRoundDisc q r) ∧
        F.SlidesTop a b V V' m := by
      rcases hm with ⟨e₁, M, hM, hA, hB, hC⟩ | ⟨e₁, M, hM, hA, hB, hC⟩ <;>
        rcases hcase with ⟨hx', hy', hz', e₂⟩ | ⟨hx', hy', hz', e₂⟩
      · subst x y z'
        exact ⟨_, hM, nearTop (hb := hb) hA.1, nearTop (hb := hb) hB.1,
          nearRest (hb := hb) hC.1 hC.2⟩
      · exact absurd (e₁.symm.trans e₂) Bool.false_ne_true
      · exact absurd (e₂.symm.trans e₁) Bool.false_ne_true
      · subst x y z'
        exact ⟨_, hM, nearTop (hb := hb) hA.2, nearTop (hb := hb) hB.2,
          nearRest (hb := hb) hC.1 hC.2⟩
    refine ⟨s, s', D, D', ?_⟩
    rw [← hstage hs, ← hstage hs']
    exact ⟨V, V', by linarith [min_le_left (τ - s₀) (s₁ - τ)], hsτ, hτs',
      by linarith [min_le_right (τ - s₀) (s₁ - τ)], hm'⟩
  have hperm : ∀ p ∈ [v, v', z], p ∈ [z, v, v'] := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    tauto
  set par := (F.bentFamily h.contDiff_angle h.contDiff_bend h.fits).tripleParity τ z v v' with hpar
  cases hp : par
  · obtain ⟨s, s', D, D', V, V', hlo, hsτ, hτs', hhi, hm⟩ := move θ π h (fun _ => .inl rfl)
      (fun s hs => (hP.angle s hs).trans (hP.angle τ hP.mem_Icc).symm) z v v'
      ((hP.clearAway.isTripleAt hT hL hP.eventually_cos_eq_zero hqR hP.line hP.speed hw hwx hv hv'
        hvq hv'q hc hlt hv₁ hv'₁).1 hsin) (fun _ hp => hp)
      (shadow_top_eq (hd := h.contDiff_bend) (hf := h.fits) (hP.cos_eq_zero hP.mem_Icc) hqR hP.line
        hvq hc hw hwx) (.inl ⟨rfl, rfl, rfl, hpar ▸ hp⟩)
    exact ⟨s, s', hlo, hsτ, hτs', hhi, hP.isSlideStretch h hr hqR' (fun j => ⟨o j, hout j⟩) hlo hhi
      (hsτ.trans hτs').le false V V' (.inl hm)⟩
  · have hcr : ∀ p p' : Fin L.numComponents × ℝ,
        (F.bentFamily h.neg.contDiff_angle h.neg.contDiff_bend h.neg.fits).cross τ p p' =
          (F.bentFamily h.contDiff_angle h.contDiff_bend h.fits).cross τ p p' := fun p p' => by
      simp only [CurveFamily.cross]
      rw [F.bentFamily_neg_plane h.contDiff_angle h.contDiff_bend h.fits h.neg.fits]
    have hneg : sin ((-θ) τ) = -1 := by simp [hsin]
    have hpar' : (F.bentFamily h.neg.contDiff_angle h.neg.contDiff_bend h.neg.fits).tripleParity τ
        v v' z = true := by
      have hG : (F.bentFamily h.contDiff_angle h.contDiff_bend h.fits).IsTripleAt τ z v v' :=
        (hP.clearAway.isTripleAt hT hL hP.eventually_cos_eq_zero hqR hP.line hP.speed hw hwx hv hv'
          hvq hv'q hc hlt hv₁ hv'₁).1 hsin
      unfold CurveFamily.tripleParity
      have sw : ∀ p p' : Fin L.numComponents × ℝ,
          (F.bentFamily h.contDiff_angle h.contDiff_bend h.fits).cross τ p p' =
            -(F.bentFamily h.contDiff_angle h.contDiff_bend h.fits).cross τ p' p := fun p p' =>
        CurveFamily.cross_swap (F := F.bentFamily h.contDiff_angle h.contDiff_bend h.fits) τ p' p
      erw [hcr v v', hcr v z, hcr v' z, sw v z, sw v' z]
      rw [hpar] at hp
      unfold CurveFamily.tripleParity at hp
      have flip : ∀ {x : ℝ}, x ≠ 0 → decide (0 < -x) = !decide (0 < x) := fun hx => by
        rcases hx.lt_or_gt with h | h <;> simp [h, h.le]
      rw [flip (hG.cross_ne _ _ hG.isMeeting_top_middle),
        flip (hG.cross_ne _ _ hG.isMeeting_top_bottom)]
      have hbool : ∀ x y t : Bool, ((x == y) == t) = true → ((t == !x) == !y) = true := by decide
      exact hbool _ _ _ hp
    obtain ⟨s, s', D, D', V, V', hlo, hsτ, hτs', hhi, hm⟩ := move (-θ) (-π) h.neg
      (fun _ => .inr rfl) (fun s hs => by simp [hP.angle s hs, hP.angle τ hP.mem_Icc]) v v' z
      (((show F.IsClearAway (fun x => cos ((-θ) τ) + d τ x) q by
          simpa using hP.clearAway).isTripleAt hT hL
        (hP.eventually_cos_eq_zero.mono fun s hs => by simpa using hs) hqR hP.line hP.speed hw hwx
        hv hv' hvq hv'q hc hlt hv₁ hv'₁).2 hneg) hperm
      ((F.shadow_bentLink_of_not_onArc hv).trans hvq) (.inr ⟨rfl, rfl, rfl, hpar'⟩)
    exact ⟨s, s', hlo, hsτ, hτs', hhi, hP.isSlideStretch h hr hqR' (fun j => ⟨o j, hout j⟩) hlo hhi
      (hsτ.trans hτs').le true V V' (.inl hm)⟩

end Link.FarArc

end Canon

end
