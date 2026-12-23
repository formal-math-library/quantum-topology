/-
The slab of the level of a cusp: a cusp of the projection is passed with one extra mark.
-/
import Canon.Lemmas.Tangle.BandEvent
import Canon.Lemmas.Tangle.BoardNumber
import Canon.Lemmas.Tangle.CuspBand
import Canon.Lemmas.Tangle.CuspJump
import Canon.Lemmas.Tangle.EventCuspWord
import Canon.Lemmas.Tangle.MarkMove
import Canon.Lemmas.Tangle.Ribbon.CuspRelations

/-!
# The slab of the level of a cusp

A family of tangle diagrams passes a cusp of its projection at the time `e`. Near `e` the small
windows round the cusp read a cap (or a cup) or the same with crossed legs
(`TangleB.IsCuspEvent.exists_isWordPairAt`), and the blackboard number of the component of the
cusp jumps by the sign of the crossing (`TangleB.IsCuspEvent.exists_boardNumber_eq`). The two
words do not give the same morphism of the ribbon category: they differ by a curl of the left
leg. So the slab of the level of the cusp keeps its morphism only when the members without the
crossing get one more mark on the left leg, whose curls make up for the crossing.

* `TangleB.IsCuspEvent.exists_isBandStable`: thin slabs round the level of a cusp keep their
  morphism when the members with the smaller crossing count get one more mark.
-/

open Set Filter CategoryTheory Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-! ### The relations of the cusp between passive strands -/

/-- A cap with one curl on its left leg and a cap with crossed legs, between the passive
strands `L` and `R`, give the same morphism. -/
private theorem ofWord_twist_cap_eq (p s : Bool) (L R : List Bool) {l l' : List Bool}
    (h₁ : IsPath l (twistSlabs (if p then -1 else 1) (!s) L (s :: R) ++
      (turnWord true s).map (Slab.addLeft L ∘ Slab.addRight R)) l')
    (h₂ : IsPath l ([] ++ (curlWord true p s).map (Slab.addLeft L ∘ Slab.addRight R)) l') :
    RibbonCat.ofWord _ h₁ = RibbonCat.ofWord _ h₂ := by
  have e₁ : twistSlabs (if p then -1 else 1) (!s) L (s :: R) ++
      (turnWord true s).map (Slab.addLeft L ∘ Slab.addRight R) =
      [] ++ ((twistSlabs (if p then -1 else 1) (!s) [] [s] ++
        ([⟨[], .cap s, []⟩] : List (Slab RibbonCat.sig))).map
        (Slab.addLeft L ∘ Slab.addRight R) ++ []) := by
    rw [List.map_append, RibbonCat.twistSlabs_map]
    simp [turnWord]
  have e₂ : [] ++ (curlWord true p s).map (Slab.addLeft L ∘ Slab.addRight R) =
      [] ++ ((curlWord true p s).map (Slab.addLeft L ∘ Slab.addRight R) ++ []) := by simp
  calc RibbonCat.ofWord _ h₁ = RibbonCat.ofWord _ (e₁ ▸ h₁) := RibbonCat.ofWord_congr e₁ _ _
    _ = RibbonCat.ofWord _ (e₂ ▸ h₂) := RibbonCat.ofWord_eq_of_window _ _
        fun _ _ h h' => (RibbonCat.ofWord_cross_cap_self p s h' h).symm
    _ = RibbonCat.ofWord _ h₂ := (RibbonCat.ofWord_congr e₂ _ _).symm

/-- A cup with one curl on its left leg and a cup with crossed legs, between the passive
strands `L` and `R`, give the same morphism. -/
private theorem ofWord_cup_twist_eq (p s : Bool) (L R : List Bool) {l l' : List Bool}
    (h₁ : IsPath l ((turnWord false s).map (Slab.addLeft L ∘ Slab.addRight R) ++
      twistSlabs (if p then -1 else 1) s L ((!s) :: R)) l')
    (h₂ : IsPath l ((curlWord false p s).map (Slab.addLeft L ∘ Slab.addRight R) ++ []) l') :
    RibbonCat.ofWord _ h₁ = RibbonCat.ofWord _ h₂ := by
  have e₁ : (turnWord false s).map (Slab.addLeft L ∘ Slab.addRight R) ++
      twistSlabs (if p then -1 else 1) s L ((!s) :: R) =
      [] ++ ((([⟨[], .cup s, []⟩] : List (Slab RibbonCat.sig)) ++
        twistSlabs (if p then -1 else 1) s [] [!s]).map
        (Slab.addLeft L ∘ Slab.addRight R) ++ []) := by
    rw [List.map_append, RibbonCat.twistSlabs_map]
    simp [turnWord]
  have e₂ : (curlWord false p s).map (Slab.addLeft L ∘ Slab.addRight R) ++ [] =
      [] ++ ((curlWord false p s).map (Slab.addLeft L ∘ Slab.addRight R) ++ []) := by simp
  calc RibbonCat.ofWord _ h₁ = RibbonCat.ofWord _ (e₁ ▸ h₁) := RibbonCat.ofWord_congr e₁ _ _
    _ = RibbonCat.ofWord _ (e₂ ▸ h₂) := RibbonCat.ofWord_eq_of_window _ _
        fun _ _ h h' => (RibbonCat.ofWord_cup_cross_self p s h' h).symm
    _ = RibbonCat.ofWord _ h₂ := (RibbonCat.ofWord_congr e₂ _ _).symm

/-! ### A slab with one mark -/

/-- A slab of strands with one mark. Let all levels of a slab be regular at the time `e`, let
no mark of `M` have its height in the slab, and let a further mark lie at a level inside the
slab, where it reads the slabs `ws`. Then at all times near `e` the slab reads `ws` with the
further mark and the empty word without it, and the further mark stays inside the slab. -/
private theorem IsMarkAt.eventually_isWordIn_both {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e a' b' z₁ : ℝ} {M : List (Mark a c)} {m : Mark a c} {ws : List (Slab RibbonCat.sig)}
    (hm : (G e).IsMarkAt 0 (G e).width z₁ m ws) (ha : 0 ≤ a') (hz₁ : a' < z₁ ∧ z₁ < b')
    (hb : b' ≤ (G e).height)
    (hreg : ∀ z ∈ Icc a' b', ∃ l, (G e).IsLevelWord 0 (G e).width z l)
    (hM : ∀ m' ∈ M, m'.height (G e) ∉ Icc a' b') :
    ∀ᶠ u in 𝓝 e, (G u).IsWordIn 0 (G e).width a' b' (m :: M) ws ∧
      (G u).IsWordIn 0 (G e).width a' b' M [] ∧ m.height (G u) ∈ Ioo a' b' := by
  have hab : a' ≤ b' := (hz₁.1.trans hz₁.2).le
  have hmz : m.height (G e) = z₁ := hm.2.2.1
  have h1 : (G e).IsWordIn 0 (G e).width a' b' (m :: M) ws := by
    refine isWordIn_of_isItemAt hz₁ (Or.inr ⟨m, List.mem_cons_self, hm, fun m' hm' hz' => ?_⟩)
      fun z hz hne => ⟨hreg z hz, fun m' hm' hz' => ?_⟩
    · rcases List.mem_cons.1 hm' with rfl | hm'
      · rfl
      · exact absurd (hz' ▸ ⟨hz₁.1.le, hz₁.2.le⟩ : m'.height (G e) ∈ Icc a' b') (hM m' hm')
    · rcases List.mem_cons.1 hm' with rfl | hm'
      · exact hne (hz'.symm.trans hmz)
      · exact hM m' hm' (hz' ▸ hz)
  have h2 : (G e).IsWordIn 0 (G e).width a' b' M [] :=
    isWordIn_nil fun z hz => ⟨hreg z hz, fun m' hm' hz' => hM m' hm' (hz' ▸ hz)⟩
  have h3 : ∀ᶠ u in 𝓝 e, m.height (G u) ∈ Ioo a' b' :=
    ((m.continuous_height hG).tendsto e).eventually
      (by rw [hmz]; exact Ioo_mem_nhds hz₁.1 hz₁.2)
  filter_upwards [h1.eventually hG hab ha hb, h2.eventually hG hab ha hb, h3] with u hu1 hu2 hu3
  exact ⟨hu1, hu2, hu3⟩

/-! ### The slab of the level of a cusp -/

/-- A cusp is passed with one extra mark. There are integers `b` and `σ ≠ 0` such that near the
time of the cusp the blackboard number of the component of the cusp is `b` or `b + σ`, and for
any marks away from the level of the cusp there are arbitrarily thin slabs round this level,
regular at their two levels, that keep their morphism when the members with blackboard number
`b` get one more mark of multiplicity `σ` on the component of the cusp, inside the slab. -/
theorem IsCuspEvent.exists_isBandStable {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e : ℝ} (hd : HasNondegenerateDefects G e) {κ : Fin a ⊕ Fin c}
    {t₀ : ℝ} (h : IsCuspEvent G e κ t₀)
    (hz'' : (iteratedDeriv 2 (projCurve G κ e) t₀).2 ≠ 0)
    (hx : 0 < (projCurve G κ e t₀).1 ∧ (projCurve G κ e t₀).1 < (G e).width)
    (hz : 0 < (projCurve G κ e t₀).2 ∧ (projCurve G κ e t₀).2 < (G e).height)
    {L R : List Bool}
    (hL : (G e).IsStrandWord 0 (projCurve G κ e t₀).1 (projCurve G κ e t₀).2 L)
    (hR : (G e).IsStrandWord (projCurve G κ e t₀).1 (G e).width (projCurve G κ e t₀).2 R) :
    ∃ b σ : ℤ, σ ≠ 0 ∧
      (∀ᶠ u in 𝓝[≠] e, IsMorseAt G u →
        boardNumber (G u) κ = b ∨ boardNumber (G u) κ = b + σ) ∧
      ∀ M : List (Mark a c), (∀ m ∈ M, m.height (G e) ≠ (projCurve G κ e t₀).2) →
        ∀ δ > 0, ∃ p q t₁ : ℝ, (projCurve G κ e t₀).2 - δ < p ∧ p < (projCurve G κ e t₀).2 ∧
          (projCurve G κ e t₀).2 < q ∧ q < (projCurve G κ e t₀).2 + δ ∧
          t₁ ∈ familyDomain (a := a) (c := c) κ ∧ (⟨κ, t₁, σ⟩ : Mark a c) ∉ M ∧
          (∃ l, (G e).IsLevelWord 0 (G e).width p l) ∧
          (∃ l, (G e).IsLevelWord 0 (G e).width q l) ∧
          (∀ᶠ u in 𝓝 e, (⟨κ, t₁, σ⟩ : Mark a c).height (G u) ∈ Ioo p q) ∧
          IsBandStable G e
            (fun u => if boardNumber (G u) κ = b then (⟨κ, t₁, σ⟩ : Mark a c) :: M else M)
            p q := by
  have hnot : ¬ IsMorseAt G e := fun hm =>
    hm.generic.not_isDefectOver _ (Or.inl ⟨κ, t₀, h.mem, rfl, h.deriv_eq_zero⟩)
  obtain ⟨ps, s, hpair, εs, hεs, hstat⟩ := h.exists_isWordPairAt hG hz'' hz
  obtain ⟨b, εj, hεj, hjump⟩ := h.exists_boardNumber_eq hG hd
  obtain ⟨ε₀, hε₀, hframe⟩ := hpair.exists_frame hG hx hz hL hR
  generalize projCurve G κ e t₀ = x at hx hz hL hR hpair hstat hjump hframe ⊢
  generalize (iteratedDeriv 2 (projCurve G κ e) t₀).2 = z2 at hz'' hpair hstat hframe ⊢
  generalize htop : decide (z2 < 0) = top at hpair hframe
  -- the window round the cusp
  obtain ⟨ε, hε, he0, hes, hej⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ εs ∧ ε ≤ εj :=
    ⟨min ε₀ (min εs εj), lt_min hε₀ (lt_min hεs hεj), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨x₀, hx₀ε, hx₀⟩ : ∃ x₀, x.1 - ε < x₀ ∧ x₀ < x.1 :=
    ⟨x.1 - ε / 2, by linarith, by linarith⟩
  obtain ⟨x₁, hx₁, hx₁ε⟩ : ∃ x₁, x.1 < x₁ ∧ x₁ < x.1 + ε :=
    ⟨x.1 + ε / 2, by linarith, by linarith⟩
  obtain ⟨h0x₀, hx₁W, δf, hδf, hslab⟩ := hframe x₀ x₁ (by linarith) hx₀ hx₁ (by linarith)
  obtain ⟨δs, hδs, hstat'⟩ := hstat x₀ x₁ (by linarith) hx₀ hx₁ (by linarith)
  obtain ⟨δj, hδj, hjump'⟩ := hjump x₀ x₁ (by linarith) hx₀ hx₁ (by linarith)
  have hx₀W : x₀ < (G e).width := hx₀.trans (hx₁.trans hx₁W)
  have hσ : (if ps then -1 else 1 : ℤ) ≠ 0 := by cases ps <;> simp
  have hbσ : (b : ℝ) + ((if ps then -1 else 1 : ℤ) : ℝ) ≠ b := by cases ps <;> simp
  -- the slab round the cusp at the times in Morse position near `e`
  have hcusp : ∀ a' b' : ℝ, x.2 - δf < a' → x.2 - δj < a' → a' < x.2 → x.2 < b' →
      b' < x.2 + δf → b' < x.2 + δj → ∀ᶠ u in 𝓝 e, IsMorseAt G u →
      ∀ M' : List (Mark a c), (∀ m ∈ M', m.height (G u) ∉ Icc a' b') →
        ((G u).IsWordIn 0 (G e).width a' b' M'
            ((turnWord top s).map (Slab.addLeft L ∘ Slab.addRight R)) ∧
          boardNumber (G u) κ = b) ∨
        ((G u).IsWordIn 0 (G e).width a' b' M'
            ((curlWord top ps s).map (Slab.addLeft L ∘ Slab.addRight R)) ∧
          boardNumber (G u) κ = b + (if ps then -1 else 1 : ℤ)) := by
    intro a' b' ha1 ha2 ha hb hb1 hb2
    obtain ⟨⟨ha0, hbH⟩, -, -, hdyn⟩ := hslab a' b' ha1 ha hb hb1
    have hab : a' ≤ b' := (ha.trans hb).le
    filter_upwards [hdyn, eventually_nhdsWithin_iff.1 (hjump' a' b' ha2 ha hb hb2)]
      with u hu hju hmu M' hM'
    have hne : u ≠ e := fun hue => hnot (hue ▸ hmu)
    have hadd : ∀ w, (G u).IsWordIn x₀ x₁ a' b' [] w →
        (G u).IsWordIn 0 (G e).width a' b' M' (w.map (Slab.addLeft L ∘ Slab.addRight R)) := by
      intro w hw
      rw [← hG.width_eq u e]
      exact hw.frame h0x₀ (hx₀.trans hx₁) (by rw [hG.width_eq u e]; exact hx₁W) hab ha0.le
        (by rw [hG.height_eq u e]; exact hbH.le) hu.1 hM'
    obtain ⟨hj1, hj2⟩ := hju hne hmu
    rcases hu.2 hne hmu with hw | hw
    · exact Or.inl ⟨hadd _ hw, hj1 fun j hj j' hj' hpr h0 h1 hzI =>
        hw.not_double_of_turnWord hj hj' hpr ⟨h0, h1⟩ hzI⟩
    · obtain ⟨qc, h1, h2, h3, h4, hcross, huniq⟩ := hw.exists_isCross_of_curlWord
      refine Or.inr ⟨hadd _ hw, ?_⟩
      rw [hj2 qc ps (!s) s h1 h2 h3 h4 hcross huniq]
      cases ps <;> cases s <;> simp
  refine ⟨b, if ps then -1 else 1, hσ, ?_, fun M hM δ hδ => ?_⟩
  · -- the blackboard number near the time of the cusp
    obtain ⟨d, hd, hd1, hd2⟩ : ∃ d > 0, d ≤ δf ∧ d ≤ δj :=
      ⟨min δf δj, lt_min hδf hδj, min_le_left _ _, min_le_right _ _⟩
    filter_upwards [nhdsWithin_le_nhds (hcusp (x.2 - d / 2) (x.2 + d / 2) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))] with u hu hmu
    rcases hu hmu [] (fun m hm => absurd hm List.not_mem_nil) with ⟨-, hb⟩ | ⟨-, hb⟩
    · exact Or.inl hb
    · exact Or.inr hb
  -- the slab: its two levels and the marks
  obtain ⟨εM, hεM, hmarkM⟩ := exists_forall_mark_height_ne hG hM
  obtain ⟨d, hd, hd1, hd2, hd3, hd4, hd5⟩ : ∃ d > 0, d ≤ δ ∧ d ≤ δf ∧ d ≤ δs ∧ d ≤ δj ∧
      d ≤ εM :=
    ⟨min (min δ δf) (min δs (min δj εM)), lt_min (lt_min hδ hδf) (lt_min hδs (lt_min hδj hεM)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨p, hp⟩ : ∃ p, p = x.2 - d / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x.2 + d / 2 := ⟨_, rfl⟩
  have hpx : p < x.2 := by linarith
  have hxq : x.2 < q := by linarith
  have hpq : p ≤ q := (hpx.trans hxq).le
  obtain ⟨⟨hp0, hqH⟩, hsidee, hstatf, -⟩ := hslab p q (by linarith) hpx hxq (by linarith)
  have hMu : ∀ᶠ u in 𝓝 e, ∀ m ∈ M, m.height (G u) ∉ Icc p q := by
    filter_upwards [Metric.ball_mem_nhds e hεM] with u hu m hm hmI
    rw [Metric.mem_ball, Real.dist_eq] at hu
    exact hmarkM u _ hu (abs_lt.2 ⟨by linarith [hmI.1], by linarith [hmI.2]⟩) m hm rfl
  have hMe := hMu.self_of_nhds
  have hreg : ∀ z ∈ Icc p q, z ≠ x.2 → ∃ l, (G e).IsLevelWord 0 (G e).width z l := by
    intro z hz hne
    obtain ⟨l, hl⟩ := hstatf z hz hne
    exact ⟨_, (hsidee z hz).1.append (hl.append (hsidee z hz).2 (hx₀.trans hx₁) hx₁W) h0x₀
      hx₀W⟩
  obtain ⟨lp, hlp⟩ := hreg p (left_mem_Icc.2 hpq) hpx.ne
  obtain ⟨lq, hlq⟩ := hreg q (right_mem_Icc.2 hpq) hxq.ne'
  -- a mark on the left one of the two branches of the cusp, at a level of the slab
  have hmark : ∀ (t₁ z₁ : ℝ) (u v : Bool), u ≠ v → t₁ ∈ familyDomain (a := a) (c := c) κ →
      ((G e).comp κ t₁).2.2 = z₁ → x₀ < ((G e).comp κ t₁).1 → ((G e).comp κ t₁).1 < x₁ →
      (u = true ↔ (deriv ((G e).comp κ) t₁).2.2 < 0) → (G e).IsLevelWord x₀ x₁ z₁ [u, v] →
      ∀ a' b' : ℝ, p ≤ a' → a' < z₁ → z₁ < b' → b' ≤ q → x.2 ∉ Icc a' b' →
        (⟨κ, t₁, if ps then -1 else 1⟩ : Mark a c) ∉ M ∧ ∀ᶠ w in 𝓝 e,
          (G w).IsWordIn 0 (G e).width a' b' (⟨κ, t₁, if ps then -1 else 1⟩ :: M)
            (twistSlabs (if ps then -1 else 1) u L (v :: R)) ∧
          (G w).IsWordIn 0 (G e).width a' b' M [] ∧
          (⟨κ, t₁, if ps then -1 else 1⟩ : Mark a c).height (G w) ∈ Ioo a' b' := by
    intro t₁ z₁ u v huv ht₁ hz₁ hxt₀ hxt₁ hdir hwin a' b' hpa ha hb hbq hx2
    have hzI : z₁ ∈ Icc p q := ⟨hpa.trans ha.le, hb.le.trans hbq⟩
    have hdec : decide ((deriv ((G e).comp κ) t₁).2.2 < 0) = u := by
      cases u <;> simpa using hdir
    have hmk := (isMarkAt_of_pair_of_ne huv h0x₀ hx₁W (hsidee z₁ hzI).1 (hsidee z₁ hzI).2 hwin
      ⟨κ, t₁, if ps then -1 else 1⟩ ht₁ hz₁ hxt₀ hxt₁).1 hdec
    refine ⟨fun hmem => hMe _ hmem ?_, ?_⟩
    · rw [show (⟨κ, t₁, if ps then -1 else 1⟩ : Mark a c).height (G e) = z₁ from hz₁]
      exact hzI
    · exact hmk.eventually_isWordIn_both hG (hp0.le.trans hpa) ⟨ha, hb⟩ (hbq.trans hqH.le)
        (fun z hz => hreg z ⟨hpa.trans hz.1, hz.2.trans hbq⟩ fun hzx => hx2 (hzx ▸ hz))
        fun m hm hmI => hMe m hm ⟨hpa.trans hmI.1, hmI.2.trans hbq⟩
  rcases lt_or_gt_of_ne hz'' with hneg | hpos
  · -- a cap: the mark lies below the cusp
    obtain rfl : top = true := by rw [← htop]; exact decide_eq_true hneg
    obtain ⟨hwin, t₁, ht₁, hz₁, hxt₀, hxt₁, hdir⟩ :=
      (hstat' (x.2 - d / 3)).1 hneg (by linarith) (by linarith)
    obtain ⟨hm₁, hev⟩ := hmark t₁ _ (!s) s (by cases s <;> decide) ht₁ hz₁ hxt₀ hxt₁ hdir hwin
      p (x.2 - d / 6) le_rfl (by linarith) (by linarith) (by linarith)
      fun hI => by linarith [hI.2]
    refine ⟨p, q, t₁, by linarith, hpx, hxq, by linarith, ht₁, hm₁, ⟨lp, hlp⟩, ⟨lq, hlq⟩,
      hev.mono fun w hw => ⟨hw.2.2.1, hw.2.2.2.trans (by linarith)⟩, ?_⟩
    refine isBandStable_of_eventually_or hG hpq hp0.le hqH.le hlp hlq ?_
      fun h₁ h₂ => ofWord_twist_cap_eq ps s L R h₁ h₂
    filter_upwards [hev, hcusp (x.2 - d / 6) q (by linarith) (by linarith) (by linarith) hxq
      (by linarith) (by linarith), hMu] with w hw hc hMw hmw
    have hmarks : ∀ m ∈ (if boardNumber (G w) κ = b then
        (⟨κ, t₁, if ps then -1 else 1⟩ : Mark a c) :: M else M),
        m.height (G w) ∉ Icc (x.2 - d / 6) q := by
      intro m hm hmI
      have hm' : m ∈ (⟨κ, t₁, if ps then -1 else 1⟩ : Mark a c) :: M := by
        by_cases hb : boardNumber (G w) κ = b
        · rwa [if_pos hb] at hm
        · rw [if_neg hb] at hm
          exact List.mem_cons_of_mem _ hm
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact absurd hmI.1 (not_le.2 hw.2.2.2)
      · exact hMw m hm' ⟨by linarith [hmI.1], hmI.2⟩
    rcases hc hmw _ hmarks with ⟨hW, hb⟩ | ⟨hW, hb⟩
    · rw [if_pos hb] at hW ⊢
      exact Or.inl (hw.1.append (by linarith) (by linarith) hW)
    · rw [if_neg (by rw [hb]; exact hbσ)] at hW ⊢
      exact Or.inr (hw.2.1.append (by linarith) (by linarith) hW)
  · -- a cup: the mark lies above the cusp
    obtain rfl : top = false := by rw [← htop]; exact decide_eq_false (not_lt.2 hpos.le)
    obtain ⟨hwin, t₁, ht₁, hz₁, hxt₀, hxt₁, hdir⟩ :=
      (hstat' (x.2 + d / 3)).2 hpos (by linarith) (by linarith)
    obtain ⟨hm₁, hev⟩ := hmark t₁ _ s (!s) (by cases s <;> decide) ht₁ hz₁ hxt₀ hxt₁ hdir hwin
      (x.2 + d / 6) q (by linarith) (by linarith) (by linarith) le_rfl
      fun hI => by linarith [hI.1]
    refine ⟨p, q, t₁, by linarith, hpx, hxq, by linarith, ht₁, hm₁, ⟨lp, hlp⟩, ⟨lq, hlq⟩,
      hev.mono fun w hw => ⟨lt_trans (by linarith) hw.2.2.1, hw.2.2.2⟩, ?_⟩
    refine isBandStable_of_eventually_or hG hpq hp0.le hqH.le hlp hlq ?_
      fun h₁ h₂ => ofWord_cup_twist_eq ps s L R h₁ h₂
    filter_upwards [hev, hcusp p (x.2 + d / 6) (by linarith) (by linarith) hpx (by linarith)
      (by linarith) (by linarith), hMu] with w hw hc hMw hmw
    have hmarks : ∀ m ∈ (if boardNumber (G w) κ = b then
        (⟨κ, t₁, if ps then -1 else 1⟩ : Mark a c) :: M else M),
        m.height (G w) ∉ Icc p (x.2 + d / 6) := by
      intro m hm hmI
      have hm' : m ∈ (⟨κ, t₁, if ps then -1 else 1⟩ : Mark a c) :: M := by
        by_cases hb : boardNumber (G w) κ = b
        · rwa [if_pos hb] at hm
        · rw [if_neg hb] at hm
          exact List.mem_cons_of_mem _ hm
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact absurd hmI.2 (not_le.2 hw.2.2.1)
      · exact hMw m hm' ⟨hmI.1, by linarith [hmI.2]⟩
    rcases hc hmw _ hmarks with ⟨hW, hb⟩ | ⟨hW, hb⟩
    · rw [if_pos hb] at hW ⊢
      exact Or.inl (hW.append (by linarith) (by linarith) hw.1)
    · rw [if_neg (by rw [hb]; exact hbσ)] at hW ⊢
      exact Or.inr (hW.append (by linarith) (by linarith) hw.2.1)

end TangleB
