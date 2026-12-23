/-
From the window of an event to the slab of its level: if all small windows round a point read
one of two words with the same morphism, the slab of the whole width round the level of the
point keeps its morphism.
-/
import Canon.Lemmas.Tangle.LevelWords
import Canon.Lemmas.Tangle.MorseEvents
import Canon.Lemmas.Tangle.MorseNodeMarks
import Canon.Lemmas.Tangle.MorseWordStable

/-!
# The slab of the level of an event

A family of tangle diagrams passes an event at the time `e` at a point `x` of the plane: near
`e` the small windows round `x` read one of two words `w₁`, `w₂` (`TangleB.IsWordPairAt`). If the
two words give the same morphism of the ribbon category and the rest of the level of `x` at the
time `e` consists of strands, then every thin slab of the whole width round the level of `x`
keeps its morphism near the time `e` (`TangleB.IsBandStable`).

* `TangleB.IsWordIn.frame`: a window between two bundles of strands reads, in the whole width,
  its word with the strands added to every slab.
* `TangleB.exists_forall_mark_height_ne`: marks away from a level stay away from it for a while.
* `TangleB.isBandStable_of_eventually_or`: a slab that reads one of two words with the same
  morphism near the time `e` keeps its morphism.
* `TangleB.IsWordPairAt.exists_frame`: the frame of the event. The strands of the level on the
  left and on the right of `x` are cut off by abscissas `x₀ < x.1 < x₁` close to `x.1`; in a
  thin slab round the level of `x` and at the times near `e` the windows on the two sides stay
  bundles of strands, and the window between them reads `w₁` or `w₂`.
* `TangleB.IsWordPairAt.exists_isBandStable`: the slab keeps its morphism.
-/

open Set Filter CategoryTheory Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-! ### Windows between strands, marks, and slabs with two words -/

/-- A window inside a window of a level without points has no point of the level. -/
private theorem IsStrandWord.nil_mono {T : TangleB a c} {x₀ x₁ y₀ y₁ z : ℝ}
    (h : T.IsStrandWord x₀ x₁ z []) (h₀ : x₀ ≤ y₀) (h₁ : y₁ ≤ x₁) : T.IsStrandWord y₀ y₁ z [] :=
  ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil, fun hj =>
    absurd ⟨hj.1, hj.2.1, h₀.trans_lt hj.2.2.1, hj.2.2.2.trans_le h₁⟩ (h.not_mem_of_nil j)⟩,
    List.Pairwise.nil, fun _ hj => absurd hj List.not_mem_nil, rfl⟩

/-- The strands of a level on the left of the abscissa `x`: every abscissa close to `x` on its
left cuts off a window from the left side of the box in which the level is regular and reads
the word of these strands. -/
private theorem IsStrandWord.exists_levelWord_left {T : TangleB a c} {x z : ℝ} {l : List Bool}
    (h : T.IsStrandWord 0 x z l) (hx : 0 < x) :
    ∃ x', 0 < x' ∧ x' < x ∧ ∀ x₀, x' < x₀ → x₀ < x → T.IsLevelWord 0 x₀ z l := by
  obtain ⟨x', h0, h1, hl, hnil, hclear⟩ := h.exists_cut_right hx
  refine ⟨x', h0, h1, fun x₀ h2 h3 => ⟨fun j hj hjz =>
    ⟨(T.fst_mem_Ioo_of_mem_jets hj).1.ne', fun hjx => ?_⟩, ?_⟩⟩
  · exact hnil.not_mem_of_nil j ⟨hj, hjz, by rw [hjx]; exact h2, by rw [hjx]; exact h3⟩
  · have h4 := hl.append (hnil.nil_mono le_rfl h3.le) h0 h2 hclear
    rwa [List.append_nil] at h4

/-- The strands of a level on the right of the abscissa `x`: every abscissa close to `x` on its
right cuts off a window from the right side of the box in which the level is regular and reads
the word of these strands. -/
private theorem IsStrandWord.exists_levelWord_right {T : TangleB a c} {x z : ℝ} {l : List Bool}
    (h : T.IsStrandWord x T.width z l) (hx : x < T.width) :
    ∃ x', x < x' ∧ x' < T.width ∧ ∀ x₁, x < x₁ → x₁ < x' → T.IsLevelWord x₁ T.width z l := by
  obtain ⟨x', h0, h1, hl, hnil, hclear⟩ := h.exists_cut_left hx
  refine ⟨x', h0, h1, fun x₁ h2 h3 => ⟨fun j hj hjz =>
    ⟨fun hjx => ?_, (T.fst_mem_Ioo_of_mem_jets hj).2.ne⟩, ?_⟩⟩
  · exact hnil.not_mem_of_nil j ⟨hj, hjz, by rw [hjx]; exact h2, by rw [hjx]; exact h3⟩
  · have h4 := (hnil.nil_mono h2.le le_rfl).append hl h3 h1 hclear
    rwa [List.nil_append] at h4

/-- The product of two balls of the line lies in the ball of the plane. -/
private theorem dist_prod_lt {u z' e z ε : ℝ} (hu : |u - e| < ε) (hz' : |z' - z| < ε) :
    dist (u, z') (e, z) < ε := by
  rw [Prod.dist_eq]
  exact max_lt (by simpa [Real.dist_eq] using hu) (by simpa [Real.dist_eq] using hz')

/-- A window between two bundles of strands. If the levels of a slab read the word `L` in the
window on the left of `x₀` and the word `R` in the window on the right of `x₁`, and no mark of
`M` has its height in the slab, then the slab reads in the whole width the word of the window
between `x₀` and `x₁` with `L` added on the left and `R` on the right of every slab. -/
theorem IsWordIn.frame {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {L R : List Bool}
    {M : List (Mark a c)} {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a' b' [] w)
    (h0 : 0 < x₀) (h01 : x₀ < x₁) (h1 : x₁ < T.width) (hab : a' ≤ b') (ha : 0 ≤ a')
    (hb : b' ≤ T.height)
    (hside : ∀ z ∈ Icc a' b', T.IsLevelWord 0 x₀ z L ∧ T.IsLevelWord x₁ T.width z R)
    (hM : ∀ m ∈ M, m.height T ∉ Icc a' b') :
    T.IsWordIn 0 T.width a' b' M (w.map (Slab.addLeft L ∘ Slab.addRight R)) := by
  have hleft : T.IsWordIn 0 x₀ a' b' [] [] :=
    ⟨[], [], List.Pairwise.nil, fun z hz => absurd hz List.not_mem_nil, List.Forall₂.nil,
      rfl, fun z hz _ => ⟨⟨L, (hside z hz).1⟩, fun m hm => absurd hm List.not_mem_nil⟩⟩
  have hright : T.IsWordIn x₁ T.width a' b' [] [] :=
    ⟨[], [], List.Pairwise.nil, fun z hz => absurd hz List.not_mem_nil, List.Forall₂.nil,
      rfl, fun z hz _ => ⟨⟨R, (hside z hz).2⟩, fun m hm => absurd hm List.not_mem_nil⟩⟩
  have hs := hside a' (left_mem_Icc.2 hab)
  have h2 := (h.addRight hright hs.2 h01 h1 hab ha hb).addLeft hleft hs.1 h0 (h01.trans h1) hab
    ha hb
  rw [List.map_map] at h2
  exact (IsWordIn.congr_marks hM).2 h2

/-- Marks away from a level at the time `e` stay away from the nearby levels at the nearby
times. -/
theorem exists_forall_mark_height_ne {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e z : ℝ}
    {M : List (Mark a c)} (hM : ∀ m ∈ M, m.height (G e) ≠ z) :
    ∃ ε > 0, ∀ u z' : ℝ, |u - e| < ε → |z' - z| < ε → ∀ m ∈ M, m.height (G u) ≠ z' := by
  have hev : ∀ᶠ y : ℝ × ℝ in 𝓝 (e, z), ∀ m ∈ M, m.height (G y.1) ≠ y.2 :=
    (eventually_forall_mark_height_eq_imp hG (P := fun _ => False)
      fun m hm hmz => hM m hm hmz).mono fun y hy m hm hmz => hy m hm hmz
  obtain ⟨ε, hε, hbox⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨ε, hε, fun u z' hu hz' => hbox (dist_prod_lt hu hz')⟩

/-- A slab with two words. Let the lower and the upper level of a slab be regular at the time
`e`, and let the slab read one of the words `W₁`, `W₂`, with the marks `𝓜 u`, at the times `u`
near `e` at which the family is in Morse position. If `W₁` and `W₂` give the same morphism of
the ribbon category, the slab keeps its morphism near the time `e`. -/
theorem isBandStable_of_eventually_or {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e p q : ℝ}
    (hpq : p ≤ q) (hp : 0 ≤ p) (hq : q ≤ (G e).height) {𝓜 : ℝ → List (Mark a c)}
    {l l' : List Bool} {W₁ W₂ : List (Slab RibbonCat.sig)}
    (hl : (G e).IsLevelWord 0 (G e).width p l) (hl' : (G e).IsLevelWord 0 (G e).width q l')
    (hw : ∀ᶠ u in 𝓝 e, IsMorseAt G u → (G u).IsWordIn 0 (G e).width p q (𝓜 u) W₁ ∨
      (G u).IsWordIn 0 (G e).width p q (𝓜 u) W₂)
    (hrel : ∀ (h₁ : IsPath l W₁ l') (h₂ : IsPath l W₂ l'),
      RibbonCat.ofWord W₁ h₁ = RibbonCat.ofWord W₂ h₂) :
    IsBandStable G e 𝓜 p q := by
  -- the levels `p` and `q` keep their words near the time `e`
  have hlev : ∀ z ∈ Icc p q, ∀ l₀, (G e).IsLevelWord 0 (G e).width z l₀ →
      ∀ᶠ u in 𝓝 e, (G u).IsLevelWord 0 (G e).width z l₀ := fun z hz l₀ h₀ =>
    (((Continuous.prodMk_left z).tendsto e).eventually (IsLevelWord.eventually hG h₀)).mono
      fun u hu => hu ⟨hp.trans hz.1, hz.2.trans hq⟩
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 ((hlev p (left_mem_Icc.2 hpq) l hl).and
    ((hlev q (right_mem_Icc.2 hpq) l' hl').and hw))
  have key : ∀ u, |u - e| < ε → IsMorseAt G u → (G u).IsLevelWord 0 (G e).width p l ∧
      (G u).IsLevelWord 0 (G e).width q l' ∧ q ≤ (G u).height ∧
      ∃ W, (W = W₁ ∨ W = W₂) ∧ (G u).IsWordIn 0 (G e).width p q (𝓜 u) W := by
    intro u hu hmu
    obtain ⟨hup, huq, hW⟩ := hε' (by rwa [Real.dist_eq])
    refine ⟨hup, huq, by rw [hG.height_eq u e]; exact hq, ?_⟩
    rcases hW hmu with hW | hW
    · exact ⟨W₁, Or.inl rfl, hW⟩
    · exact ⟨W₂, Or.inr rfl, hW⟩
  refine ⟨ε, hε, fun u v hu hv hmu hmv => ?_⟩
  obtain ⟨hup, huq, hqu, Wu, hWu', hWu⟩ := key u hu hmu
  obtain ⟨hvp, hvq, hqv, Wv, hWv', hWv⟩ := key v hv hmv
  rw [hG.width_eq u e, hG.width_eq v e]
  have hpu := hWu.isPath hpq hp hqu hup huq
  have hpv := hWv.isPath hpq hp hqv hvp hvq
  refine ⟨l, l', Wu, Wv, hpu, hpv, hup, huq, hvp, hvq, hWu, hWv, ?_⟩
  rcases hWu' with rfl | rfl <;> rcases hWv' with rfl | rfl
  · rfl
  · exact hrel hpu hpv
  · exact (hrel hpv hpu).symm
  · rfl

/-! ### The frame of an event and the slab of its level -/

/-- The frame of an event. Let the small windows round the point `x` read one of the words
`w₁`, `w₂` near the time `e`, and let the points of the level of `x` at the time `e` on the
left and on the right of `x` be strands, with sign words `L` and `R`. Then for all abscissas
`x₀ < x.1 < x₁` close to `x.1`, which lie in the box, and all heights `p < x.2 < q` close to
`x.2`, which lie in the box: at the time `e` and at all times near it the levels from `p` to
`q` read `L` in the window on the left of `x₀` and `R` in the window on the right of `x₁`; the
levels of the window between `x₀` and `x₁` other than the level of `x` are regular at the
time `e`; and this window reads `w₁` or `w₂` at the times `u ≠ e` near `e` at which the family
is in Morse position. -/
theorem IsWordPairAt.exists_frame {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    {x : ℝ × ℝ} {w₁ w₂ : List (Slab RibbonCat.sig)} (h : IsWordPairAt G e x w₁ w₂)
    (hx : 0 < x.1 ∧ x.1 < (G e).width) (hz : 0 < x.2 ∧ x.2 < (G e).height) {L R : List Bool}
    (hL : (G e).IsStrandWord 0 x.1 x.2 L) (hR : (G e).IsStrandWord x.1 (G e).width x.2 R) :
    ∃ ε₀ > 0, ∀ x₀ x₁ : ℝ, x.1 - ε₀ < x₀ → x₀ < x.1 → x.1 < x₁ → x₁ < x.1 + ε₀ →
      0 < x₀ ∧ x₁ < (G e).width ∧ ∃ δ > 0, ∀ p q : ℝ, x.2 - δ < p → p < x.2 → x.2 < q →
        q < x.2 + δ → (0 < p ∧ q < (G e).height) ∧
        (∀ z ∈ Icc p q, (G e).IsLevelWord 0 x₀ z L ∧ (G e).IsLevelWord x₁ (G e).width z R) ∧
        (∀ z ∈ Icc p q, z ≠ x.2 → ∃ l, (G e).IsLevelWord x₀ x₁ z l) ∧
        ∀ᶠ u in 𝓝 e,
          (∀ z ∈ Icc p q, (G u).IsLevelWord 0 x₀ z L ∧ (G u).IsLevelWord x₁ (G u).width z R) ∧
          (u ≠ e → IsMorseAt G u →
            (G u).IsWordIn x₀ x₁ p q [] w₁ ∨ (G u).IsWordIn x₀ x₁ p q [] w₂) := by
  obtain ⟨ε, hε, hwin⟩ := h
  obtain ⟨xL, hxL0, hxL1, hLw⟩ := hL.exists_levelWord_left hx.1
  obtain ⟨xR, hxR0, hxR1, hRw⟩ := hR.exists_levelWord_right hx.2
  obtain ⟨ε₀, hε₀, he1, he2, he3⟩ : ∃ ε₀ > 0, ε₀ ≤ ε ∧ ε₀ ≤ x.1 - xL ∧ ε₀ ≤ xR - x.1 :=
    ⟨min ε (min (x.1 - xL) (xR - x.1)), lt_min hε (lt_min (sub_pos.2 hxL1) (sub_pos.2 hxR0)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ε₀, hε₀, fun x₀ x₁ h0 hx₀ hx₁ h1 => ?_⟩
  have hLe : (G e).IsLevelWord 0 x₀ x.2 L := hLw x₀ (by linarith) hx₀
  have hRe : (G e).IsLevelWord x₁ (G e).width x.2 R := hRw x₁ hx₁ (by linarith)
  obtain ⟨δ₁, hδ₁, hmid⟩ := hwin x₀ x₁ (by linarith) hx₀ hx₁ (by linarith)
  -- the two sides near the time `e` and the level of the event
  obtain ⟨ε₁, hε₁, hbox⟩ := Metric.eventually_nhds_iff.1
    ((IsLevelWord.eventually hG hLe).and (IsLevelWord.eventually hG hRe))
  have hside : ∀ u z', |u - e| < ε₁ → |z' - x.2| < ε₁ → z' ∈ Icc 0 (G e).height →
      (G u).IsLevelWord 0 x₀ z' L ∧ (G u).IsLevelWord x₁ (G u).width z' R := by
    intro u z' hu hz' hzI
    have h2 := hbox (dist_prod_lt hu hz')
    rw [hG.width_eq u e]
    exact ⟨h2.1 hzI, h2.2 hzI⟩
  obtain ⟨δ, hδ, hd1, hd2, hd3, hd4⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ ε₁ ∧ δ ≤ x.2 ∧
      δ ≤ (G e).height - x.2 :=
    ⟨min (min δ₁ ε₁) (min x.2 ((G e).height - x.2)),
      lt_min (lt_min hδ₁ hε₁) (lt_min hz.1 (sub_pos.2 hz.2)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨by linarith, by linarith, δ, hδ, fun p q hp hpz hzq hq => ?_⟩
  have hp0 : 0 < p := by linarith
  have hqH : q < (G e).height := by linarith
  have hIcc : ∀ z' ∈ Icc p q, |z' - x.2| < ε₁ ∧ z' ∈ Icc 0 (G e).height := fun z' hz' =>
    ⟨abs_lt.2 ⟨by linarith [hz'.1], by linarith [hz'.2]⟩, by linarith [hz'.1],
      by linarith [hz'.2]⟩
  obtain ⟨hstat, hdyn⟩ := hmid p q (by linarith) hpz hzq (by linarith)
  have hee : |e - e| < ε₁ := by rwa [sub_self, abs_zero]
  refine ⟨⟨hp0, hqH⟩, fun z' hz' => hside e z' hee (hIcc z' hz').1 (hIcc z' hz').2, hstat, ?_⟩
  have hball : ∀ᶠ u in 𝓝 e, |u - e| < ε₁ := by
    filter_upwards [Metric.ball_mem_nhds e hε₁] with u hu
    rwa [Metric.mem_ball, Real.dist_eq] at hu
  filter_upwards [hball, eventually_nhdsWithin_iff.1 hdyn] with u hu hw
  exact ⟨fun z' hz' => hside u z' hu (hIcc z' hz').1 (hIcc z' hz').2, hw⟩

/-- From the window of an event to the slab of its level. Let the small windows round the point
`x` read one of the words `w₁`, `w₂` near the time `e`, at which the family is not in Morse
position, let `w₁` and `w₂` give the same morphism of the ribbon category, and let the points
of the level of `x` at the time `e` on the left and on the right of `x` be strands, with sign
words `L` and `R`. Then every thin slab round the level of `x` that avoids the marks `M` keeps
its morphism near the time `e`. -/
theorem IsWordPairAt.exists_isBandStable {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    {x : ℝ × ℝ} {w₁ w₂ : List (Slab RibbonCat.sig)} (h : IsWordPairAt G e x w₁ w₂)
    (hnot : ¬ IsMorseAt G e) (hx : 0 < x.1 ∧ x.1 < (G e).width)
    (hz : 0 < x.2 ∧ x.2 < (G e).height) {L R : List Bool}
    (hL : (G e).IsStrandWord 0 x.1 x.2 L) (hR : (G e).IsStrandWord x.1 (G e).width x.2 R)
    (hrel : ∀ (l l' : List Bool) (h₁ : IsPath l w₁ l') (h₂ : IsPath l w₂ l'),
      RibbonCat.ofWord w₁ h₁ = RibbonCat.ofWord w₂ h₂)
    {M : List (Mark a c)} (hM : ∀ m ∈ M, m.height (G e) ≠ x.2) :
    ∃ δ > 0, ∀ p q : ℝ, x.2 - δ < p → p < x.2 → x.2 < q → q < x.2 + δ →
      IsBandStable G e (fun _ => M) p q := by
  -- the frame of the event
  obtain ⟨ε₀, hε₀, hframe⟩ := h.exists_frame hG hx hz hL hR
  obtain ⟨x₀, hx₀ε, hx₀⟩ : ∃ x₀, x.1 - ε₀ < x₀ ∧ x₀ < x.1 :=
    ⟨x.1 - ε₀ / 2, by linarith, by linarith⟩
  obtain ⟨x₁, hx₁, hx₁ε⟩ : ∃ x₁, x.1 < x₁ ∧ x₁ < x.1 + ε₀ :=
    ⟨x.1 + ε₀ / 2, by linarith, by linarith⟩
  obtain ⟨h0x₀, hx₁W, δ₁, hδ₁, hslab⟩ := hframe x₀ x₁ hx₀ε hx₀ hx₁ hx₁ε
  -- the marks stay away from the level of the event
  obtain ⟨ε₁, hε₁, hmark⟩ := exists_forall_mark_height_ne hG hM
  refine ⟨min δ₁ ε₁, lt_min hδ₁ hε₁, fun p q hp hpz hzq hq => ?_⟩
  have hpq : p ≤ q := (hpz.trans hzq).le
  obtain ⟨⟨hp0, hqH⟩, hsidee, hstat, hdyn⟩ := hslab p q (by linarith [min_le_left δ₁ ε₁]) hpz hzq
    (by linarith [min_le_left δ₁ ε₁])
  -- the levels `p` and `q` are regular in the whole width at the time `e`
  obtain ⟨lp, hlp⟩ := hstat p (left_mem_Icc.2 hpq) hpz.ne
  obtain ⟨lq, hlq⟩ := hstat q (right_mem_Icc.2 hpq) hzq.ne'
  have hfull : ∀ z ∈ Icc p q, ∀ l, (G e).IsLevelWord x₀ x₁ z l →
      (G e).IsLevelWord 0 (G e).width z (L ++ (l ++ R)) := fun z hz l hl =>
    (hsidee z hz).1.append (hl.append (hsidee z hz).2 (hx₀.trans hx₁) hx₁W) h0x₀
      (hx₀.trans (hx₁.trans hx₁W))
  have hball : ∀ᶠ u in 𝓝 e, |u - e| < ε₁ := by
    filter_upwards [Metric.ball_mem_nhds e hε₁] with u hu
    rwa [Metric.mem_ball, Real.dist_eq] at hu
  refine isBandStable_of_eventually_or hG hpq hp0.le hqH.le
    (W₁ := w₁.map (Slab.addLeft L ∘ Slab.addRight R))
    (W₂ := w₂.map (Slab.addLeft L ∘ Slab.addRight R))
    (hfull p (left_mem_Icc.2 hpq) lp hlp) (hfull q (right_mem_Icc.2 hpq) lq hlq) ?_ ?_
  · -- the slab of a member in Morse position near the time `e`
    filter_upwards [hball, hdyn] with u hu1 hu hmu
    have hne : u ≠ e := fun hue => hnot (hue ▸ hmu)
    have hmarks : ∀ m ∈ M, m.height (G u) ∉ Icc p q := fun m hm hmI =>
      hmark u _ hu1 (abs_lt.2 ⟨by linarith [hmI.1, min_le_right δ₁ ε₁],
        by linarith [hmI.2, min_le_right δ₁ ε₁]⟩) m hm rfl
    have hadd : ∀ w, (G u).IsWordIn x₀ x₁ p q [] w →
        (G u).IsWordIn 0 (G e).width p q M (w.map (Slab.addLeft L ∘ Slab.addRight R)) := by
      intro w hw
      rw [← hG.width_eq u e]
      exact hw.frame h0x₀ (hx₀.trans hx₁) (by rw [hG.width_eq u e]; exact hx₁W) hpq hp0.le
        (by rw [hG.height_eq u e]; exact hqH.le) hu.1 hmarks
    exact (hu.2 hne hmu).imp (hadd w₁) (hadd w₂)
  · -- the two words of the window give the same morphism
    intro h₁ h₂
    have e1 : ∀ w : List (Slab RibbonCat.sig), w.map (Slab.addLeft L ∘ Slab.addRight R) =
        [] ++ (w.map (Slab.addLeft L ∘ Slab.addRight R) ++ []) := fun w => by simp
    calc RibbonCat.ofWord _ h₁ = RibbonCat.ofWord _ (e1 w₁ ▸ h₁) :=
          RibbonCat.ofWord_congr (e1 w₁) _ _
      _ = RibbonCat.ofWord _ (e1 w₂ ▸ h₂) := RibbonCat.ofWord_eq_of_window _ _ hrel
      _ = RibbonCat.ofWord _ h₂ := (RibbonCat.ofWord_congr (e1 w₂) _ _).symm

end TangleB
