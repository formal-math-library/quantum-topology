/-
How pushed levels join the four exits of a saddle box.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.MorseBox

/-!
# The pairing of branches at a saddle

Outside the box of a critical point the two pushed levels agree.  Inside the box of a saddle the
level pushed up joins the four exits in two pairs with one second sign, the level pushed down in
two pairs with one first sign.  Hence an arc of each through the box share an end on the edges, and
when they share one the first exit of one and the last of the other are opposite in one box.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.boxCorner`: the exits.
* `Manifold3.SeifertIsotopy.Thin.Touches`: an arc which meets the box.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsMorseBox.not_touches`: an extremum is never met.
* `Manifold3.SeifertIsotopy.Thin.IsMorseBox.exists_common_end`
* `Manifold3.SeifertIsotopy.Thin.IsMorseBox.exists_opposite`
-/

open Set Function Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- An exit of a translate of a saddle box. -/
def boxCorner (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d i j : ℝ) (k : ℤ) : ℝ × ℝ :=
  e.symm (i * d, j * d) + (0, (k : ℝ))

/-- An arc meets a translate of the box. -/
def Touches (z₀ : ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d : ℝ) (w : ℝ → ℝ × ℝ) :
    Prop :=
  ∃ y ∈ Icc (-1 : ℝ) 1, w y ∈ boxDisc z₀ e (2 * d ^ 2)

/-- The chart with its coordinates exchanged. -/
def boxSwap (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  e.transHomeomorph (Homeomorph.prodComm ℝ ℝ)

variable {g : ℝ × ℝ → ℝ} {t₀ t₁ σ τ d ε : ℝ} {z₀ : ℝ × ℝ}
  {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {w u : ℝ → ℝ × ℝ}

/-- Exchanging the coordinates keeps the discs. -/
theorem boxDisc_boxSwap (z₀ : ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (R : ℝ) :
    boxDisc z₀ (boxSwap e) R = boxDisc z₀ e R := by
  ext z
  simp [boxDisc, boxSwap, sqRadius, add_comm]

/-- Exchanging the coordinates keeps the bump. -/
theorem boxBump_boxSwap (z₀ : ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d : ℝ) :
    boxBump z₀ (boxSwap e) d = boxBump z₀ e d := by
  ext z
  simp [boxBump, boxSwap, sqRadius, add_comm, indicator]
  rfl

/-- The push of the opposite height, in the exchanged chart. -/
theorem boxPush_boxSwap (g : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d ε v : ℝ) :
    boxPush (fun z => -g z) z₀ (boxSwap e) d ε (-v) = fun z => -boxPush g z₀ e d (-ε) v z := by
  ext z
  simp only [boxPush, boxBump_boxSwap]
  ring

/-- The inner disc lies in the box. -/
theorem notMem_inner {z : ℝ × ℝ} (hz : z ∉ boxDisc z₀ e (2 * d ^ 2)) :
    z ∉ boxDisc z₀ e (d ^ 2) := fun h => hz ⟨h.1, h.2.trans (by nlinarith [sq_nonneg d])⟩

/-- An arc of the level pushed down is one of the opposite height pushed up. -/
theorem swap_arc (hu : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 u) :
    IsBandArc (boxPush (fun z => -g z) z₀ (boxSwap e) d ε (-g z₀)) 0 u :=
  hu.congr fun y hy => by simp [boxPush_boxSwap, hu.level y hy]

/-- Two exits with the same signs on one arc are one. -/
theorem eq_of_corner_mem {G : ℝ × ℝ → ℝ} {t : ℝ} (hw : IsBandArc G t w) {i j : ℝ} {k k' : ℤ}
    (h : boxCorner e d i j k ∈ w '' Icc (-1) 1) (h' : boxCorner e d i j k' ∈ w '' Icc (-1) 1) :
    k = k' := by
  obtain ⟨y, hy, he⟩ := h
  obtain ⟨r, hr, he'⟩ := h'
  have := (hw.injOn y hy r hr (k - k') (by
    simp only [he, he', boxCorner, add_assoc, Prod.mk_add_mk, add_zero, Int.cast_sub]
    congr 2
    ring)).2
  linarith

/-- The arc run backwards meets the box too. -/
theorem touches_reverse (h : Touches z₀ e d w) : Touches z₀ e d fun y => w (-y) := by
  obtain ⟨y, hy, hD⟩ := h
  exact ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by simpa using hD⟩

namespace IsMorseBox

variable (hB : IsMorseBox g t₀ t₁ z₀ e σ τ d)
include hB

/-- The box of the opposite height. -/
theorem neg : IsMorseBox (fun z => -g z) (-t₁) (-t₀) z₀ (boxSwap e) (-τ) (-σ) d where
  pos := hB.pos
  center_mem := hB.center_mem
  center := by simp [boxSwap, hB.center]
  smooth := (contDiff_snd.prodMk contDiff_fst).comp_contDiffOn hB.smooth
  smooth_symm := hB.smooth_symm.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq => hq
  sign_fst := hB.sign_snd.elim (fun h => Or.inr (by rw [h])) fun h => Or.inl (by rw [h, neg_neg])
  sign_snd := hB.sign_fst.elim (fun h => Or.inr (by rw [h])) fun h => Or.inl (by rw [h, neg_neg])
  height z hz := by
    show -g z = -g z₀ + -τ * (e z).2 ^ 2 + -σ * (e z).1 ^ 2
    linarith [hB.height z hz]
  inside := hB.inside
  near := hB.near
  band z hz := ⟨neg_lt_neg (hB.band z hz).2, neg_lt_neg (hB.band z hz).1⟩
  disc q hq := hB.disc (q.2, q.1) (by simp only [sqRadius] at hq ⊢; linarith)

/-- The coordinates of an exit. -/
theorem corner_spec {i j : ℝ} (hi : |i| = 1) (hj : |j| = 1) (k : ℤ) :
    e.symm (i * d, j * d) ∈ e.source ∧ nearest z₀ (boxCorner e d i j k) = e.symm (i * d, j * d) ∧
      e (nearest z₀ (boxCorner e d i j k)) = (i * d, j * d) ∧
        sqRadius (e (nearest z₀ (boxCorner e d i j k))) = 2 * d ^ 2 := by
  have hi2 : i ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hi)
  have hj2 : j ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hj)
  have hr : sqRadius (i * d, j * d) = 2 * d ^ 2 := by simp [sqRadius, mul_pow, hi2, hj2]; ring
  have ht : (i * d, j * d) ∈ e.target := hB.disc _ (by rw [hr]; nlinarith [hB.pos])
  have hs := e.map_target ht
  have hn : nearest z₀ (boxCorner e d i j k) = e.symm (i * d, j * d) := hB.nearest_eq hs k
  exact ⟨hs, hn, by rw [hn, e.right_inv ht], by rw [hn, e.right_inv ht, hr]⟩

/-- The exits are told apart by their signs and translates. -/
theorem corner_inj {i j i' j' : ℝ} (hi : |i| = 1) (hj : |j| = 1) (hi' : |i'| = 1) (hj' : |j'| = 1)
    {k k' : ℤ} (h : boxCorner e d i j k = boxCorner e d i' j' k') : i = i' ∧ j = j' ∧ k = k' := by
  have h1 := (hB.corner_spec hi hj k).2.2.1
  rw [h, (hB.corner_spec hi' hj' k').2.2.1, Prod.mk.injEq] at h1
  have hii : i = i' := (mul_right_cancel₀ hB.pos.ne' h1.1).symm
  have hjj : j = j' := (mul_right_cancel₀ hB.pos.ne' h1.2).symm
  subst hii hjj
  have h2 := congrArg Prod.snd h
  simp only [boxCorner, Prod.snd_add, add_right_inj, Int.cast_inj] at h2
  exact ⟨rfl, rfl, h2⟩

/-- Off the inner disc the pushed height is the height. -/
theorem push_eq {z : ℝ × ℝ} (hz : z ∉ boxDisc z₀ e (d ^ 2)) (ε v : ℝ) :
    boxPush g z₀ e d ε v z = g z - v := by
  simp [boxPush, hB.boxBump_of_notMem hz]

/-- The rim of the box lies off the inner disc. -/
theorem notMem_of_rim {z : ℝ × ℝ} (hz : sqRadius (e (nearest z₀ z)) = 2 * d ^ 2) :
    z ∉ boxDisc z₀ e (d ^ 2) := fun h => by
  have := h.2
  nlinarith [hB.pos]

/-- An arc which meets the box first meets it on its rim. -/
theorem exists_first (hg : ∀ z, g (z + (0, 1)) = g z) {G : ℝ × ℝ → ℝ} (hw : IsBandArc G 0 w)
    (ht : Touches z₀ e d w) :
    ∃ s ∈ Ioo (-1 : ℝ) 1, w s ∈ boxDisc z₀ e (2 * d ^ 2) ∧
      sqRadius (e (nearest z₀ (w s))) = 2 * d ^ 2 ∧
      (∀ y ∈ Ico (-1 : ℝ) s, w y ∉ boxDisc z₀ e (2 * d ^ 2)) ∧
      g (w s) = g z₀ + σ * (e (nearest z₀ (w s))).1 ^ 2 + τ * (e (nearest z₀ (w s))).2 ^ 2 := by
  set K := {y ∈ Icc (-1 : ℝ) 1 | w y ∈ boxDisc z₀ e (2 * d ^ 2)}
  have hK : IsClosed K := isClosed_Icc.inter
    ((hB.isClosed_boxDisc (by nlinarith [hB.pos])).preimage hw.smooth.continuous)
  have hne : K.Nonempty := ht.imp fun y hy => ⟨hy.1, hy.2⟩
  have hbdd : BddBelow K := ⟨-1, fun y hy => hy.1.1⟩
  obtain ⟨⟨hs1, hs2⟩, hsD⟩ := hK.csInf_mem hne hbdd
  set s := sInf K
  have hbefore : ∀ y ∈ Ico (-1 : ℝ) s, w y ∉ boxDisc z₀ e (2 * d ^ 2) := fun y hy hyD =>
    (csInf_le hbdd ⟨⟨hy.1, hy.2.le.trans hs2⟩, hyD⟩).not_gt hy.2
  have hin := hB.abs_lt_of_mem hsD
  have hsI : s ∈ Ioo (-1 : ℝ) 1 :=
    ⟨hs1.lt_of_ne fun h => by rw [← h] at hin; exact hin.ne hw.start,
      hs2.lt_of_ne fun h => by rw [h] at hin; exact hin.ne hw.finish⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ᶠ z in 𝓝 (w s), nearest z₀ z = z + (0, (k : ℝ)) := by
    obtain ⟨k, hk⟩ := hB.boxBump_eventuallyEq hsD.1
    exact ⟨k, hk.mono fun z hz => hz.1⟩
  refine ⟨s, hsI, hsD, hsD.2.eq_of_not_lt fun hlt => ?_, hbefore, ?_⟩
  · -- a point inside the box has earlier ones inside
    set y₀ := w s + (0, (k : ℝ))
    have hy₀ : y₀ ∈ e.source := by
      have h1 := hsD.1
      rwa [hk.self_of_nhds] at h1
    have hc : ContinuousAt (fun y => w y + (0, (k : ℝ))) s :=
      (hw.smooth.continuous.add continuous_const).continuousAt
    have hr : ∀ᶠ y in 𝓝 s, sqRadius (e (w y + (0, (k : ℝ)))) < 2 * d ^ 2 := by
      refine (contDiff_sqRadius.continuous.continuousAt.comp
        (ContinuousAt.comp (x := s) (f := fun y => w y + ((0 : ℝ), (k : ℝ)))
          (e.continuousAt hy₀) hc)).eventually (gt_mem_nhds ?_)
      rw [hk.self_of_nhds] at hlt
      exact hlt
    have hev : ∀ᶠ y in 𝓝 s, w y ∈ boxDisc z₀ e (2 * d ^ 2) := by
      filter_upwards [hr, hw.smooth.continuous.continuousAt.eventually hk,
        hc.eventually (e.open_source.mem_nhds hy₀)] with y h1 h2 h3
      exact ⟨h2 ▸ h3, by rw [h2]; exact h1.le⟩
    obtain ⟨y, hy, hyI⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hsI.1)).exists
    exact hbefore y ⟨hyI.1.le, hyI.2⟩ hy
  · have hk' := hk.self_of_nhds
    rw [← hB.height _ hsD.1, hk']
    have hper : Periodic g ((0, 1) : ℝ × ℝ) := hg
    simpa using (hper.zsmul k (w s)).symm

/-- The piece of an arc before it meets the box is a connected part of both pushed levels. -/
theorem piece_level (hw : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hrim : sqRadius (e (nearest z₀ (w s))) = 2 * d ^ 2)
    (hbefore : ∀ y ∈ Ico (-1 : ℝ) s, w y ∉ boxDisc z₀ e (2 * d ^ 2)) (δ : ℝ) :
    IsPreconnected (w '' Icc (-1) s) ∧
      ∀ z ∈ w '' Icc (-1) s, |z.1| ≤ 1 ∧ boxPush g z₀ e d δ (g z₀) z = 0 := by
  refine ⟨isPreconnected_Icc.image _ hw.smooth.continuous.continuousOn, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy' : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1, hy.2.trans hs.2.le⟩
  refine ⟨hw.abs_fst_le hy', ?_⟩
  have hout : w y ∉ boxDisc z₀ e (d ^ 2) := by
    rcases hy.2.eq_or_lt with rfl | hlt
    exacts [hB.notMem_of_rim hrim, notMem_inner (hbefore y ⟨hy.1, hlt⟩)]
  have h := hw.level y hy'
  rw [hB.push_eq hout] at h ⊢
  exact h

/-- The box of an extremum is met by no arc of a pushed level. -/
theorem not_touches (hg : ∀ z, g (z + (0, 1)) = g z) (hστ : σ = τ)
    (hw : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w) : ¬Touches z₀ e d w := fun ht => by
  obtain ⟨s, hs, -, hrim, hbefore, hval⟩ := hB.exists_first hg hw ht
  have h := (hB.piece_level hw hs hrim hbefore 0).2 _
    (mem_image_of_mem w (right_mem_Icc.2 hs.1.le))
  simp only [boxPush, zero_mul, add_zero, hval, hστ, sqRadius] at h hrim
  have h2 : τ * ((e (nearest z₀ (w s))).1 ^ 2 + (e (nearest z₀ (w s))).2 ^ 2) = 0 := by
    linarith [h.2]
  rw [hrim, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · rcases hB.sign_snd with h3 | h3 <;> rw [h3] at h2 <;> norm_num at h2
  · nlinarith [hB.pos]

end IsMorseBox

/-- An arc which avoids the box is an arc of every pushed level. -/
theorem IsMorseBox.isBandArc_of_not_touches (hB : IsMorseBox g t₀ t₁ z₀ e σ τ d)
    (hw : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w) (h : ¬Touches z₀ e d w) (δ : ℝ) :
    IsBandArc (boxPush g z₀ e d δ (g z₀)) 0 w :=
  hw.congr fun y hy => by
    have hout := notMem_inner fun hD => h ⟨y, hy, hD⟩
    have h1 := hw.level y hy
    rw [hB.push_eq hout] at h1 ⊢
    exact h1

/-- A saddle box whose push is small. -/
structure IsPushedSaddle (g : ℝ × ℝ → ℝ) (t₀ t₁ : ℝ) (z₀ : ℝ × ℝ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d ε : ℝ) : Prop where
  box : IsMorseBox g t₀ t₁ z₀ e 1 (-1) d
  period : ∀ z, g (z + (0, 1)) = g z
  push_pos : 0 < ε
  push_le : ε ≤ d ^ 2 / 2
  push_small : ∀ r ∈ Icc (0 : ℝ) (2 * d ^ 2), ε * |deriv (profile d) r| < 1
  regular : IsRegularLevel (boxPush g z₀ e d ε (g z₀)) 0
  regular_neg : IsRegularLevel (boxPush g z₀ e d (-ε) (g z₀)) 0

/-- An arc reaches the exit of signs `i`, `j` in the `k`-th box before any other point of a
box. -/
structure IsExit (z₀ : ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d : ℝ) (w : ℝ → ℝ × ℝ)
    (s i j : ℝ) (k : ℤ) : Prop where
  time : s ∈ Ioo (-1 : ℝ) 1
  fst : |i| = 1
  snd : |j| = 1
  eq : w s = boxCorner e d i j k
  before : ∀ y ∈ Ico (-1 : ℝ) s, w y ∉ boxDisc z₀ e (2 * d ^ 2)

/-- An arc moved along the strip reaches the moved exit. -/
theorem IsExit.add_int {s i j : ℝ} {k : ℤ} (h : IsExit z₀ e d w s i j k) (m : ℤ) :
    IsExit z₀ e d (fun y => w y + (0, (m : ℝ))) s i j (k + m) where
  time := h.time
  fst := h.fst
  snd := h.snd
  eq := by
    simp [h.eq, boxCorner, add_assoc]
  before y hy := by
    have := h.before y hy
    simpa [boxDisc, nearest_add_int] using this

namespace IsPushedSaddle

variable (hS : IsPushedSaddle g t₀ t₁ z₀ e d ε)
include hS

/-- The saddle of the opposite height. -/
theorem neg : IsPushedSaddle (fun z => -g z) (-t₁) (-t₀) z₀ (boxSwap e) d ε where
  box := by simpa using hS.box.neg
  period z := by rw [hS.period]
  push_pos := hS.push_pos
  push_le := hS.push_le
  push_small := hS.push_small
  regular := by
    rw [boxPush_boxSwap]
    simpa using hS.regular_neg.neg
  regular_neg := by
    rw [boxPush_boxSwap]
    simpa using hS.regular.neg

/-- An arc which meets the box reaches an exit first. -/
theorem exists_exit (hw : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w) (ht : Touches z₀ e d w) :
    ∃ s i j k, IsExit z₀ e d w s i j k := by
  obtain ⟨s, hs, hsD, hrim, hbefore, hval⟩ := hS.box.exists_first hS.period hw ht
  have h := ((hS.box.piece_level hw hs hrim hbefore 0).2 _
    (mem_image_of_mem w (right_mem_Icc.2 hs.1.le))).2
  set q := e (nearest z₀ (w s)) with hq
  simp only [boxPush, zero_mul, add_zero, hval, sqRadius] at h hrim
  have hd := hS.box.pos
  have h1 : q.1 ^ 2 = d ^ 2 := by linarith
  have h2 : q.2 ^ 2 = d ^ 2 := by linarith
  refine ⟨s, q.1 / d, q.2 / d, round ((w s).2 - z₀.2), hs, ?_, ?_, ?_, hbefore⟩
  · rw [abs_div, abs_of_pos hd, div_eq_one_iff_eq hd.ne', ← abs_of_pos hd,
      ← sq_eq_sq_iff_abs_eq_abs]
    exact h1
  · rw [abs_div, abs_of_pos hd, div_eq_one_iff_eq hd.ne', ← abs_of_pos hd,
      ← sq_eq_sq_iff_abs_eq_abs]
    exact h2
  · rw [boxCorner, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne', Prod.mk.eta, hq,
      e.left_inv hsD.1]
    simp [nearest, add_assoc, Prod.mk_zero_zero]

/-- An arc of the level pushed down which meets the box reaches an exit first. -/
theorem exists_exit_neg (hu : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 u)
    (ht : Touches z₀ e d u) : ∃ s i j k, IsExit z₀ e d u s i j k := by
  obtain ⟨s, i, j, k, hs, hi, hj, heq, hb⟩ := hS.neg.exists_exit (swap_arc hu)
    (by simpa [Touches, boxDisc_boxSwap] using ht)
  exact ⟨s, j, i, k, hs, hj, hi, heq, fun y hy => by simpa [boxDisc_boxSwap] using hb y hy⟩

/-- **An arc of the level pushed up through an exit runs inside the box** past the axis to the
exits with the same second sign. -/
theorem exists_inner (hw : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w) {i i' j : ℝ} (hi : |i| = 1)
    (hi' : |i'| = 1) (hj : |j| = 1) {k : ℤ} (h : boxCorner e d i j k ∈ w '' Icc (-1) 1) :
    ∃ T : Set (ℝ × ℝ), IsPreconnected T ∧ (i * d, j * d) ∈ T ∧ (i' * d, j * d) ∈ T ∧
      (0, j * √ε) ∈ T ∧ ∀ q ∈ T, sqRadius q ≤ 2 * d ^ 2 ∧ q.1 ^ 2 - q.2 ^ 2 ≤ 0 ∧
        -ε ≤ q.1 ^ 2 - q.2 ^ 2 ∧ e.symm q + (0, (k : ℝ)) ∈ w '' Icc (-1) 1 := by
  have hd := hS.box.pos
  have hε := hS.push_pos
  have hεd : ε ≤ d ^ 2 / 2 := hS.push_le
  set P := profile d
  set Q : ℝ → ℝ → ℝ × ℝ := fun c r =>
    (c * √((r - ε * P r) / 2), j * √((r + ε * P r) / 2))
  have hPnn : ∀ r, 0 ≤ P r := fun r => Real.smoothTransition.nonneg _
  have hεε : ε - ε * P ε = 0 := by
    rw [show P ε = 1 from profile_of_le hd hεd]
    ring
  have hmono : ∀ r ∈ Icc ε (2 * d ^ 2), 0 ≤ r - ε * P r := by
    intro r hr
    have hanti : MonotoneOn (fun r => r - ε * P r) (Icc ε (2 * d ^ 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (continuous_id.sub (continuous_const.mul (contDiff_profile d).continuous)).continuousOn
        (fun x _ => ((differentiableAt_id).sub (((contDiff_profile d).differentiable (by simp)
          x).const_mul ε)).differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [show deriv (fun r => r - ε * P r) x = 1 - ε * deriv P x from
        ((hasDerivAt_id x).sub ((((contDiff_profile d).differentiable (by simp)
          x).hasDerivAt).const_mul ε)).deriv]
      have h1 := hS.push_small x ⟨(hε.trans hx.1).le, hx.2.le⟩
      nlinarith [le_abs_self (deriv P x)]
    have := hanti (left_mem_Icc.2 (by nlinarith)) hr hr.1
    linarith
  have hQ : ∀ c : ℝ, |c| = 1 → ∀ r ∈ Icc ε (2 * d ^ 2),
      sqRadius (Q c r) = r ∧ (Q c r).1 ^ 2 - (Q c r).2 ^ 2 + ε * P r = 0 := by
    intro c hc r hr
    have hc2 : c ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hc)
    have hj2 : j ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hj)
    have h1 := hmono r hr
    have h2 : 0 ≤ (r + ε * P r) / 2 := by nlinarith [hPnn r, hr.1]
    simp only [Q, sqRadius, mul_pow, hc2, hj2, one_mul, Real.sq_sqrt h2,
      Real.sq_sqrt (div_nonneg h1 zero_le_two)]
    constructor <;> ring
  have hεI : ε ∈ Icc ε (2 * d ^ 2) := left_mem_Icc.2 (by nlinarith)
  have hend : ∀ c : ℝ, Q c (2 * d ^ 2) = (c * d, j * d) := fun c => by
    have h0 : P (2 * d ^ 2) = 0 := profile_of_ge hd (by nlinarith)
    simp only [Q, h0, mul_zero, sub_zero, add_zero]
    rw [show 2 * d ^ 2 / 2 = d ^ 2 by ring, Real.sqrt_sq hd.le]
  set T : Set (ℝ × ℝ) := Q i '' Icc ε (2 * d ^ 2) ∪ Q i' '' Icc ε (2 * d ^ 2)
  have hQc : ∀ c, Continuous (Q c) := fun c =>
    (continuous_const.mul ((continuous_id.sub (continuous_const.mul
      (contDiff_profile d).continuous)).div_const 2).sqrt).prodMk (continuous_const.mul
        ((continuous_id.add (continuous_const.mul (contDiff_profile d).continuous)).div_const
          2).sqrt)
  have hQε : ∀ c, Q c ε = (0, j * √((ε + ε * P ε) / 2)) := fun c => by
    simp [Q, hεε]
  have hT : IsPreconnected T := IsPreconnected.union (Q i ε) (mem_image_of_mem _ hεI)
    (by rw [hQε i, ← hQε i']; exact mem_image_of_mem _ hεI)
    (isPreconnected_Icc.image _ (hQc i).continuousOn)
    (isPreconnected_Icc.image _ (hQc i').continuousOn)
  have hTt : ∀ q ∈ T, q ∈ e.target ∧ ∃ r ∈ Icc ε (2 * d ^ 2), sqRadius q = r ∧
      q.1 ^ 2 - q.2 ^ 2 + ε * P r = 0 := by
    rintro q (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · obtain ⟨h1, h2⟩ := hQ i hi r hr
      exact ⟨hS.box.disc _ (by rw [h1]; nlinarith [hr.2]), r, hr, h1, h2⟩
    · obtain ⟨h1, h2⟩ := hQ i' hi' r hr
      exact ⟨hS.box.disc _ (by rw [h1]; nlinarith [hr.2]), r, hr, h1, h2⟩
  set S := (fun q => e.symm q + (0, (k : ℝ))) '' T
  have hSc : IsPreconnected S := hT.image _
    ((e.continuousOn_symm.mono fun q hq => (hTt q hq).1).add continuousOn_const)
  have hper : Periodic g ((0, 1) : ℝ × ℝ) := hS.period
  have hSsub : ∀ z ∈ S, |z.1| ≤ 1 ∧ boxPush g z₀ e d ε (g z₀) z = 0 := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hqt, r, -, hqr, heq⟩ := hTt q hq
    have hs := e.map_target hqt
    refine ⟨by simpa using (hS.box.inside _ hs).le, ?_⟩
    have h1 : g (e.symm q + (0, (k : ℝ))) = g (e.symm q) := by
      simpa using hper.zsmul k (e.symm q)
    simp only [boxPush, h1, boxBump, hS.box.nearest_eq hs k, indicator_of_mem hs,
      hS.box.height _ hs, e.right_inv hqt, hqr]
    simp only [P] at heq
    linarith
  have h2dI : 2 * d ^ 2 ∈ Icc ε (2 * d ^ 2) := right_mem_Icc.2 (by nlinarith)
  have hsub := hw.subset_image hS.regular hSc hSsub ⟨_, ⟨(i * d, j * d),
    Or.inl ⟨_, h2dI, hend i⟩, rfl⟩, h⟩
  refine ⟨T, hT, Or.inl ⟨_, h2dI, hend i⟩, Or.inr ⟨_, h2dI, hend i'⟩, Or.inl ⟨ε, hεI, ?_⟩,
    fun q hq => ?_⟩
  · rw [hQε, show P ε = 1 from profile_of_le hd hεd, mul_one, add_self_div_two]
  · obtain ⟨-, r, hr, hqr, heq⟩ := hTt q hq
    have h0 := mul_nonneg hε.le (hPnn r)
    have h1 := mul_le_of_le_one_right hε.le (show P r ≤ 1 from Real.smoothTransition.le_one _)
    exact ⟨hqr ▸ hr.2, by linarith, by linarith, hsub (mem_image_of_mem _ hq)⟩

/-- **An arc of the level pushed down through an exit runs inside the box** past the axis to the
exits with the same first sign. -/
theorem exists_inner_neg (hu : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 u) {i j j' : ℝ}
    (hi : |i| = 1) (hj : |j| = 1) (hj' : |j'| = 1) {k : ℤ}
    (h : boxCorner e d i j k ∈ u '' Icc (-1) 1) :
    ∃ T : Set (ℝ × ℝ), IsPreconnected T ∧ (i * d, j * d) ∈ T ∧ (i * d, j' * d) ∈ T ∧
      (i * √ε, 0) ∈ T ∧ ∀ q ∈ T, sqRadius q ≤ 2 * d ^ 2 ∧ 0 ≤ q.1 ^ 2 - q.2 ^ 2 ∧
        q.1 ^ 2 - q.2 ^ 2 ≤ ε ∧ e.symm q + (0, (k : ℝ)) ∈ u '' Icc (-1) 1 := by
  obtain ⟨T, hT, h1, h2, h3, hall⟩ := hS.neg.exists_inner (swap_arc hu) hj hj' hi h
  refine ⟨Prod.swap '' T, hT.image _ continuous_swap.continuousOn, ⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩,
    ⟨_, h3, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨a₁, a₂, a₃, a₄⟩ := hall q hq
  refine ⟨?_, by simp only [Prod.fst_swap, Prod.snd_swap]; linarith,
    by simp only [Prod.fst_swap, Prod.snd_swap]; linarith, a₄⟩
  simp only [sqRadius, Prod.fst_swap, Prod.snd_swap] at a₁ ⊢
  linarith

/-- **The level pushed up joins the two exits with one second sign.** -/
theorem partner_mem (hw : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w) {i i' j : ℝ} (hi : |i| = 1)
    (hi' : |i'| = 1) (hj : |j| = 1) {k : ℤ} (h : boxCorner e d i j k ∈ w '' Icc (-1) 1) :
    boxCorner e d i' j k ∈ w '' Icc (-1) 1 := by
  obtain ⟨T, -, -, h2, -, hall⟩ := hS.exists_inner hw hi hi' hj h
  exact (hall _ h2).2.2.2

/-- The level pushed down joins the two exits with one first sign. -/
theorem partner_mem_neg (hu : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 u) {i j j' : ℝ}
    (hi : |i| = 1) (hj : |j| = 1) (hj' : |j'| = 1) {k : ℤ}
    (h : boxCorner e d i j k ∈ u '' Icc (-1) 1) : boxCorner e d i j' k ∈ u '' Icc (-1) 1 :=
  hS.neg.partner_mem (swap_arc hu) hj hj' hi h

/-- An exit reached from the edge lies on an arc of a pushed level exactly with that point of the
edge. -/
theorem exit_mem_iff {δ η : ℝ} (hw : IsBandArc (boxPush g z₀ e d δ (g z₀)) 0 w) {s i j : ℝ}
    {k : ℤ} (hx : IsExit z₀ e d w s i j k)
    (hreg : IsRegularLevel (boxPush g z₀ e d η (g z₀)) 0)
    (hu : IsBandArc (boxPush g z₀ e d η (g z₀)) 0 u) :
    boxCorner e d i j k ∈ u '' Icc (-1) 1 ↔ w (-1) = u (-1) ∨ w (-1) = u 1 := by
  have hrim : sqRadius (e (nearest z₀ (w s))) = 2 * d ^ 2 := by
    rw [hx.eq]
    exact (hS.box.corner_spec hx.fst hx.snd k).2.2.2
  obtain ⟨hP, hsub⟩ := hS.box.piece_level hw hx.time hrim hx.before η
  have h1 : w (-1) ∈ w '' Icc (-1) s := mem_image_of_mem w (left_mem_Icc.2 hx.time.1.le)
  have h2 : boxCorner e d i j k ∈ w '' Icc (-1) s :=
    hx.eq ▸ mem_image_of_mem w (right_mem_Icc.2 hx.time.1.le)
  refine ⟨fun h => hu.eq_or_eq_of_edge (hu.subset_image hreg hP hsub ⟨_, h2, h⟩ h1) hw.start,
    fun h => hu.subset_image hreg hP hsub ⟨_, h1, ?_⟩ h2⟩
  rcases h with h | h <;> rw [h] <;> exact mem_image_of_mem u (by simp)

/-- Exits of one arc which come from an end which is no end of the other arc have the opposite
second sign to all exits on that arc. -/
theorem snd_eq_neg (hw : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w) {i j : ℝ} {k : ℤ}
    (hi : |i| = 1) (hj : |j| = 1) (h : boxCorner e d i j k ∈ w '' Icc (-1) 1)
    {v : ℝ → ℝ × ℝ} {δ : ℝ} (hv : IsBandArc (boxPush g z₀ e d δ (g z₀)) 0 v) {s i' j' : ℝ}
    {k' : ℤ} (hx : IsExit z₀ e d v s i' j' k')
    (hne : ∀ m : ℤ, w (-1) ≠ v (-1) + (0, (m : ℝ)) ∧ w 1 ≠ v (-1) + (0, (m : ℝ))) : j' = -j := by
  rcases abs_eq_abs.1 (hx.snd.trans hj.symm) with hjj | hjj
  · exfalso
    have hper : ∀ z, boxPush g z₀ e d δ (g z₀) (z + (0, 1)) = boxPush g z₀ e d δ (g z₀) z :=
      fun z => by
        have := boxBump_add_int z₀ e d z 1
        simp only [Int.cast_one] at this
        simp only [boxPush, hS.period, this]
    have hx' := hx.add_int (k - k')
    rw [add_sub_cancel] at hx'
    have hmem : boxCorner e d i' j' k ∈ w '' Icc (-1) 1 := hjj ▸ hS.partner_mem hw hi hx.fst hj h
    obtain ⟨hA, hB⟩ := hne (k - k')
    rcases (hS.exit_mem_iff (hv.add_int hper (k - k')) hx' hS.regular hw).1 hmem with h3 | h3
    exacts [hA h3.symm, hB h3.symm]
  · exact hjj

/-- Exits of one arc which come from an end which is no end of the other arc have the opposite
first sign to all exits on that arc. -/
theorem fst_eq_neg (hu : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 u) {i j : ℝ} {k : ℤ}
    (hi : |i| = 1) (hj : |j| = 1) (h : boxCorner e d i j k ∈ u '' Icc (-1) 1)
    {v : ℝ → ℝ × ℝ} (hv : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 v) {s i' j' : ℝ}
    {k' : ℤ} (hx : IsExit z₀ e d v s i' j' k')
    (hne : ∀ m : ℤ, u (-1) ≠ v (-1) + (0, (m : ℝ)) ∧ u 1 ≠ v (-1) + (0, (m : ℝ))) : i' = -i :=
  hS.neg.snd_eq_neg (swap_arc hu) hj hi h (δ := -ε)
    (hv.congr fun y hy => by simp [boxPush_boxSwap, hv.level y hy])
    ⟨hx.time, hx.snd, hx.fst, hx.eq, fun y hy => by simpa [boxDisc_boxSwap] using hx.before y hy⟩
    hne

/-- **An arc of each pushed level through the saddle box share an end.** -/
theorem exists_common_end (hw : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w)
    (hu : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 u) (htw : Touches z₀ e d w)
    (htu : Touches z₀ e d u) :
    ∃ (p q : ℝ) (m : ℤ), (p = -1 ∨ p = 1) ∧ (q = -1 ∨ q = 1) ∧ w p = u q + (0, (m : ℝ)) := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  obtain ⟨s, i, j, k, hx⟩ := hS.exists_exit hw htw
  obtain ⟨r, iB, jB, kB, hy⟩ := hS.exists_exit hw.reverse (touches_reverse htw)
  obtain ⟨s', i', j', k', hx'⟩ := hS.exists_exit_neg hu htu
  have hm : ∀ p q : ℝ, (p = -1 ∨ p = 1) → (q = -1 ∨ q = 1) → ∀ m : ℤ,
      w p ≠ u q + (0, (m : ℝ)) := fun p q hp hq m => hcon p q m hp hq
  have hm' : ∀ p q : ℝ, (p = -1 ∨ p = 1) → (q = -1 ∨ q = 1) → ∀ m : ℤ,
      u q ≠ w p + (0, (m : ℝ)) := fun p q hp hq m h => hm p q hp hq (-m) (by
    simp [h, add_assoc, Prod.mk_zero_zero])
  have hsI := Ioo_subset_Icc_self hx.time
  have hcw : boxCorner e d i j k ∈ w '' Icc (-1) 1 := ⟨s, hsI, hx.eq⟩
  have hcu : boxCorner e d i' j' k' ∈ u '' Icc (-1) 1 := ⟨s', Ioo_subset_Icc_self hx'.time, hx'.eq⟩
  have hrI : -r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.time.2], by linarith [hy.time.1]⟩
  have hbw : boxCorner e d iB jB kB ∈ w '' Icc (-1) 1 := ⟨-r, hrI, hy.eq⟩
  have e1 : j' = -j := hS.snd_eq_neg hw hx.fst hx.snd hcw hu hx' fun m =>
    ⟨hm _ _ (Or.inl rfl) (Or.inl rfl) m, hm _ _ (Or.inr rfl) (Or.inl rfl) m⟩
  have e2 : j' = -jB := hS.snd_eq_neg hw hy.fst hy.snd hbw hu hx' fun m =>
    ⟨hm _ _ (Or.inl rfl) (Or.inl rfl) m, hm _ _ (Or.inr rfl) (Or.inl rfl) m⟩
  have e3 : i = -i' := hS.fst_eq_neg hu hx'.fst hx'.snd hcu hw hx fun m =>
    ⟨hm' _ _ (Or.inl rfl) (Or.inl rfl) m, hm' _ _ (Or.inl rfl) (Or.inr rfl) m⟩
  have e4 : iB = -i' := hS.fst_eq_neg hu hx'.fst hx'.snd hcu hw.reverse hy fun m => by
    simp only [neg_neg]
    exact ⟨hm' _ _ (Or.inr rfl) (Or.inl rfl) m, hm' _ _ (Or.inr rfl) (Or.inr rfl) m⟩
  obtain rfl : iB = i := e4.trans e3.symm
  obtain rfl : jB = j := neg_inj.1 (e2.symm.trans e1)
  obtain rfl : kB = k := eq_of_corner_mem hw hbw hcw
  -- the first exit is the last, yet the arc holds its partner
  have hsr : s = -r := (hw.injOn s hsI (-r) hrI 0 (by
    simp [hx.eq, ← hy.eq, Prod.mk_zero_zero])).1
  obtain ⟨y, hyI, hye⟩ := hS.partner_mem hw hx.fst (by rw [abs_neg]; exact hx.fst : |(-iB)| = 1)
    hx.snd hcw
  have hspec := hS.box.corner_spec (by rw [abs_neg]; exact hx.fst : |(-iB)| = 1) hx.snd kB
  have hyD : w y ∈ boxDisc z₀ e (2 * d ^ 2) := by
    rw [hye]
    exact ⟨hspec.2.1 ▸ hspec.1, hspec.2.2.2.le⟩
  rcases lt_trichotomy y s with hlt | rfl | hgt
  · exact hx.before y ⟨hyI.1, hlt⟩ hyD
  · have h1 := (hS.box.corner_inj hx.fst hx.snd (by rw [abs_neg]; exact hx.fst) hx.snd
      (hx.eq.symm.trans hye)).1
    rcases (abs_eq zero_le_one).1 hx.fst with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
  · exact hy.before (-y) ⟨by linarith [hyI.2], by linarith⟩ (by simpa using hyD)

/-- **If the two arcs share just one end, the exits of their other ends are opposite.** -/
theorem exists_opposite (hw : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w)
    (hu : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 u) (htw : Touches z₀ e d w)
    (htu : Touches z₀ e d u) (heq : w 1 = u (-1))
    (hw0 : ∀ m : ℤ, u (-1) ≠ w (-1) + (0, (m : ℝ)) ∧ u 1 ≠ w (-1) + (0, (m : ℝ)))
    (hu1 : ∀ m : ℤ, w (-1) ≠ u 1 + (0, (m : ℝ)) ∧ w 1 ≠ u 1 + (0, (m : ℝ))) :
    ∃ (s r i j : ℝ) (k : ℤ), IsExit z₀ e d w s i j k ∧
      IsExit z₀ e d (fun y => u (-y)) r (-i) (-j) k := by
  obtain ⟨s, i, j, k, hx⟩ := hS.exists_exit hw htw
  obtain ⟨r, i', j', k', hy⟩ := hS.exists_exit_neg hu.reverse (touches_reverse htu)
  obtain ⟨q, iB, jB, kB, hz⟩ := hS.exists_exit hw.reverse (touches_reverse htw)
  have hcw : boxCorner e d i j k ∈ w '' Icc (-1) 1 := ⟨s, Ioo_subset_Icc_self hx.time, hx.eq⟩
  have hcu : boxCorner e d i' j' k' ∈ u '' Icc (-1) 1 :=
    ⟨-r, ⟨by linarith [hy.time.2], by linarith [hy.time.1]⟩, hy.eq⟩
  have hbw : boxCorner e d iB jB kB ∈ w '' Icc (-1) 1 :=
    ⟨-q, ⟨by linarith [hz.time.2], by linarith [hz.time.1]⟩, hz.eq⟩
  have hbu : boxCorner e d iB jB kB ∈ u '' Icc (-1) 1 :=
    (hS.exit_mem_iff hw.reverse hz hS.regular_neg hu).2 (Or.inl (by simpa using heq))
  have e1 : j' = -j := hS.snd_eq_neg hw hx.fst hx.snd hcw hu.reverse hy fun m => by
    simpa only [neg_neg] using hu1 m
  have e2 : j' = -jB := hS.snd_eq_neg hw hz.fst hz.snd hbw hu.reverse hy fun m => by
    simpa only [neg_neg] using hu1 m
  have e3 : i = -i' := hS.fst_eq_neg hu hy.fst hy.snd hcu hw hx hw0
  have e4 : i = -iB := hS.fst_eq_neg hu hz.fst hz.snd hbu hw hx hw0
  obtain rfl : jB = j := neg_inj.1 (e2.symm.trans e1)
  obtain rfl : iB = i' := neg_inj.1 (e4.symm.trans e3)
  have hk : kB = k := eq_of_corner_mem hw (hS.partner_mem hw hz.fst hx.fst hz.snd hbw) hcw
  have hk' : kB = k' := eq_of_corner_mem hu (hS.partner_mem_neg hu hz.fst hz.snd hy.snd hbu) hcu
  obtain rfl : k' = k := hk'.symm.trans hk
  refine ⟨s, r, i, jB, k', hx, ?_⟩
  rwa [show -i = iB by rw [e3, neg_neg], ← e1]

end IsPushedSaddle

end Manifold3.SeifertIsotopy.Thin
