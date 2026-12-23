/-
A mark on a tangle in a smooth family persists: near the time and the height of a mark at a
regular point of a level, the level of the mark reads as the same curls, and every other level
reads as one and the same sign word.
-/
import Canon.Lemmas.Tangle.MorseLevel
import Canon.Lemmas.Tangle.GraphDiagram

/-!
# A mark persists

A mark of a tangle diagram sits at a regular point of the height, alone over its point of the
plane, on a level all of whose other points are regular; the level reads as the curls of the
mark between the sign words on its left and on its right (`TangleB.IsMarkAt`).

* `TangleB.IsMarkAt.exists_eventually`: in a smooth family of tangles this persists. For the
  times and heights near a mark, the level of the mark reads as the same curls, and every
  other level is regular and reads as the sign word at both ends of these curls.

The proof cuts the window at the level of the mark into three windows, a narrow one around
the mark, which reads as one sign, and the windows on its left and on its right, and applies to
each of them the persistence of regular levels, `TangleB.IsLevelWord.eventually`.
-/

open Set Filter Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-! ### Cutting the level of a mark -/

/-- Finitely many numbers below `b` lie below a number strictly between `a` and `b`. -/
private theorem exists_between_forall_lt {α : Type*} (f : α → ℝ) (l : List α) {a b : ℝ}
    (hab : a < b) (h : ∀ j ∈ l, f j < b) : ∃ x, a < x ∧ x < b ∧ ∀ j ∈ l, f j < x := by
  induction l with
  | nil => exact ⟨(a + b) / 2, by linarith, by linarith, by simp⟩
  | cons j l ih =>
    obtain ⟨x, hax, hxb, hx⟩ := ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj')
    have hj := h j List.mem_cons_self
    have h1 := le_max_left x (f j)
    have h2 := le_max_right x (f j)
    have h3 := max_lt hxb hj
    refine ⟨(max x (f j) + b) / 2, by linarith, by linarith, fun j' hj' => ?_⟩
    rcases List.mem_cons.1 hj' with rfl | hj'
    · linarith
    · linarith [hx j' hj']

/-- Finitely many numbers above `a` lie above a number strictly between `a` and `b`. -/
private theorem exists_between_forall_gt {α : Type*} (f : α → ℝ) (l : List α) {a b : ℝ}
    (hab : a < b) (h : ∀ j ∈ l, a < f j) : ∃ x, a < x ∧ x < b ∧ ∀ j ∈ l, x < f j := by
  obtain ⟨x, h1, h2, h3⟩ := exists_between_forall_lt (fun j => -f j) l (neg_lt_neg hab)
    fun j hj => neg_lt_neg (h j hj)
  exact ⟨-x, by linarith, by linarith, fun j hj => by linarith [h3 j hj]⟩

/-- The level of a mark is cut into three windows: a window around the mark, which reads as
the sign of the marked strand, and the windows on its left and on its right, which read as the
sign words on the two sides of the curls of the mark. The whole level is regular. -/
theorem IsMarkAt.exists_windows {T : TangleB a c} {x₀ x₁ : ℝ} {m : Mark a c}
    {ws : List (Slab RibbonCat.sig)} (h : T.IsMarkAt x₀ x₁ (m.height T) m ws) :
    ∃ (L R : List Bool) (s : Bool) (xa xb : ℝ), x₀ < xa ∧ xa < (T.comp m.comp m.param).1 ∧
      (T.comp m.comp m.param).1 < xb ∧ xb < x₁ ∧ ws = twistSlabs m.mult s L R ∧
      T.IsLevelWord x₀ xa (m.height T) L ∧ T.IsLevelWord xa xb (m.height T) [s] ∧
      T.IsLevelWord xb x₁ (m.height T) R ∧ T.IsLevelWord x₀ x₁ (m.height T) (L ++ s :: R) := by
  obtain ⟨hclear, hdom, -, hx0, hx1, hv, halone, L, R, ⟨jsL, hLmem, hLpw, hLv, hLeq⟩,
    ⟨jsR, hRmem, hRpw, hRv, hReq⟩, hws⟩ := h
  have hJ := T.comp_mem_jets m.comp hdom
  obtain ⟨xa, h0a, ham, hxa⟩ := exists_between_forall_lt
    (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.1) jsL hx0 fun j hj => ((hLmem j).1 hj).2.2.2
  obtain ⟨xb, hmb, hb1, hxb⟩ := exists_between_forall_gt
    (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.1) jsR hx1 fun j hj => ((hRmem j).1 hj).2.2.1
  -- the points of the level: on the left, the marked point, on the right
  have hcls : ∀ j ∈ T.jets, j.1.2.2 = m.height T → x₀ < j.1.1 → j.1.1 < x₁ →
      (j ∈ jsL ∧ j.1.1 < xa) ∨ j = (T.comp m.comp m.param, deriv (T.comp m.comp) m.param) ∨
        (j ∈ jsR ∧ xb < j.1.1) := by
    intro j hj hjz hj0 hj1
    rcases lt_trichotomy j.1.1 (T.comp m.comp m.param).1 with hlt | heq | hgt
    · have hjL : j ∈ jsL := (hLmem j).2 ⟨hj, hjz, hj0, hlt⟩
      exact Or.inl ⟨hjL, hxa j hjL⟩
    · have h1 : j.1 = T.comp m.comp m.param := halone j hj (Prod.ext heq hjz)
      exact Or.inr (Or.inl (Prod.ext h1 (snd_eq_of_mem_jets hj hJ h1)))
    · have hjR : j ∈ jsR := (hRmem j).2 ⟨hj, hjz, hgt, hj1⟩
      exact Or.inr (Or.inr ⟨hjR, hxb j hjR⟩)
  have hclsa : ∀ j ∈ T.jets, j.1.2.2 = m.height T → j.1.1 ≠ xa := by
    intro j hj hjz hja
    rcases hcls j hj hjz (hja ▸ h0a) (hja ▸ ham.trans hx1) with h | h | h
    · exact h.2.ne hja
    · rw [h] at hja
      exact ham.ne' hja
    · exact (ham.trans (hmb.trans h.2)).ne' hja
  have hclsb : ∀ j ∈ T.jets, j.1.2.2 = m.height T → j.1.1 ≠ xb := by
    intro j hj hjz hjb
    rcases hcls j hj hjz (hjb ▸ hx0.trans hmb) (hjb ▸ hb1) with h | h | h
    · exact (h.2.trans (ham.trans hmb)).ne hjb
    · rw [h] at hjb
      exact hmb.ne hjb
    · exact h.2.ne' hjb
  refine ⟨L, R, decide ((deriv (T.comp m.comp) m.param).2.2 < 0), xa, xb, h0a, ham, hmb, hb1,
    hws, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun j hj hjz => ⟨(hclear j hj hjz).1, hclsa j hj hjz⟩, jsL,
      fun j => ⟨fun hj => ?_, fun hj => ?_⟩, hLpw, hLv, hLeq⟩
    · obtain ⟨h1, h2, h3, -⟩ := (hLmem j).1 hj
      exact ⟨h1, h2, h3, hxa j hj⟩
    · exact (hLmem j).2 ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.trans ham⟩
  · refine ⟨fun j hj hjz => ⟨hclsa j hj hjz, hclsb j hj hjz⟩,
      [(T.comp m.comp m.param, deriv (T.comp m.comp) m.param)],
      fun j => ⟨fun hj => ?_, fun hj => ?_⟩, List.pairwise_singleton _ _, ?_, rfl⟩
    · rw [List.mem_singleton.1 hj]
      exact ⟨hJ, rfl, ham, hmb⟩
    · rcases hcls j hj.1 hj.2.1 (h0a.trans hj.2.2.1) (hj.2.2.2.trans hb1) with h | h | h
      · exact absurd h.2 (not_lt.2 hj.2.2.1.le)
      · exact List.mem_singleton.2 h
      · exact absurd h.2 (not_lt.2 hj.2.2.2.le)
    · intro j hj
      rw [List.mem_singleton.1 hj]
      exact hv
  · refine ⟨fun j hj hjz => ⟨hclsb j hj hjz, (hclear j hj hjz).2⟩, jsR,
      fun j => ⟨fun hj => ?_, fun hj => ?_⟩, hRpw, hRv, hReq⟩
    · obtain ⟨h1, h2, -, h4⟩ := (hRmem j).1 hj
      exact ⟨h1, h2, hxb j hj, h4⟩
    · exact (hRmem j).2 ⟨hj.1, hj.2.1, hmb.trans hj.2.2.1, hj.2.2.2⟩
  · refine ⟨hclear, jsL ++ (T.comp m.comp m.param, deriv (T.comp m.comp) m.param) :: jsR,
      fun j => ⟨fun hj => ?_, fun hj => ?_⟩, ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨h1, h2, h3, h4⟩ := (hLmem j).1 hj
        exact ⟨h1, h2, h3, h4.trans hx1⟩
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact ⟨hJ, rfl, hx0, hx1⟩
        · obtain ⟨h1, h2, h3, h4⟩ := (hRmem j).1 hj
          exact ⟨h1, h2, hx0.trans h3, h4⟩
    · rcases hcls j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 with h | h | h
      · exact List.mem_append_left _ h.1
      · exact List.mem_append_right _ (List.mem_cons.2 (Or.inl h))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h.1)
    · refine List.pairwise_append.2 ⟨hLpw, List.pairwise_cons.2
        ⟨fun j hj => ((hRmem j).1 hj).2.2.1, hRpw⟩, fun j hj j' hj' => ?_⟩
      have hjm := ((hLmem j).1 hj).2.2.2
      rcases List.mem_cons.1 hj' with rfl | hj'
      · exact hjm
      · exact hjm.trans ((hRmem j').1 hj').2.2.1
    · intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · exact hLv j hj
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact hv
        · exact hRv j hj
    · rw [hLeq, hReq]
      simp [jetSigns]

/-- Conversely, a point of a component that lies in a window reading as one sign, between a
window on its left and a window on its right at the same height, is a mark whose level reads as
its curls between the words of these two windows. -/
theorem isMarkAt_of_windows {T : TangleB a c} {x₀ xa xb x₁ z : ℝ} {m : Mark a c}
    {L R : List Bool} {s : Bool} (hdom : m.param ∈ familyDomain (a := a) (c := c) m.comp)
    (hz : m.height T = z) (h0 : x₀ < xa) (ha : xa < (T.comp m.comp m.param).1)
    (hb : (T.comp m.comp m.param).1 < xb) (h1 : xb < x₁) (hA : T.IsLevelWord x₀ xa z L)
    (hM : T.IsLevelWord xa xb z [s]) (hB : T.IsLevelWord xb x₁ z R) :
    T.IsMarkAt x₀ x₁ z m (twistSlabs m.mult s L R) := by
  have hJ := T.comp_mem_jets m.comp hdom
  obtain ⟨jsM, hMmem, -, hMv, hMeq⟩ := hM.2
  obtain ⟨jsA, hAmem, hApw, hAv, hAeq⟩ := hA.2
  obtain ⟨jsB, hBmem, hBpw, hBv, hBeq⟩ := hB.2
  have hJM : (T.comp m.comp m.param, deriv (T.comp m.comp) m.param) ∈ jsM :=
    (hMmem _).2 ⟨hJ, hz, ha, hb⟩
  obtain ⟨j₀, rfl⟩ : ∃ j₀, jsM = [j₀] := by
    refine List.length_eq_one_iff.1 ?_
    have := congrArg List.length hMeq
    simpa [jetSigns] using this.symm
  have hj₀ : (T.comp m.comp m.param, deriv (T.comp m.comp) m.param) = j₀ :=
    List.mem_singleton.1 hJM
  -- the only point of the level in the middle window is the marked point
  have hkey : ∀ j ∈ T.jets, j.1.2.2 = z → xa < j.1.1 → j.1.1 < xb →
      j = (T.comp m.comp m.param, deriv (T.comp m.comp) m.param) := by
    intro j hj hjz h2 h3
    rw [hj₀]
    exact List.mem_singleton.1 ((hMmem j).2 ⟨hj, hjz, h2, h3⟩)
  have hs : s = decide ((deriv (T.comp m.comp) m.param).2.2 < 0) := by
    rw [← hj₀] at hMeq
    simpa [jetSigns] using hMeq
  refine ⟨fun j hj hjz => ⟨(hA.1 j hj hjz).1, (hB.1 j hj hjz).2⟩, hdom, hz, h0.trans ha,
    hb.trans h1, hMv _ hJM, fun j hj hpr => ?_, L, R, ?_, ?_, by rw [hs]⟩
  · have hjx : j.1.1 = (T.comp m.comp m.param).1 := (Prod.ext_iff.1 hpr).1
    have hjz : j.1.2.2 = z := ((Prod.ext_iff.1 hpr).2).trans hz
    rw [hkey j hj hjz (hjx ▸ ha) (hjx ▸ hb)]
  · refine ⟨jsA, fun j => ⟨fun hj => ?_, fun hj => ?_⟩, hApw, hAv, hAeq⟩
    · obtain ⟨h2, h3, h4, h5⟩ := (hAmem j).1 hj
      exact ⟨h2, h3, h4, h5.trans ha⟩
    · obtain ⟨h2, h3, h4, h5⟩ := hj
      refine (hAmem j).2 ⟨h2, h3, h4, ?_⟩
      by_contra hlt
      have hgt : xa < j.1.1 := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm (hA.1 j h2 h3).2)
      rw [hkey j h2 h3 hgt (h5.trans hb)] at h5
      exact lt_irrefl _ h5
  · refine ⟨jsB, fun j => ⟨fun hj => ?_, fun hj => ?_⟩, hBpw, hBv, hBeq⟩
    · obtain ⟨h2, h3, h4, h5⟩ := (hBmem j).1 hj
      exact ⟨h2, h3, hb.trans h4, h5⟩
    · obtain ⟨h2, h3, h4, h5⟩ := hj
      refine (hBmem j).2 ⟨h2, h3, ?_, h5⟩
      by_contra hlt
      have hgt : j.1.1 < xb := lt_of_le_of_ne (not_lt.1 hlt) (hB.1 j h2 h3).1
      rw [hkey j h2 h3 (ha.trans h4) hgt] at h4
      exact lt_irrefl _ h4

/-! ### A mark persists -/

/-- The point of a component at a fixed parameter moves continuously in a smooth family of
tangles. -/
private theorem IsSmoothFamily.continuous_comp_param {G : ℝ → TangleB a c}
    (hG : IsSmoothFamily G) (κ : Fin a ⊕ Fin c) (t : ℝ) :
    Continuous fun u : ℝ => (G u).comp κ t := by
  rcases κ with i | j
  · exact (hG.2.2.1 i).continuous.comp (continuous_id.prodMk continuous_const)
  · exact (hG.2.2.2 j).continuous.comp (continuous_id.prodMk continuous_const)

/-- **A mark persists** in a smooth family of tangles. If at the time `e` the level of the
mark `m` reads in a window as the slabs `ws`, the curls of the mark, then these slabs lead
from a sign word `l` back to it, and for all times and heights near `e` and the height of the
mark at this time: the level of the mark still reads as `ws`, and every other level is
regular and reads as `l`. -/
theorem IsMarkAt.exists_eventually {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e x₀ x₁ : ℝ} {m : Mark a c} {ws : List (Slab RibbonCat.sig)}
    (h : (G e).IsMarkAt x₀ x₁ (m.height (G e)) m ws)
    (hz : 0 < m.height (G e) ∧ m.height (G e) < (G e).height) :
    ∃ l : List Bool, IsPath l ws l ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (e, m.height (G e)),
      (p.2 = m.height (G p.1) → (G p.1).IsMarkAt x₀ x₁ p.2 m ws) ∧
      (p.2 ≠ m.height (G p.1) → (G p.1).IsLevelWord x₀ x₁ p.2 l) := by
  have hdom := h.2.1
  obtain ⟨L, R, s, xa, xb, h0a, ham, hmb, hb1, rfl, hA, hM, hB, hW⟩ := h.exists_windows
  refine ⟨L ++ s :: R, isPath_twistSlabs _ s L R, ?_⟩
  have hx : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, m.height (G e)),
      ((G p.1).comp m.comp m.param).1 ∈ Ioo xa xb :=
    (continuous_fst.comp ((hG.continuous_comp_param m.comp m.param).comp
      continuous_fst)).continuousAt.eventually_mem (Ioo_mem_nhds ham hmb)
  have hI : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, m.height (G e)), p.2 ∈ Icc 0 (G e).height :=
    continuous_snd.continuousAt.eventually_mem (Icc_mem_nhds hz.1 hz.2)
  filter_upwards [hx, hI, IsLevelWord.eventually hG hA, IsLevelWord.eventually hG hM,
    IsLevelWord.eventually hG hB, IsLevelWord.eventually hG hW] with p hp hpI hA' hM' hB' hW'
  exact ⟨fun hpz => isMarkAt_of_windows hdom hpz.symm h0a hp.1 hp.2 hb1 (hA' hpI) (hM' hpI)
    (hB' hpI), fun _ => hW' hpI⟩

end TangleB
