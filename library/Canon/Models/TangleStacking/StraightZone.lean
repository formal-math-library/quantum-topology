import Canon.Topology.Knot.RibbonTangle.Core
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The clause `straight` of a ribbon tangle at the width `ε`. -/
def StraightAt (T : RibbonTangle Lab) (ε : ℝ) : Prop :=
  0 < ε ∧
    (∀ (b : Fin T.bands) (e : Bool) (t s : I), |(t : ℝ) - (if e then 1 else 0)| < ε →
      match T.slot (b, e) with
      | .inl k => T.toFun (.inl (b, t, s)) =
          ribbonEnd k (!e) |(t : ℝ) - (if e then 1 else 0)| s
      | .inr k => T.toFun (.inl (b, t, s)) =
          ribbonEnd k e (1 - |(t : ℝ) - (if e then 1 else 0)|) s) ∧
    ∀ x, ((T.toFun x).2.2 < ε ∨ 1 - ε < (T.toFun x).2.2) →
      ∃ (b : Fin T.bands) (e : Bool) (t s : I),
        |(t : ℝ) - (if e then 1 else 0)| < ε ∧ x = .inl (b, t, s)

/-- Every ribbon tangle is straight at some width. -/
theorem exists_straightAt (T : RibbonTangle Lab) : ∃ ε, StraightAt T ε := by
  obtain ⟨ε, h0, h1, h2⟩ := T.straight
  refine ⟨ε, h0, fun b e t s h => ?_, h2⟩
  have hb := h1 b e t s h
  rcases hs : T.slot (b, e) with k | k <;> simp only [hs] at hb ⊢ <;> exact hb

/-- The parameter distances of `t` from the two ends of a band add up to one. -/
theorem abs_sub_not (t : I) (e : Bool) :
    |(t : ℝ) - (if (!e) then 1 else 0)| = 1 - |(t : ℝ) - (if e then 1 else 0)| := by
  have h0 := t.2.1
  have h1 := t.2.2
  have k1 : |(t : ℝ) - 1| = 1 - t := by rw [abs_of_nonpos (by linarith)]; ring
  have k0 : |(t : ℝ) - 0| = t := by rw [sub_zero, abs_of_nonneg h0]
  cases e
  · show |(t : ℝ) - 1| = 1 - |(t : ℝ) - 0|
    rw [k1, k0]
  · show |(t : ℝ) - 0| = 1 - |(t : ℝ) - 1|
    rw [k1, k0]
    ring

/-- Near an end, the height of a band point is its parameter distance from the end (a bottom
slot) or one minus it (a top slot). -/
theorem height_of_near {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε) {b : Fin T.bands}
    {e : Bool} {t s : I} (h : |(t : ℝ) - (if e then 1 else 0)| < ε) :
    (T.toFun (.inl (b, t, s))).2.2 = |(t : ℝ) - (if e then 1 else 0)| ∨
      (T.toFun (.inl (b, t, s))).2.2 = 1 - |(t : ℝ) - (if e then 1 else 0)| := by
  have hb := hT.2.1 b e t s h
  rcases hs : T.slot (b, e) with k | k
  · simp only [hs] at hb
    left
    rw [hb]
    rfl
  · simp only [hs] at hb
    right
    rw [hb]
    rfl

/-- The clause `straight` at the width `ε` gives it at every smaller positive width. -/
theorem StraightAt.mono {T : RibbonTangle Lab} {ε δ : ℝ} (hT : StraightAt T ε) (hδ : 0 < δ)
    (hle : δ ≤ ε) : StraightAt T δ := by
  refine ⟨hδ, fun b e t s h => hT.2.1 b e t s (lt_of_lt_of_le h hle), fun x hx => ?_⟩
  have hx' : (T.toFun x).2.2 < ε ∨ 1 - ε < (T.toFun x).2.2 := by
    rcases hx with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  obtain ⟨b, e, t, s, hte, rfl⟩ := hT.2.2 x hx'
  have hc := abs_sub_not t e
  rcases height_of_near hT hte with hh | hh <;> rw [hh] at hx <;> rcases hx with hx | hx
  · exact ⟨b, e, t, s, hx, rfl⟩
  · exact ⟨b, !e, t, s, by rw [hc]; linarith, rfl⟩
  · exact ⟨b, !e, t, s, by rw [hc]; linarith, rfl⟩
  · exact ⟨b, e, t, s, by linarith, rfl⟩

/-- The horizontal coordinate of an end segment over slot `k` lies within `¼` of `k`. -/
theorem ribbonEnd_fst_mem (k : ℕ) (d : Bool) (h : ℝ) (s : I) :
    (k : ℝ) - 1 / 4 ≤ (ribbonEnd k d h s).1 ∧ (ribbonEnd k d h s).1 ≤ (k : ℝ) + 1 / 4 := by
  have h0 := s.2.1
  have h1 := s.2.2
  simp only [ribbonEnd]
  cases d
  · simp only [Bool.false_eq_true, if_false]
    constructor <;> linarith
  · simp only [if_true]
    constructor <;> linarith

/-- Near the bottom plane a ribbon tangle lies over its bottom slots:
`-¼ ≤ x ≤ n - ¾` for `n` bottom slots. -/
theorem bottom_fst_mem {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε) (hε : ε ≤ 1 / 2)
    (x : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) (hx : (T.toFun x).2.2 < ε) :
    -1 / 4 ≤ (T.toFun x).1 ∧ (T.toFun x).1 ≤ (T.source.length : ℝ) - 3 / 4 := by
  obtain ⟨b, e, t, s, hte, rfl⟩ := hT.2.2 x (Or.inl hx)
  have hb := hT.2.1 b e t s hte
  rcases hs : T.slot (b, e) with k | k
  · simp only [hs] at hb
    rw [hb]
    have hk : (k : ℝ) + 1 ≤ T.source.length := by exact_mod_cast k.2
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have := ribbonEnd_fst_mem k (!e) |(t : ℝ) - (if e then 1 else 0)| s
    constructor <;> linarith [this.1, this.2]
  · simp only [hs] at hb
    rw [hb] at hx
    have : (ribbonEnd k e (1 - |(t : ℝ) - (if e then 1 else 0)|) s).2.2 =
        1 - |(t : ℝ) - (if e then 1 else 0)| := rfl
    rw [this] at hx
    exfalso
    linarith

/-- Near the top plane a ribbon tangle lies over its top slots: `-¼ ≤ x ≤ m - ¾` for `m` top
slots. -/
theorem top_fst_mem {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε) (hε : ε ≤ 1 / 2)
    (x : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) (hx : 1 - ε < (T.toFun x).2.2) :
    -1 / 4 ≤ (T.toFun x).1 ∧ (T.toFun x).1 ≤ (T.target.length : ℝ) - 3 / 4 := by
  obtain ⟨b, e, t, s, hte, rfl⟩ := hT.2.2 x (Or.inr hx)
  have hb := hT.2.1 b e t s hte
  rcases hs : T.slot (b, e) with k | k
  · simp only [hs] at hb
    rw [hb] at hx
    have : (ribbonEnd k (!e) |(t : ℝ) - (if e then 1 else 0)| s).2.2 =
        |(t : ℝ) - (if e then 1 else 0)| := rfl
    rw [this] at hx
    exfalso
    linarith
  · simp only [hs] at hb
    rw [hb]
    have hk : (k : ℝ) + 1 ≤ T.target.length := by exact_mod_cast k.2
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have := ribbonEnd_fst_mem k e (1 - |(t : ℝ) - (if e then 1 else 0)|) s
    constructor <;> linarith [this.1, this.2]

/-- A ribbon tangle is bounded in the horizontal direction. -/
theorem exists_abs_fst_le (T : RibbonTangle Lab) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, |(T.toFun x).1| ≤ R := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x => (T.toFun x).1) (continuous_fst.comp T.toFun.continuous).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have := hC x (mem_univ _)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- The smooth cutoff `σ_δ`: one below `δ`, zero above `2δ`. -/
def cutoff (δ h : ℝ) : ℝ := Real.smoothTransition ((2 * δ - h) / δ)

/-- The cutoff is smooth. -/
theorem contDiff_cutoff (δ : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutoff δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)

/-- The cutoff is one below `δ`. -/
theorem cutoff_of_le {δ h : ℝ} (hδ : 0 < δ) (hh : h ≤ δ) : cutoff δ h = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith)

/-- The cutoff is zero above `2δ`. -/
theorem cutoff_of_ge {δ h : ℝ} (hδ : 0 < δ) (hh : 2 * δ ≤ h) : cutoff δ h = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

/-- The cutoff is nonnegative. -/
theorem cutoff_nonneg (δ h : ℝ) : 0 ≤ cutoff δ h := Real.smoothTransition.nonneg _

/-- The cutoff is at most one. -/
theorem cutoff_le_one (δ h : ℝ) : cutoff δ h ≤ 1 := Real.smoothTransition.le_one _

end TangleStacking
