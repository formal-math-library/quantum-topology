import Canon.Models.TangleStacking.SegmentFix

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- Near the bottom plane a point of the tangle lies over the row of bottom slots, in the front
plane `y = 0`. -/
theorem inRow_of_low {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε) (hε : ε ≤ 1 / 2)
    (x : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) (hx : (T.toFun x).2.2 < ε) :
    InRow T.source.length (T.toFun x).1 ∧ (T.toFun x).2.1 = 0 := by
  obtain ⟨b, e, t, s, hte, rfl⟩ := hT.2.2 x (Or.inl hx)
  have hb := hT.2.1 b e t s hte
  rcases hs : T.slot (b, e) with k | k
  · simp only [hs] at hb
    rw [hb]
    exact ⟨⟨k, ribbonEnd_fst_mem k _ _ s⟩, rfl⟩
  · simp only [hs] at hb
    rw [hb] at hx
    have : (ribbonEnd k e (1 - |(t : ℝ) - (if e then 1 else 0)|) s).2.2 =
        1 - |(t : ℝ) - (if e then 1 else 0)| := rfl
    rw [this] at hx
    exfalso
    linarith

/-- Near the top plane a point of the tangle lies over the row of top slots, in the front plane
`y = 0`. -/
theorem inRow_of_high {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε) (hε : ε ≤ 1 / 2)
    (x : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) (hx : 1 - ε < (T.toFun x).2.2) :
    InRow T.target.length (T.toFun x).1 ∧ (T.toFun x).2.1 = 0 := by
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
    exact ⟨⟨k, ribbonEnd_fst_mem k _ _ s⟩, rfl⟩

/-- The side parameter that puts the point `x₁` of the segment over slot `k` on the end
`ribbonEnd k d h ·`. -/
def sideAt (k : ℕ) (d : Bool) (x₁ : ℝ) : ℝ :=
  if d then 1 / 2 + 2 * (x₁ - k) else 1 / 2 - 2 * (x₁ - k)

/-- The side parameter of a point of the segment lies in `[0, 1]`. -/
theorem sideAt_mem {k : ℕ} (d : Bool) {x₁ : ℝ} (hx : InSeg k x₁) : sideAt k d x₁ ∈ I := by
  have h1 := hx.1
  have h2 := hx.2
  cases d
  · simp only [sideAt, Bool.false_eq_true, if_false]
    constructor <;> linarith
  · simp only [sideAt, if_true]
    constructor <;> linarith

/-- The end `ribbonEnd k d h ·` passes through `(x₁, 0, h)` at the side parameter `sideAt`. -/
theorem ribbonEnd_sideAt {k : ℕ} (d : Bool) {x₁ : ℝ} (hx : InSeg k x₁) (h : ℝ) :
    ribbonEnd k d h ⟨sideAt k d x₁, sideAt_mem d hx⟩ = (x₁, 0, h) := by
  cases d
  · simp only [ribbonEnd, sideAt, Bool.false_eq_true, if_false]
    ext <;> simp
  · simp only [ribbonEnd, sideAt, if_true]
    ext <;> simp

/-- Near the bottom plane every point of the row of bottom slots is a point of the tangle. -/
theorem exists_of_low {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε) (hε : ε ≤ 1 / 2)
    (k : Fin T.source.length) {x₁ h : ℝ} (hx : InSeg k x₁) (h0 : 0 ≤ h) (hh : h < ε) :
    ∃ x, T.toFun x = (x₁, 0, h) := by
  obtain ⟨⟨b, e⟩, hbe⟩ : ∃ be, T.slot be = .inl k := ⟨_, T.slot.apply_symm_apply _⟩
  have hh1 : h ≤ 1 := by linarith
  cases e
  · set t : I := ⟨h, h0, hh1⟩
    have ht : |(t : ℝ) - (if false then 1 else 0)| = h := by
      simp only [Bool.false_eq_true, if_false, sub_zero, t]
      exact abs_of_nonneg h0
    have hb := hT.2.1 b false t ⟨_, sideAt_mem true hx⟩ (by rw [ht]; exact hh)
    simp only [hbe] at hb
    refine ⟨.inl (b, t, ⟨_, sideAt_mem true hx⟩), ?_⟩
    rw [hb, ht]
    exact ribbonEnd_sideAt true hx h
  · set t : I := ⟨1 - h, by linarith, by linarith⟩
    have ht : |(t : ℝ) - (if true then 1 else 0)| = h := by
      simp only [if_true, t]
      rw [show 1 - h - 1 = -h by ring, abs_neg]
      exact abs_of_nonneg h0
    have hb := hT.2.1 b true t ⟨_, sideAt_mem false hx⟩ (by rw [ht]; exact hh)
    simp only [hbe] at hb
    refine ⟨.inl (b, t, ⟨_, sideAt_mem false hx⟩), ?_⟩
    rw [hb]
    have ht2 : |(t : ℝ) - (if True then 1 else 0)| = h := by simpa using ht
    rw [ht2]
    exact ribbonEnd_sideAt false hx h

/-- Near the top plane every point of the row of top slots is a point of the tangle. -/
theorem exists_of_high {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε) (hε : ε ≤ 1 / 2)
    (k : Fin T.target.length) {x₁ h : ℝ} (hx : InSeg k x₁) (hh : 1 - ε < h) (h1 : h ≤ 1) :
    ∃ x, T.toFun x = (x₁, 0, h) := by
  obtain ⟨⟨b, e⟩, hbe⟩ : ∃ be, T.slot be = .inr k := ⟨_, T.slot.apply_symm_apply _⟩
  have h0 : 0 ≤ h := by linarith
  cases e
  · set t : I := ⟨1 - h, by linarith, by linarith⟩
    have ht : |(t : ℝ) - (if false then 1 else 0)| = 1 - h := by
      simp only [Bool.false_eq_true, if_false, sub_zero, t]
      exact abs_of_nonneg (by linarith)
    have hb := hT.2.1 b false t ⟨_, sideAt_mem false hx⟩ (by rw [ht]; linarith)
    simp only [hbe] at hb
    refine ⟨.inl (b, t, ⟨_, sideAt_mem false hx⟩), ?_⟩
    rw [hb, ht, show 1 - (1 - h) = h by ring]
    exact ribbonEnd_sideAt false hx h
  · set t : I := ⟨h, h0, h1⟩
    have ht : |(t : ℝ) - (if true then 1 else 0)| = 1 - h := by
      simp only [if_true, t]
      rw [abs_of_nonpos (by linarith)]
      ring
    have hb := hT.2.1 b true t ⟨_, sideAt_mem true hx⟩ (by rw [ht]; linarith)
    simp only [hbe] at hb
    refine ⟨.inl (b, t, ⟨_, sideAt_mem true hx⟩), ?_⟩
    rw [hb]
    have ht2 : |(t : ℝ) - (if True then 1 else 0)| = 1 - h := by simpa using ht
    rw [ht2, show 1 - (1 - h) = h by ring]
    exact ribbonEnd_sideAt true hx h

end TangleStacking
