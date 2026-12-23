import Canon.Models.TangleStacking.CoverCriterion

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The change of the distance `d` from a band end under the height map `g`: the height is `d` at a
bottom end and `1 - d` at a top end. -/
def endShift (g : ℝ → ℝ) (top : Bool) (d : ℝ) : ℝ := if top then 1 - g (1 - d) else g d

section Shift

variable {g : ℝ → ℝ} {δ : ℝ} (hg : Monotone g) (hg0 : g 0 = 0) (hg1 : g 1 = 1)
  (hid : ∀ h ∈ Icc δ (1 - δ), g h = h)

include hg in
/-- The end shift is monotone. -/
theorem endShift_mono (top : Bool) : Monotone (endShift g top) := by
  intro x y hxy
  cases top
  · exact hg hxy
  · simp only [endShift, if_true]
    have := hg (show 1 - y ≤ 1 - x by linarith)
    linarith

include hid in
/-- The end shift is the identity on `[δ, 1 - δ]`. -/
theorem endShift_mid (top : Bool) {d : ℝ} (hd : d ∈ Icc δ (1 - δ)) : endShift g top d = d := by
  cases top
  · exact hid d hd
  · simp only [endShift, if_true]
    rw [hid (1 - d) ⟨by linarith [hd.2], by linarith [hd.1]⟩]
    ring

include hg0 hg1 in
/-- The end shift fixes `0`. -/
theorem endShift_zero (top : Bool) : endShift g top 0 = 0 := by
  cases top
  · exact hg0
  · simp [endShift, hg1]

include hg0 hg1 in
/-- The end shift fixes `1`. -/
theorem endShift_one (top : Bool) : endShift g top 1 = 1 := by
  cases top
  · exact hg1
  · simp [endShift, hg0]

end Shift

/-- The reparametrisation of the band `b` of `T`: the end shift of its end `t = 0` on `t ≤ ½` and
the mirrored end shift of its end `t = 1` on `t ≥ ½`. -/
def bandShift (T : RibbonTangle Lab) (g : ℝ → ℝ) (b : Fin T.bands) (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then endShift g (T.slot (b, false)).isRight t
  else 1 - endShift g (T.slot (b, true)).isRight (1 - t)

/-- Away from the straight zones a tangle keeps its height in `[ε, 1 - ε]`. -/
theorem height_mem_of_far (T : RibbonTangle Lab) {ε : ℝ} (hT' : StraightAt T ε)
    (x : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I))
    (hx : ∀ (b' : Fin T.bands) (e : Bool) (t s : I), x = .inl (b', t, s) →
      ε ≤ |(t : ℝ) - (if e then 1 else 0)|) :
    (T.toFun x).2.2 ∈ Icc ε (1 - ε) := by
  by_contra hne
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hne
  obtain ⟨b', e, t, s, hte, rfl⟩ := hT'.2.2 x (hne.imp id (by intro h; linarith))
  exact absurd hte (not_lt.2 (hx b' e t s rfl))

section Band

variable (T : RibbonTangle Lab) {g : ℝ → ℝ} {δ : ℝ} (hδ : δ ≤ 1 / 2) (hg : Monotone g)
  (hgc : Continuous g) (hg0 : g 0 = 0) (hg1 : g 1 = 1) (hid : ∀ h ∈ Icc δ (1 - δ), g h = h)
  (b : Fin T.bands)

include hδ hg hg0 hg1 hid

/-- The band reparametrisation is monotone. -/
theorem bandShift_mono : Monotone (bandShift T g b) := by
  intro x y hxy
  have m0 := endShift_mono hg (T.slot (b, false)).isRight
  have m1 := endShift_mono hg (T.slot (b, true)).isRight
  have e0 := endShift_mid hid (T.slot (b, false)).isRight
    (show (1 / 2 : ℝ) ∈ Icc δ (1 - δ) from ⟨hδ, by linarith⟩)
  have e1 := endShift_mid hid (T.slot (b, true)).isRight
    (show (1 / 2 : ℝ) ∈ Icc δ (1 - δ) from ⟨hδ, by linarith⟩)
  unfold bandShift
  split_ifs with hx hy hy
  · exact m0 hxy
  · have := m0 hx
    have := m1 (show 1 - y ≤ 1 / 2 by linarith)
    linarith
  · linarith
  · have := m1 (show 1 - y ≤ 1 - x by linarith)
    linarith

/-- The band reparametrisation fixes `0`. -/
theorem bandShift_zero : bandShift T g b 0 = 0 := by
  unfold bandShift
  rw [if_pos (by norm_num)]
  exact endShift_zero hg0 hg1 _

/-- The band reparametrisation fixes `1`. -/
theorem bandShift_one : bandShift T g b 1 = 1 := by
  unfold bandShift
  rw [if_neg (by norm_num), sub_self, endShift_zero hg0 hg1]
  ring

/-- The band reparametrisation maps `[0, 1]` into itself. -/
theorem bandShift_mem (t : I) : bandShift T g b t ∈ Icc (0 : ℝ) 1 := by
  have m := bandShift_mono T hδ hg hg0 hg1 hid b
  constructor
  · rw [← bandShift_zero T hδ hg hg0 hg1 hid b]
    exact m t.2.1
  · rw [← bandShift_one T hδ hg hg0 hg1 hid b]
    exact m t.2.2

include hgc in
/-- The band reparametrisation is continuous. -/
theorem bandShift_continuous : Continuous (bandShift T g b) := by
  have c0 : ∀ top, Continuous (endShift g top) := fun top => by
    cases top
    · exact hgc
    · exact continuous_const.sub (hgc.comp (continuous_const.sub continuous_id))
  refine Continuous.if_le (c0 _) (continuous_const.sub ((c0 _).comp
    (continuous_const.sub continuous_id))) continuous_id continuous_const fun x hx => ?_
  rw [hx, endShift_mid hid _ ⟨hδ, by linarith⟩,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, endShift_mid hid _ ⟨hδ, by linarith⟩]
  norm_num

/-- The band reparametrisation, as a map of `[0, 1]`. -/
def bandShiftI : C(I, I) :=
  ⟨fun t => ⟨bandShift T g b t, bandShift_mem T hδ hg hg0 hg1 hid b t⟩,
    (bandShift_continuous T hδ hg hgc hg0 hg1 hid b |>.comp continuous_subtype_val).subtype_mk _⟩

/-- The height map moves a point of a band to the point of the reparametrised band. -/
theorem vertMap_band {ε : ℝ} (hT' : StraightAt T ε) (hε : ε ≤ 1 / 2) (hδε : δ < ε)
    (t s : I) :
    vertMap g (T.toFun (.inl (b, t, s))) =
      T.toFun (.inl (b, bandShiftI T hδ hg hgc hg0 hg1 hid b t, s)) := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  set ψ := bandShiftI T hδ hg hgc hg0 hg1 hid b
  have hψ0 := (ψ t).2.1
  have hψ1 := (ψ t).2.2
  have hψ : ((ψ t : I) : ℝ) = bandShift T g b t := rfl
  rcases lt_or_ge (t : ℝ) ε with h0 | h0
  · have hle : (t : ℝ) ≤ 1 / 2 := by linarith
    have hb := hT'.2.1 b false t s (by simp [abs_of_nonneg ht0]; exact h0)
    have hv : ((ψ t : I) : ℝ) = endShift g (T.slot (b, false)).isRight t := by
      rw [hψ]; unfold bandShift; rw [if_pos hle]
    rcases hs : T.slot (b, false) with k | k
    · simp only [hs] at hb
      simp only [hs, Sum.isRight_inl, endShift, Bool.false_eq_true, if_false] at hv
      have hgtε : g t < ε := by
        rcases le_or_gt (t : ℝ) δ with h | h
        · have := hg h
          rw [hid δ ⟨le_rfl, by linarith⟩] at this
          linarith
        · rw [hid t ⟨h.le, by linarith⟩]
          exact h0
      have hb' := hT'.2.1 b false (ψ t) s (by simp [abs_of_nonneg hψ0]; rw [hv]; exact hgtε)
      simp only [hs] at hb'
      rw [hb, hb']
      simp only [Bool.false_eq_true, if_false, sub_zero]
      rw [abs_of_nonneg ht0, abs_of_nonneg hψ0, hv]
      rfl
    · simp only [hs] at hb
      simp only [hs, Sum.isRight_inr, endShift, if_true] at hv
      have hgtε : 1 - ε < g (1 - t) := by
        rcases le_or_gt (1 - δ) (1 - (t : ℝ)) with h | h
        · have := hg h
          rw [hid (1 - δ) ⟨by linarith, le_rfl⟩] at this
          linarith
        · rw [hid (1 - t) ⟨by linarith, h.le⟩]
          linarith
      have hb' := hT'.2.1 b false (ψ t) s (by simp [abs_of_nonneg hψ0]; rw [hv]; linarith)
      simp only [hs] at hb'
      rw [hb, hb']
      simp only [Bool.false_eq_true, if_false, sub_zero]
      rw [abs_of_nonneg ht0, abs_of_nonneg hψ0, hv, sub_sub_cancel]
      rfl
  rcases lt_or_ge (1 - ε) (t : ℝ) with h1 | h1
  · have hle : ¬ (t : ℝ) ≤ 1 / 2 := by linarith
    have habs : |(t : ℝ) - 1| = 1 - t := by rw [abs_of_nonpos (by linarith)]; ring
    have hb := hT'.2.1 b true t s (by rw [if_pos rfl, habs]; linarith)
    have hv : ((ψ t : I) : ℝ) = 1 - endShift g (T.slot (b, true)).isRight (1 - t) := by
      rw [hψ]; unfold bandShift; rw [if_neg hle]
    have habs' : |((ψ t : I) : ℝ) - 1| = 1 - ψ t := by rw [abs_of_nonpos (by linarith)]; ring
    rcases hs : T.slot (b, true) with k | k
    · simp only [hs] at hb
      simp only [hs, Sum.isRight_inl, endShift, Bool.false_eq_true, if_false] at hv
      have hgtε : g (1 - t) < ε := by
        rcases le_or_gt (1 - (t : ℝ)) δ with h | h
        · have := hg h
          rw [hid δ ⟨le_rfl, by linarith⟩] at this
          linarith
        · rw [hid (1 - t) ⟨h.le, by linarith⟩]
          linarith
      have hb' := hT'.2.1 b true (ψ t) s (by rw [if_pos rfl, habs', hv]; linarith)
      simp only [hs] at hb'
      rw [hb, hb', if_pos trivial, habs, habs', hv, sub_sub_cancel]
      rfl
    · simp only [hs] at hb
      simp only [hs, Sum.isRight_inr, endShift, if_true] at hv
      have hgtε : 1 - ε < g t := by
        rcases le_or_gt (1 - δ) (t : ℝ) with h | h
        · have := hg h
          rw [hid (1 - δ) ⟨by linarith, le_rfl⟩] at this
          linarith
        · rw [hid t ⟨by linarith, h.le⟩]
          linarith
      have hv' : ((ψ t : I) : ℝ) = g t := by rw [hv, sub_sub_cancel, sub_sub_cancel]
      have hb' := hT'.2.1 b true (ψ t) s (by rw [if_pos rfl, habs', hv']; linarith)
      simp only [hs] at hb'
      rw [hb, hb', if_pos trivial, habs, habs', hv', sub_sub_cancel, sub_sub_cancel]
      rfl
  · have hfar := height_mem_of_far T hT' (.inl (b, t, s)) fun b' e t' s' he => by
      simp only [Sum.inl.injEq, Prod.mk.injEq] at he
      obtain ⟨-, rfl, -⟩ := he
      cases e
      · simp [abs_of_nonneg ht0]; exact h0
      · simp only [if_true]
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hmid : ψ t = t := by
      apply Subtype.ext
      rw [hψ]
      unfold bandShift
      split_ifs with hle
      · exact endShift_mid hid _ ⟨by linarith, by linarith⟩
      · rw [endShift_mid hid _ ⟨by linarith, by linarith⟩]
        ring
    rw [hmid]
    show ((T.toFun _).1, (T.toFun _).2.1, g (T.toFun _).2.2) = _
    rw [hid _ ⟨by linarith [hfar.1], by linarith [hfar.2]⟩]

include hgc in
/-- A flag of `T` moved by the height map is a flag of the same component of `T`. -/
theorem flagMap_vertMap_mem {ε : ℝ} (hT' : StraightAt T ε) (hε : ε ≤ 1 / 2) (hδε : δ < ε)
    {q : (I → ℝ × ℝ × ℝ) × Lab} (c : Fin T.bands ⊕ Fin T.annuli) (hq : q ∈ T.flagsOf c) :
    flagMap (vertMap g) q ∈ T.flagsOf c := by
  rcases c with b' | j
  · obtain ⟨γ, ⟨t, s, ht, hs, rfl⟩, rfl⟩ := hq
    set ψ := bandShiftI T hδ hg hgc hg0 hg1 hid b'
    refine ⟨fun u => .inl (b', ψ (t u), s u), ⟨ψ.comp t, s, fun x y hxy =>
      bandShift_mono T hδ hg hg0 hg1 hid b' (show ((t x : I) : ℝ) ≤ t y from ht hxy), hs, rfl⟩, ?_⟩
    refine Prod.ext (funext fun u => ?_) rfl
    exact vertMap_band T hδ hg hgc hg0 hg1 hid b' hT' hε hδε (t u) (s u)
  · obtain ⟨γ, hγ, rfl⟩ := hq
    refine ⟨γ, hγ, Prod.ext (funext fun u => ?_) rfl⟩
    obtain ⟨θ, s, -, -, rfl⟩ := hγ
    have hfar := height_mem_of_far T hT' (.inr (j, Circle.exp (θ u), s u))
      fun b' e t' s' he => by cases he
    show ((T.toFun _).1, (T.toFun _).2.1, g (T.toFun _).2.2) = _
    rw [hid _ ⟨by linarith [hfar.1], by linarith [hfar.2]⟩]
    rfl

end Band

end TangleStacking
