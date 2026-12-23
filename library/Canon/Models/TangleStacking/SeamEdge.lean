import Canon.Models.TangleStacking.SideEdge
import Canon.Models.TangleStacking.FourPlacings

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The lower placing by a smooth map of positive horizontal slope is injective. -/
theorem lowPlace_half_injective {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hFpos : ∀ p, 0 < fderiv ℝ F p (1, 0)) :
    Function.Injective (lowPlace fun q => F (q.1, q.2 / 2)) := by
  rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ e
  simp only [lowPlace, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hh : h = h' := by linarith
  subst hh
  have hx : x = x' := (strictMono_level hF hFpos (h / 2)).injective e1
  rw [hx, e2]

/-- The upper placing by a smooth map of positive horizontal slope is injective. -/
theorem highPlace_half_injective {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hFpos : ∀ p, 0 < fderiv ℝ F p (1, 0)) :
    Function.Injective (highPlace fun q => F (q.1, (1 + q.2) / 2)) := by
  rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ e
  simp only [highPlace, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hh : h = h' := by linarith
  subst hh
  have hx : x = x' := (strictMono_level hF hFpos ((1 + h) / 2)).injective e1
  rw [hx, e2]

/-- The horizontal coordinate of the side edge `s = 0` of an end segment: `k - ¼` or `k + ¼`. -/
theorem ribbonEnd_fst_zero (k : ℕ) (d : Bool) (h : ℝ) :
    (ribbonEnd k d h 0).1 = (k : ℝ) - 1 / 4 ∨ (ribbonEnd k d h 0).1 = (k : ℝ) + 1 / 4 := by
  cases d
  · right
    simp only [ribbonEnd, Bool.false_eq_true, if_false, Set.Icc.coe_zero]
    ring
  · left
    simp only [ribbonEnd, if_true, Set.Icc.coe_zero]
    ring

/-- A point of the side circle of an annulus of `T` that is the image, by an injective map whose
moved flags of `X` are flags of `T`, of a point of `X` in its straight zone near its top plane
but below it lies over an end of the segment of its top slot. -/
theorem side_circle_top_edge {T X : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hm : Function.Injective m) (hsub : flagMap m '' ⋃ c, X.flagsOf c ⊆ ⋃ c, T.flagsOf c)
    {ε : ℝ} (hX : StraightAt X ε) (hε : ε ≤ 1 / 2) {j : Fin T.annuli} {z₀ : Circle}
    {W : (Fin X.bands × I × I) ⊕ (Fin X.annuli × Circle × I)}
    (he : T.toFun (.inr (j, z₀, 0)) = m (X.toFun W)) (hh : 1 - ε < (X.toFun W).2.2)
    (hlt : (X.toFun W).2.2 < 1) :
    ∃ k : Fin X.target.length, (X.toFun W).1 = (k : ℝ) - 1 / 4 ∨
      (X.toFun W).1 = (k : ℝ) + 1 / 4 := by
  obtain ⟨b, e, t, s, hte, rfl⟩ := hX.2.2 W (Or.inr hh)
  have hb := hX.2.1 b e t s hte
  have ht0 := t.2.1
  have ht1 := t.2.2
  rcases hs : X.slot (b, e) with k | k
  · simp only [hs] at hb
    rw [hb] at hh
    have : (ribbonEnd k (!e) |(t : ℝ) - (if e then 1 else 0)| s).2.2 =
        |(t : ℝ) - (if e then 1 else 0)| := rfl
    rw [this] at hh
    linarith
  · simp only [hs] at hb
    have hheight : (X.toFun (.inl (b, t, s))).2.2 = 1 - |(t : ℝ) - (if e then 1 else 0)| := by
      rw [hb]
      rfl
    have htpos : (0 : ℝ) < t := by
      cases e
      · simp only [Bool.false_eq_true, if_false, sub_zero] at hheight
        rw [hheight, abs_of_nonneg ht0] at hlt
        linarith
      · simp only [if_true] at hte
        have := (abs_lt.1 hte).1
        linarith
    have hs0 : s = 0 := side_edge_of_side_circle hm hsub htpos he
    refine ⟨k, ?_⟩
    rw [hb, hs0]
    exact ribbonEnd_fst_zero k e _

/-- A point of the side circle of an annulus of `T` that is the image, by an injective map whose
moved flags of `X` are flags of `T`, of a point of `X` in its straight zone near its bottom plane
but above it lies over an end of the segment of its bottom slot. -/
theorem side_circle_bottom_edge {T X : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hm : Function.Injective m) (hsub : flagMap m '' ⋃ c, X.flagsOf c ⊆ ⋃ c, T.flagsOf c)
    {ε : ℝ} (hX : StraightAt X ε) (hε : ε ≤ 1 / 2) {j : Fin T.annuli} {z₀ : Circle}
    {W : (Fin X.bands × I × I) ⊕ (Fin X.annuli × Circle × I)}
    (he : T.toFun (.inr (j, z₀, 0)) = m (X.toFun W)) (hh : (X.toFun W).2.2 < ε)
    (hpos : 0 < (X.toFun W).2.2) :
    ∃ k : Fin X.source.length, (X.toFun W).1 = (k : ℝ) - 1 / 4 ∨
      (X.toFun W).1 = (k : ℝ) + 1 / 4 := by
  obtain ⟨b, e, t, s, hte, rfl⟩ := hX.2.2 W (Or.inl hh)
  have hb := hX.2.1 b e t s hte
  have ht0 := t.2.1
  have ht1 := t.2.2
  rcases hs : X.slot (b, e) with k | k
  · simp only [hs] at hb
    have hheight : (X.toFun (.inl (b, t, s))).2.2 = |(t : ℝ) - (if e then 1 else 0)| := by
      rw [hb]
      rfl
    have htpos : (0 : ℝ) < t := by
      cases e
      · simp only [Bool.false_eq_true, if_false, sub_zero] at hheight
        rw [hheight, abs_of_nonneg ht0] at hpos
        exact hpos
      · simp only [if_true] at hte
        have := (abs_lt.1 hte).1
        linarith
    have hs0 : s = 0 := side_edge_of_side_circle hm hsub htpos he
    refine ⟨k, ?_⟩
    rw [hb, hs0]
    exact ribbonEnd_fst_zero k (!e) _
  · simp only [hs] at hb
    rw [hb] at hh
    have : (ribbonEnd k e (1 - |(t : ℝ) - (if e then 1 else 0)|) s).2.2 =
        1 - |(t : ℝ) - (if e then 1 else 0)| := rfl
    rw [this] at hh
    linarith

end TangleStacking
