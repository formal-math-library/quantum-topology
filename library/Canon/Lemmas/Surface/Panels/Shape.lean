/-
Rectangular panels for the darts of a graph, their boundary points and the rays along the boundary.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Panels

Every dart has a rectangle in the lower half of the right half plane with a corner at the origin,
and the rectangle of the reversed dart is the same one, turned about its centre.  A boundary
point of the doubled family is named once by a dart and a distance along the left and the bottom
side of its rectangle.  From such a point one ray runs forward along the boundary and one back,
and between them the panel fills a quadrant or a half plane.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.PanelShape`: the sizes; `Surface.PanelShape.Point`: the points.
* `Surface.PanelShape.Spot`: the boundary points; `edge`, `dir`, `backDir`, `quarters`.
* `Surface.PanelShape.exists_spot`, `Surface.PanelShape.eventually_inPanel_iff`.
-/

noncomputable section

open Set Filter Complex
open scoped Topology

namespace Surface

/-- The sizes of the rectangles of the darts. -/
structure PanelShape (D : Type) where
  /-- The reversal. -/
  τ : D → D
  τ_τ : ∀ d, τ (τ d) = d
  τ_ne : ∀ d, τ d ≠ d
  /-- The horizontal side. -/
  len : D → ℝ
  /-- The vertical side. -/
  wid : D → ℝ
  len_pos : ∀ d, 0 < len d
  wid_pos : ∀ d, 0 < wid d
  len_τ : ∀ d, len (τ d) = len d
  wid_τ : ∀ d, wid (τ d) = wid d

namespace PanelShape

variable {D : Type} (S : PanelShape D)

/-- The point is in the rectangle of its dart. -/
def InPanel (p : D × ℂ) : Prop :=
  p.2.re ∈ Icc 0 (S.len p.1) ∧ p.2.im ∈ Icc (-S.wid p.1) 0

/-- The points of the rectangles. -/
abbrev Point : Type :=
  {p : D × ℂ // S.InPanel p}

/-- The point is inside the rectangle of its dart. -/
def IsInner (p : D × ℂ) : Prop :=
  p.2.re ∈ Ioo 0 (S.len p.1) ∧ p.2.im ∈ Ioo (-S.wid p.1) 0

/-- The corner opposite to the origin. -/
def corner (d : D) : ℂ :=
  ⟨S.len d, -S.wid d⟩

/-- The same point in the rectangle of the reversed dart. -/
def turnFun (p : D × ℂ) : D × ℂ :=
  (S.τ p.1, S.corner p.1 - p.2)

theorem corner_τ (d : D) : S.corner (S.τ d) = S.corner d := by
  simp [corner, S.len_τ, S.wid_τ]

theorem turnFun_turnFun (p : D × ℂ) : S.turnFun (S.turnFun p) = p := by
  simp [turnFun, S.τ_τ, S.corner_τ]

theorem turnFun_ne (p : D × ℂ) : S.turnFun p ≠ p :=
  fun h => S.τ_ne p.1 (congrArg Prod.fst h)

theorem inPanel_turnFun {p : D × ℂ} (hp : S.InPanel p) : S.InPanel (S.turnFun p) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  simp only [InPanel, turnFun, corner, S.len_τ, S.wid_τ, sub_re, sub_im, mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The turn on the points of the rectangles. -/
def turn (p : S.Point) : S.Point :=
  ⟨S.turnFun p.1, S.inPanel_turnFun p.2⟩

theorem turn_turn (p : S.Point) : S.turn (S.turn p) = p :=
  Subtype.ext (S.turnFun_turnFun p.1)

theorem turn_ne (p : S.Point) : S.turn p ≠ p :=
  fun h => S.turnFun_ne p.1 (congrArg Subtype.val h)

theorem isInner_turnFun {p : D × ℂ} (hp : S.IsInner p) : S.IsInner (S.turnFun p) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  simp only [IsInner, turnFun, corner, S.len_τ, S.wid_τ, sub_re, sub_im, mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A boundary point of the panels, named by a distance along the left and the bottom side of
the rectangle of a dart. -/
abbrev Spot : Type :=
  {u : D × ℝ // u.2 ∈ Ico 0 (S.wid u.1 + S.len u.1)}

variable (u : S.Spot)

/-- The dart of a spot. -/
def dart : D :=
  u.1.1

/-- The place of a spot in the rectangle of its dart. -/
def edge : ℂ :=
  if u.1.2 ≤ S.wid u.1.1 then ⟨0, -u.1.2⟩ else ⟨u.1.2 - S.wid u.1.1, -S.wid u.1.1⟩

/-- The forward direction of the boundary at a spot. -/
def dir : ℂ :=
  if u.1.2 < S.wid u.1.1 then -I else 1

/-- The quarter turns between the two rays at a spot. -/
def quarters : ℕ :=
  if u.1.2 = 0 ∨ u.1.2 = S.wid u.1.1 then 1 else 2

/-- The backward direction of the boundary at a spot. -/
def backDir : ℂ :=
  S.dir u * I ^ S.quarters u

/-- The point at the distance `t` from a spot in a direction. -/
def ray (v : ℂ) (t : ℝ) : D × ℂ :=
  (S.dart u, S.edge u + t * v)

theorem inPanel_edge : S.InPanel (S.dart u, S.edge u) := by
  obtain ⟨⟨d, s⟩, h0, h1⟩ := u
  have := S.len_pos d
  have := S.wid_pos d
  simp only [InPanel, dart, edge, mem_Icc]
  simp only at h0 h1
  split_ifs with h <;> simp only <;> constructor <;> constructor <;> linarith

/-- The spot as a point. -/
def spotPoint : S.Point :=
  ⟨_, S.inPanel_edge u⟩

theorem not_isInner_edge : ¬ S.IsInner (S.dart u, S.edge u) := by
  obtain ⟨⟨d, s⟩, h0, h1⟩ := u
  simp only [IsInner, dart, edge, mem_Ioo]
  split_ifs with h <;> simp

theorem quarters_pos : 0 < S.quarters u := by
  simp only [quarters]
  split_ifs <;> simp

theorem quarters_le : S.quarters u ≤ 2 := by
  simp only [quarters]
  split_ifs <;> simp

theorem norm_dir : ‖S.dir u‖ = 1 := by
  simp only [dir]
  split_ifs <;> simp

theorem dir_ne_zero : S.dir u ≠ 0 := by
  intro h
  simpa [h] using S.norm_dir u

theorem norm_backDir : ‖S.backDir u‖ = 1 := by
  simp [backDir, S.norm_dir]

/-- Different spots are different points, also after a turn. -/
theorem spot_ext {u u' : S.Spot} (hd : S.dart u = S.dart u') (he : S.edge u = S.edge u') :
    u = u' := by
  obtain ⟨⟨d, s⟩, h0, h1⟩ := u
  obtain ⟨⟨d', s'⟩, h0', h1'⟩ := u'
  simp only [dart] at hd
  subst hd
  simp only [edge] at he
  simp only at h0 h1 h0' h1'
  have hre := congrArg re he
  have him := congrArg im he
  have : s = s' := by
    split_ifs at hre him with h h' h' <;> simp only at hre him <;> linarith
  subst this
  rfl

theorem turnFun_edge_ne (u u' : S.Spot) :
    S.turnFun (S.dart u, S.edge u) ≠ (S.dart u', S.edge u') := by
  obtain ⟨⟨d, s⟩, h0, h1⟩ := u
  obtain ⟨⟨d', s'⟩, h0', h1'⟩ := u'
  intro h
  simp only [turnFun, dart, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only at h0 h1 h0' h1'
  rw [S.wid_τ, S.len_τ] at h1'
  have := S.len_pos d
  have := S.wid_pos d
  simp only [edge, S.wid_τ, corner] at h
  have hre := congrArg re h
  have him := congrArg im h
  simp only [sub_re, sub_im] at hre him
  split_ifs at hre him with h h' h' <;> simp only at hre him <;> linarith

/-- Every point of the boundary is a spot or a turned spot. -/
theorem exists_spot {p : D × ℂ} (hp : S.InPanel p) (hi : ¬ S.IsInner p) :
    ∃ u : S.Spot, p = (S.dart u, S.edge u) ∨ p = S.turnFun (S.dart u, S.edge u) := by
  obtain ⟨d, z⟩ := p
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  simp only at h1 h2 h3 h4
  have hl := S.len_pos d
  have hw := S.wid_pos d
  rcases h1.eq_or_lt with h | h
  · refine ⟨⟨(d, -z.im), by simp only [mem_Ico]; constructor <;> linarith⟩, Or.inl ?_⟩
    simp only [dart, edge, if_pos (show -z.im ≤ S.wid d by linarith), neg_neg]
    exact Prod.ext rfl (Complex.ext h.symm rfl)
  rcases h3.eq_or_lt with h' | h'
  · rcases h2.eq_or_lt with h'' | h''
    · refine ⟨⟨(S.τ d, 0), by rw [S.wid_τ, S.len_τ]; simp only [mem_Ico]
                              constructor <;> linarith⟩, Or.inr ?_⟩
      simp only [turnFun, dart, edge, S.wid_τ, if_pos hw.le, S.τ_τ, corner]
      exact Prod.ext rfl (Complex.ext (by simp [h'', S.len_τ]) (by simp [← h']))
    · refine ⟨⟨(d, S.wid d + z.re), by simp only [mem_Ico]; constructor <;> linarith⟩, Or.inl ?_⟩
      simp only [dart, edge, if_neg (show ¬ S.wid d + z.re ≤ S.wid d by linarith)]
      exact Prod.ext rfl (Complex.ext (by simp) (by simp [← h']))
  rcases h2.eq_or_lt with h'' | h''
  · refine ⟨⟨(S.τ d, S.wid d + z.im), by rw [S.wid_τ, S.len_τ]; simp only [mem_Ico]
                                         constructor <;> linarith⟩, Or.inr ?_⟩
    simp only [turnFun, dart, edge, S.wid_τ, if_pos (show S.wid d + z.im ≤ S.wid d by linarith),
      S.τ_τ, corner]
    exact Prod.ext rfl (Complex.ext (by simp [h'', S.len_τ]) (by simp))
  rcases h4.eq_or_lt with h''' | h'''
  · refine ⟨⟨(S.τ d, S.wid d + (S.len d - z.re)), by rw [S.wid_τ, S.len_τ]; simp only [mem_Ico]
                                                     constructor <;> linarith⟩, Or.inr ?_⟩
    simp only [turnFun, dart, edge, S.wid_τ,
      if_neg (show ¬ S.wid d + (S.len d - z.re) ≤ S.wid d by linarith), S.τ_τ, corner]
    exact Prod.ext rfl (Complex.ext (by simp [S.len_τ]) (by simp [h''']))
  · exact absurd ⟨⟨h, h''⟩, h', h'''⟩ hi

/-- Coordinates at a spot in which the forward ray is the positive axis. -/
def coord (z : ℂ) : ℂ :=
  (z - S.edge u) / S.dir u

/-- The sector at a spot: a quadrant or a half plane. -/
def InSector (w : ℂ) : Prop :=
  0 ≤ w.im ∧ (S.quarters u = 1 → 0 ≤ w.re)

/-- Near a spot its panel is the sector. -/
theorem eventually_inPanel_iff :
    ∀ᶠ z in 𝓝 (S.edge u),
      (S.InPanel (S.dart u, z) ↔ S.InSector u (S.coord u z)) ∧
        (S.IsInner (S.dart u, z) ↔ 0 < (S.coord u z).im ∧
          (S.quarters u = 1 → 0 < (S.coord u z).re)) := by
  obtain ⟨⟨d, s⟩, h0, h1⟩ := u
  simp only at h0 h1
  have hl := S.len_pos d
  have hw := S.wid_pos d
  simp only [InPanel, IsInner, InSector, coord, dart, edge, dir, quarters]
  rcases lt_trichotomy s (S.wid d) with hs | hs | hs
  · rcases h0.eq_or_lt with hs0 | hs0
    · subst hs0
      have e1 : ∀ᶠ z in 𝓝 (⟨0, -(0 : ℝ)⟩ : ℂ), z.re < S.len d ∧ -S.wid d < z.im := by
        refine ((continuous_re.tendsto _).eventually_lt_const hl).and
          ((continuous_im.tendsto _).eventually_const_lt ?_)
        simpa using hw
      simp only [if_pos hs.le, if_pos hs]
      filter_upwards [e1] with z ⟨hz1, hz2⟩
      simp only [div_neg, div_I, neg_re, neg_im, mul_re, mul_im, sub_re, sub_im, I_re, I_im,
        mem_Icc, mem_Ioo, true_or, if_true, forall_true_left]
      norm_num
      exact ⟨⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, hz1.le⟩, hz2.le, h.2⟩⟩,
        ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, hz1⟩, hz2, h.2⟩⟩⟩
    · have e1 : ∀ᶠ z in 𝓝 (⟨0, -s⟩ : ℂ),
          z.re < S.len d ∧ -S.wid d < z.im ∧ z.im < 0 := by
        refine ((continuous_re.tendsto _).eventually_lt_const hl).and
          (((continuous_im.tendsto _).eventually_const_lt ?_).and
            ((continuous_im.tendsto _).eventually_lt_const ?_))
        · simpa using hs
        · simpa using hs0
      simp only [if_pos hs.le, if_pos hs, hs0.ne', hs.ne, or_self, if_false]
      filter_upwards [e1] with z ⟨hz1, hz2, hz3⟩
      simp only [div_neg, div_I, neg_re, neg_im, mul_re, mul_im, sub_re, sub_im, I_re, I_im,
        mem_Icc, mem_Ioo]
      norm_num
      constructor <;> constructor <;> intro h
      · exact h.1.1
      · exact ⟨⟨h, hz1.le⟩, hz2.le, hz3.le⟩
      · exact h.1.1
      · exact ⟨⟨h, hz1⟩, hz2, hz3⟩
  · subst hs
    have e1 : ∀ᶠ z in 𝓝 (⟨0, -S.wid d⟩ : ℂ), z.re < S.len d ∧ z.im < 0 := by
      refine ((continuous_re.tendsto _).eventually_lt_const hl).and
        ((continuous_im.tendsto _).eventually_lt_const ?_)
      simpa using hw
    simp only [le_refl, if_true, lt_irrefl, if_false, or_true, div_one]
    filter_upwards [e1] with z ⟨hz1, hz2⟩
    simp only [sub_re, sub_im, mem_Icc, mem_Ioo]
    norm_num
    constructor <;> constructor <;> intro h
    · exact ⟨by linarith [h.2.1], h.1.1⟩
    · exact ⟨⟨h.2, hz1.le⟩, by linarith [h.1], hz2.le⟩
    · exact ⟨by linarith [h.2.1], h.1.1⟩
    · exact ⟨⟨h.2, hz1⟩, by linarith [h.1], hz2⟩
  · have hs0 : s ≠ 0 := by linarith
    have e1 : ∀ᶠ z in 𝓝 (⟨s - S.wid d, -S.wid d⟩ : ℂ),
        0 < z.re ∧ z.re < S.len d ∧ z.im < 0 := by
      refine ((continuous_re.tendsto _).eventually_const_lt ?_).and
        (((continuous_re.tendsto _).eventually_lt_const ?_).and
          ((continuous_im.tendsto _).eventually_lt_const ?_))
      · simpa using hs
      · simp only
        linarith
      · simpa using hw
    simp only [if_neg hs.not_ge, if_neg hs.not_gt, hs0, hs.ne', or_self, if_false, div_one]
    filter_upwards [e1] with z ⟨hz0, hz1, hz2⟩
    simp only [sub_im, mem_Icc, mem_Ioo]
    norm_num
    constructor <;> constructor <;> intro h
    · linarith [h.2.1]
    · exact ⟨⟨hz0.le, hz1.le⟩, by linarith, hz2.le⟩
    · linarith [h.2.1]
    · exact ⟨⟨hz0, hz1⟩, by linarith, hz2⟩

end PanelShape

end Surface

end
