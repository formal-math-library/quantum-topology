/-
The position of a picture in the box: a clean slab round the picture.
-/
import Canon.Lemmas.Skein.BigonPictureLevel
import Canon.Lemmas.Skein.BigonPictureNudge
import Canon.Lemmas.Skein.BigonPictureStraight
import Canon.Lemmas.Skein.BigonPictureTranslate
import Canon.Lemmas.Tangle.CarrierJets

/-!
# A clean slab round a picture

A framed tangle of the box with a picture in the column of a chart is moved, by one rule for
points with vectors, to a position in which the picture sits in a thin slab of the box and
everything else in this slab is vertical, in the plane `y = 0`, with the framing `(0, -1, 0)`
(`Skein.Bigon.exists_clean_position`).  The rule is composed of three: a level a little above
the picture becomes regular (`Skein.Bigon.exists_move_isLevelWord`), the tangle is straightened
near this level (`Skein.Bigon.exists_move_isVerticalAt`), and the small column of the picture is
translated to the level (`Skein.Bigon.exists_move_nudge`).  The rule moves every framed tangle
which is the given one off the small column, so the members of a skein triple are moved
together; they keep their pictures (`Skein.Bigon.IsPictureOn.of_isMoveOf`) and stay the same
framed set off the column (`Skein.Bigon.EqOff.of_isMoveOf`).
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Skein.Bigon

/-- **The position of a picture.**  One rule `J` carries `Bp`, and every framed
tangle which is `Bp` off the column over the square of half side `1/8`, to tangles in which the
small column is translated to the level `Z₁` and in which, in the slab `|z - Z₁| ≤ κ r`,
everything outside the translated small column is vertical, in the plane `y = 0`, with the
framing `(0, -1, 0)`.  The chart needs room for the translation: `Z₀ + 7 κ / 2` is below the top
of the box. -/
theorem exists_clean_position {a c : ℕ} {Bp : FramedTangleB a c} {f g : ℝ → ℝ} {Z₀ κ : ℝ}
    (hc : IsPictureChart Bp.width Bp.height f g Z₀ κ) (hroom : Z₀ + 7 / 2 * κ < Bp.height)
    (hr : IsRegularColumn f Z₀ κ Bp) :
    ∃ (J : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (Z₁ r : ℝ)
      (Bp' : FramedTangleB a c), 0 < r ∧ r ≤ 1 / 16 ∧
      IsPictureChart Bp.width Bp.height f g Z₁ κ ∧
      (∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1 ∈ pictureColumn f Z₀ κ (1 / 8) →
        J x = (x.1 + (0, 0, Z₁ - Z₀), x.2)) ∧
      (∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1 ∉ pictureColumn f Z₀ κ (1 / 8) →
        (J x).1 ∉ pictureColumn f Z₁ κ (1 / 8)) ∧
      (∀ (a' c' : ℕ) (B : FramedTangleB a' c'), EqOff Bp B (pictureColumn f Z₀ κ (1 / 8)) →
        ∃ B', IsMoveOf J B B') ∧
      IsMoveOf J Bp Bp' ∧ IsCleanOutside f Z₁ κ r Bp' := by
  have hc' := hc
  obtain ⟨hf, hg, hfd, hgd, hκ, hbox⟩ := hc
  have hfm : StrictMono f := strictMono_of_deriv_pos hfd
  have hfc : Continuous f := hf.continuous
  have col : ∀ {Z ρ : ℝ} (_ : 0 ≤ ρ) {p : ℝ × ℝ × ℝ}, p ∈ pictureColumn f Z κ ρ ↔
      f (-ρ) ≤ p.1 ∧ p.1 ≤ f ρ ∧ |p.2.2 - Z| ≤ κ * ρ := by
    intro Z ρ hρ p
    rw [mem_pictureColumn_iff hκ]
    constructor
    · rintro ⟨⟨ξ, hξ, e⟩, h3⟩
      exact ⟨e ▸ hfm.monotone (abs_le.1 hξ).1, e ▸ hfm.monotone (abs_le.1 hξ).2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨ξ, hξ, e⟩ := intermediate_value_Icc (neg_le_self hρ) hfc.continuousOn ⟨h1, h2⟩
      exact ⟨⟨ξ, abs_le.2 hξ, e.symm⟩, h3⟩
  have hZ0 : 3 * κ < Z₀ := by
    have h := (hbox (0, 0, -3) (by norm_num) (by norm_num)).2.2.2.2.1
    simp only [pictureChart] at h
    linarith only [h]
  have m1 : f (-(5 / 2)) < f (-2) := hfm (by norm_num)
  have m2 : f (-2) < f (-1) := hfm (by norm_num)
  have m3 : f (-1) < f (-(5 / 8)) := hfm (by norm_num)
  have m4 : f (-(5 / 8)) < f (-(1 / 8)) := hfm (by norm_num)
  have m5 : f (-(1 / 8)) < f (1 / 8) := hfm (by norm_num)
  have m6 : f (1 / 8) < f (5 / 8) := hfm (by norm_num)
  have m7 : f (5 / 8) < f 1 := hfm (by norm_num)
  have m8 : f 1 < f 2 := hfm (by norm_num)
  have m9 : f 2 < f (5 / 2) := hfm (by norm_num)
  -- a regular level a little above the picture
  obtain ⟨J₁, ζ₁, hζ₁, hζ₁', hJ₁id, hJ₁out, hJ₁carry, hJ₁lev⟩ := exists_move_isLevelWord hc' hr
  obtain ⟨Bp₁, hBp₁⟩ := hJ₁carry a c Bp rfl rfl
  obtain ⟨l, hl⟩ := hJ₁lev Bp₁ hBp₁
  have hw₁ : Bp₁.width = Bp.width := hBp₁.1.toTangleB.width_eq.symm
  have hh₁ : Bp₁.height = Bp.height := hBp₁.1.toTangleB.height_eq.symm
  -- the tangle is straightened near this level
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4, hε5⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ κ / 8 ∧ ε ≤ f 1 - f (5 / 8) ∧
      ε ≤ f (-(5 / 8)) - f (-1) ∧ ε ≤ f (5 / 2) - f 2 ∧ ε ≤ f (-2) - f (-(5 / 2)) :=
    ⟨min (κ / 8) (min (f 1 - f (5 / 8)) (min (f (-(5 / 8)) - f (-1))
      (min (f (5 / 2) - f 2) (f (-2) - f (-(5 / 2)))))),
      lt_min (by linarith only [hκ]) (lt_min (sub_pos.2 m7) (lt_min (sub_pos.2 m3)
        (lt_min (sub_pos.2 m9) (sub_pos.2 m1)))),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hζ : 0 < ζ₁ ∧ ζ₁ < Bp₁.height :=
    ⟨by linarith only [hZ0, hζ₁, hκ], by rw [hh₁]; linarith only [hζ₁', hroom, hκ]⟩
  obtain ⟨J₂, δ, hδ, hδε, hJ₂id, hJ₂z, hJ₂x, hJ₂carry⟩ := exists_move_isVerticalAt hζ hl hε
  obtain ⟨⟨Bp₂, hBp₂⟩, hJ₂vert⟩ := hJ₂carry a c Bp₁ rfl rfl fun x _ => Iff.rfl
  obtain ⟨⟨δv, hδv, hvert⟩, ⟨δf, hδf, hflat⟩, -⟩ := hJ₂vert Bp₂ hBp₂
  have hw₂ : Bp₂.width = Bp.width := hBp₂.1.toTangleB.width_eq.symm.trans hw₁
  have hh₂ : Bp₂.height = Bp.height := hBp₂.1.toTangleB.height_eq.symm.trans hh₁
  -- the small column is translated to the level
  obtain ⟨J₃, hJ₃in, hJ₃out, hJ₃xyz, hJ₃mono, hJ₃carry⟩ :=
    exists_move_nudge hc' (τ := ζ₁ - Z₀) (by linarith only [hζ₁, hκ]) (by linarith only [hζ₁'])
  obtain ⟨Bp₃, hBp₃⟩ := hJ₃carry a c Bp₂ hw₂ hh₂
  have hh₃ : Bp₃.height = Bp.height := hBp₃.1.toTangleB.height_eq.symm.trans hh₂
  -- below the band the second rule is the identity
  have band : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1.2.2 ≤ Z₀ + κ / 8 → J₂ x = x := fun x hx =>
    hJ₂id x (le_trans (by linarith only [hx, hζ₁, hδε, hε1]) (neg_le_abs _))
  -- the points of the straightened tangle in the column of half side `2`, near the centre
  have hS : ∀ y ∈ Bp₂.framing, f (-2) ≤ y.1.1 → y.1.1 ≤ f 2 → |y.1.2.2 - Z₀| ≤ 5 / 8 * κ →
      (f (-1) ≤ y.1.1 ∧ y.1.1 ≤ f 1) ∧
        (|y.1.2.2 - Z₀| ≤ κ / 8 → y.1 ∈ pictureColumn f Z₀ κ (1 / 8)) := by
    intro y hy hx1 hx2 hz
    rw [hBp₂.2] at hy
    obtain ⟨y₁, hy₁, rfl⟩ := hy
    have hz₁ := hJ₂z y₁
    obtain ⟨hxa, hxb⟩ := abs_lt.1 (hJ₂x y₁ hy₁)
    rw [hz₁] at hz
    have hy₁' := hy₁
    rw [hBp₁.2] at hy₁'
    obtain ⟨y₀, hy₀, e⟩ := hy₁'
    have hcol : y₀.1 ∈ pictureColumn f Z₀ κ (5 / 2) := by
      by_contra hcon
      have h := hJ₁out y₀ hcon
      rw [e, col (by norm_num)] at h
      exact h ⟨by linarith only [hxb, hx1, hε5], by linarith only [hxa, hx2, hε4],
        hz.trans (by linarith only [hκ])⟩
    rw [hJ₁id y₀ hcol] at e
    subst e
    have hyc : y₀.1 ∈ Bp.toTangleB.carrier := Bp.fst_mem_carrier_of_mem_framing hy₀
    have h58 := hr.2.2.2 y₀.1 hyc hcol hz
    rw [col (by norm_num)] at h58
    refine ⟨⟨by linarith only [h58.1, hxa, hε3], by linarith only [h58.2.1, hxb, hε2]⟩,
      fun hz8 => ?_⟩
    rw [hz₁] at hz8
    rw [band y₀ (by linarith only [(abs_le.1 hz8).2])]
    exact hr.2.2.1 y₀.1 hyc hcol hz8
  -- in the slab everything outside the translated small column was there before the nudge
  have hK : ∀ x ∈ Bp₃.framing, |x.1.2.2 - ζ₁| ≤ κ / 8 → x.1 ∉ pictureColumn f ζ₁ κ (1 / 8) →
      x ∈ Bp₂.framing := by
    intro x hx hz hn
    rw [hBp₃.2] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    by_cases hy2 : y.1 ∈ pictureColumn f Z₀ κ 2
    · exfalso
      obtain ⟨e1, e2, e3, e4⟩ := hJ₃xyz y
      obtain ⟨hza, hzb⟩ := abs_le.1 hz
      have hy2' := hy2
      rw [col (by norm_num)] at hy2'
      have hz58 : |y.1.2.2 - Z₀| ≤ 5 / 8 * κ :=
        abs_le.2 ⟨by linarith only [e4, hza, hκ], by linarith only [e3, hzb, hζ₁']⟩
      obtain ⟨hx1, hsmall⟩ := hS y hy hy2'.1 hy2'.2.1 hz58
      have hy1 : y.1 ∈ pictureColumn f Z₀ κ 1 :=
        (col (by norm_num)).2 ⟨hx1.1, hx1.2, hz58.trans (by linarith only [hκ])⟩
      have hJy := hJ₃in y hy1
      have hz' : (J₃ y).1.2.2 = y.1.2.2 + (ζ₁ - Z₀) := by rw [hJy]; simp
      have hz8 : |y.1.2.2 - Z₀| ≤ κ / 8 := by
        have : y.1.2.2 - Z₀ = (J₃ y).1.2.2 - ζ₁ := by rw [hz']; ring
        rw [this]
        exact hz
      have hcs := hsmall hz8
      rw [col (by norm_num)] at hcs
      refine hn ((col (by norm_num)).2 ⟨by rw [e1]; exact hcs.1, by rw [e1]; exact hcs.2.1, ?_⟩)
      have : (J₃ y).1.2.2 - ζ₁ = y.1.2.2 - Z₀ := by rw [hz']; ring
      rw [this]
      exact hcs.2.2
    · rwa [hJ₃out y hy2]
  -- the width of the slab
  obtain ⟨r, hr0, hr16, hrv, hrf⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 16 ∧ κ * r < δv ∧ κ * r < δf := by
    refine ⟨min (1 / 16) (min (δv / (2 * κ)) (δf / (2 * κ))),
      lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
    · have h1 : min (1 / 16) (min (δv / (2 * κ)) (δf / (2 * κ))) ≤ δv / (2 * κ) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : κ * (δv / (2 * κ)) = δv / 2 := by field_simp
      have h3 := mul_le_mul_of_nonneg_left h1 hκ.le
      rw [h2] at h3
      linarith only [h3, hδv]
    · have h1 : min (1 / 16) (min (δv / (2 * κ)) (δf / (2 * κ))) ≤ δf / (2 * κ) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 : κ * (δf / (2 * κ)) = δf / 2 := by field_simp
      have h3 := mul_le_mul_of_nonneg_left h1 hκ.le
      rw [h2] at h3
      linarith only [h3, hδf]
  have hr8 : κ * r ≤ κ / 16 := by
    have h := mul_le_mul_of_nonneg_left hr16 hκ.le
    linarith only [h]
  -- the chart at the new level
  have hc₁ : IsPictureChart Bp.width Bp.height f g ζ₁ κ := by
    refine ⟨hf, hg, hfd, hgd, hκ, fun q h1 h2 => ?_⟩
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hbox q h1 h2
    obtain ⟨h2a, h2b⟩ := abs_le.1 h2
    have h3 := mul_le_mul_of_nonneg_left h2a hκ.le
    have h4 := mul_le_mul_of_nonneg_left h2b hκ.le
    simp only [pictureChart] at p1 p2 p3 p4 p5 p6 ⊢
    exact ⟨p1, p2, p3, p4, by linarith only [h3, hZ0, hζ₁, hκ],
      by linarith only [h4, hζ₁', hroom]⟩
  refine ⟨fun x => J₃ (J₂ (J₁ x)), ζ₁, r, Bp₃, hr0, hr16, hc₁, fun x hx => ?_,
    fun x hx hcon => ?_, fun a' c' B hB => ?_, ?_, fun x hx hz hn => ?_, fun j hj hz hn => ?_⟩
  · -- the translation of the small column
    have hx' := hx
    rw [col (by norm_num)] at hx'
    have h1 : x.1 ∈ pictureColumn f Z₀ κ (5 / 2) :=
      (col (by norm_num)).2 ⟨by linarith only [hx'.1, m1, m2, m3, m4],
        by linarith only [hx'.2.1, m6, m7, m8, m9], hx'.2.2.trans (by linarith only [hκ])⟩
    have h2 : x.1 ∈ pictureColumn f Z₀ κ 1 :=
      (col (by norm_num)).2 ⟨by linarith only [hx'.1, m3, m4],
        by linarith only [hx'.2.1, m6, m7], hx'.2.2.trans (by linarith only [hκ])⟩
    show J₃ (J₂ (J₁ x)) = _
    rw [hJ₁id x h1, band x (by linarith only [(abs_le.1 hx'.2.2).2]), hJ₃in x h2]
  · -- nothing else arrives in the translated small column
    have hcon' : (J₃ (J₂ (J₁ x))).1 ∈ pictureColumn f ζ₁ κ (1 / 8) := hcon
    rw [col (by norm_num)] at hcon'
    obtain ⟨c1, c2, c3⟩ := hcon'
    obtain ⟨e1, -, -, -⟩ := hJ₃xyz (J₂ (J₁ x))
    rw [e1] at c1 c2
    -- the point of the small column at the same place across the box
    obtain ⟨w, hw⟩ : ∃ w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        w = (((J₂ (J₁ x)).1.1, 0, (J₃ (J₂ (J₁ x))).1.2.2 - (ζ₁ - Z₀)), 0) := ⟨_, rfl⟩
    have hw1 : w.1.1 = (J₂ (J₁ x)).1.1 := by rw [hw]
    have hw2 : w.1.2.2 = (J₃ (J₂ (J₁ x))).1.2.2 - (ζ₁ - Z₀) := by rw [hw]
    have hwz : |w.1.2.2 - Z₀| ≤ κ * (1 / 8) := by
      have : w.1.2.2 - Z₀ = (J₃ (J₂ (J₁ x))).1.2.2 - ζ₁ := by rw [hw2]; ring
      rw [this]
      exact c3
    have hwc : w.1 ∈ pictureColumn f Z₀ κ 1 :=
      (col (by norm_num)).2 ⟨by rw [hw1]; linarith only [c1, m3, m4],
        by rw [hw1]; linarith only [c2, m6, m7], hwz.trans (by linarith only [hκ])⟩
    have hJw : (J₃ w).1.2.2 = (J₃ (J₂ (J₁ x))).1.2.2 := by
      rw [hJ₃in w hwc]
      show w.1.2.2 + (ζ₁ - Z₀) = _
      rw [hw2]
      ring
    have hzeq : (J₂ (J₁ x)).1.2.2 = w.1.2.2 := by
      rcases lt_trichotomy (J₂ (J₁ x)).1.2.2 w.1.2.2 with h | h | h
      · exact absurd hJw (hJ₃mono _ _ hw1.symm h).ne'
      · exact h
      · exact absurd hJw (hJ₃mono _ _ hw1 h).ne
    have hz1 : (J₁ x).1.2.2 = w.1.2.2 := by rw [← hzeq, hJ₂z]
    have hb : J₂ (J₁ x) = J₁ x :=
      band _ (by rw [hz1]; linarith only [(abs_le.1 hwz).2])
    rw [hb] at c1 c2
    have h18 : (J₁ x).1 ∈ pictureColumn f Z₀ κ (1 / 8) :=
      (col (by norm_num)).2 ⟨c1, c2, by rw [hz1]; exact hwz⟩
    have h18' := h18
    rw [col (by norm_num)] at h18'
    have h52 : (J₁ x).1 ∈ pictureColumn f Z₀ κ (5 / 2) :=
      (col (by norm_num)).2 ⟨by linarith only [h18'.1, m1, m2, m3, m4],
        by linarith only [h18'.2.1, m6, m7, m8, m9], h18'.2.2.trans (by linarith only [hκ])⟩
    have hx52 : x.1 ∈ pictureColumn f Z₀ κ (5 / 2) := by
      by_contra h
      exact hJ₁out x h h52
    rw [hJ₁id x hx52] at h18
    exact hx h18
  · -- the rule moves every framed tangle which is `Bp` off the small column
    obtain ⟨hw, hh, hoff⟩ := hB
    obtain ⟨B₁, hB₁⟩ := hJ₁carry a' c' B hw.symm hh.symm
    have hw₁' : B₁.width = Bp₁.width :=
      hB₁.1.toTangleB.width_eq.symm.trans (hw.symm.trans hw₁.symm)
    have hh₁' : B₁.height = Bp₁.height :=
      hB₁.1.toTangleB.height_eq.symm.trans (hh.symm.trans hh₁.symm)
    have key : ∀ (T T' : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))),
        (∀ y, y.1 ∉ pictureColumn f Z₀ κ (1 / 8) → y ∈ T → y ∈ T') →
        ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |x.1.2.2 - ζ₁| < δ → x ∈ J₁ '' T → x ∈ J₁ '' T' := by
      rintro T T' hTT' x hxz ⟨y, hy, rfl⟩
      refine ⟨y, hTT' y (fun hy18 => ?_) hy, rfl⟩
      have hy18' := hy18
      rw [col (by norm_num)] at hy18'
      have h52 : y.1 ∈ pictureColumn f Z₀ κ (5 / 2) :=
        (col (by norm_num)).2 ⟨by linarith only [hy18'.1, m1, m2, m3, m4],
          by linarith only [hy18'.2.1, m6, m7, m8, m9],
          hy18'.2.2.trans (by linarith only [hκ])⟩
      rw [hJ₁id y h52] at hxz
      linarith only [(abs_lt.1 hxz).1, (abs_le.1 hy18'.2.2).2, hζ₁, hδε, hε1]
    obtain ⟨⟨B₂, hB₂⟩, -⟩ := hJ₂carry a' c' B₁ hw₁' hh₁' fun x hxz => by
      rw [hB₁.2, hBp₁.2]
      exact ⟨key _ _ (fun y hy h => (hoff y hy).2 h) x hxz,
        key _ _ (fun y hy h => (hoff y hy).1 h) x hxz⟩
    obtain ⟨B₃, hB₃⟩ := hJ₃carry a' c' B₂
      (hB₂.1.toTangleB.width_eq.symm.trans (hw₁'.trans hw₁))
      (hB₂.1.toTangleB.height_eq.symm.trans (hh₁'.trans hh₁))
    exact ⟨B₃, (hB₁.1.trans hB₂.1).trans hB₃.1, by
      rw [hB₃.2, hB₂.2, hB₁.2, image_image, image_image]⟩
  · exact ⟨(hBp₁.1.trans hBp₂.1).trans hBp₃.1, by
      rw [hBp₃.2, hBp₂.2, hBp₁.2, image_image, image_image]⟩
  · -- the framing in the slab
    have hx2 := hK x hx (hz.trans (by linarith only [hr8, hκ])) hn
    obtain ⟨v, hv⟩ : ∃ v, (x.1, v) ∈ Bp₂.toTangleB.jets := by
      rcases hx2 with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
      · exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨k, t, rfl⟩⟩
    exact ⟨(hvert _ hv (lt_of_le_of_lt hz hrv)).1, hflat x hx2 (lt_of_le_of_lt hz hrf)⟩
  · -- the velocities in the slab
    obtain ⟨hza, hzb⟩ := abs_le.1 hz
    have hU : IsOpen ({q : ℝ × ℝ × ℝ | |q.2.2 - ζ₁| < κ / 8} ∩
        (pictureColumn f ζ₁ κ (1 / 8))ᶜ) :=
      (isOpen_lt (by fun_prop) continuous_const).inter
        (hc₁.isClosed_pictureColumn (by norm_num)).isOpen_compl
    obtain ⟨l', -, v, hv, hl'⟩ := TangleB.exists_mem_jets_of_carrier_inter_subset
      (T := Bp₂.toTangleB) (T' := Bp₃.toTangleB) hU (fun q hq => by
        obtain ⟨hqc, hqz, hqn⟩ := hq
        have hqc' : q ∈ Prod.fst '' Bp₃.framing := by
          rw [FramedTangleB.framing, Bp₃.image_fst_pairs]
          exact hqc
        obtain ⟨x, hx, rfl⟩ := hqc'
        exact Bp₂.fst_mem_carrier_of_mem_framing (hK x hx hqz.le hqn)) hj
      ⟨lt_of_le_of_lt hz (by linarith only [hr8, hκ]), hn⟩
      (by linarith only [hza, hr8, hζ₁, hZ0, hκ] : (0 : ℝ) < j.1.2.2).ne'
      (lt_of_lt_of_eq (by linarith only [hzb, hr8, hζ₁', hroom, hκ] : j.1.2.2 < Bp.height)
        hh₃.symm).ne
    obtain ⟨-, hv1, hv2⟩ := hvert _ hv (lt_of_le_of_lt hz hrv)
    rw [hl']
    exact ⟨by show l' * v.1 = 0; rw [hv1, mul_zero], by show l' * v.2.1 = 0; rw [hv2, mul_zero]⟩

end Skein.Bigon
