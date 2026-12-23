/-
Turning the framing of a framed tangle to the blackboard framing on one side of a level.
-/
import Canon.Lemmas.Skein.BigonWallPicture

/-!
# Reframing a picture at a wall of the box

The framing vectors of a picture at a wall (`Skein.Bigon.IsPictureAbove`,
`Skein.Bigon.IsPictureBelow`) are positive multiples of `(0, -1, 0)`.  One rule for points with
vectors, `Skein.Bigon.reframeRule`, turns them into `(0, -1, 0)` beyond a second level and does
not change the framing on the other side of the level of the picture; the new framed tangle is
fixed-end isotopic to the old one, by the segment between the two framings.

## Main results

* `Skein.Bigon.exists_reframe_level`: the image of a framed tangle under the rule of a cut-off
  function of the height, where the framing is a positive multiple of `(0, -1, 0)` wherever the
  cut-off function does not vanish.
* `Skein.Bigon.IsPictureAbove.exists_reframe`, `Skein.Bigon.IsPictureBelow.exists_reframe`: the
  pictures at the two walls.
* `Skein.Bigon.EqOff.image`: two framed tangles which are the same framed set off `K` have
  images under one rule which are the same framed set off `K`.
* `Skein.Bigon.exists_reframe_above`, `Skein.Bigon.exists_reframe_below`: two pictures at once,
  kept the same framed set off `K`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.Bigon

variable {a c a' c' : ℕ}

/-- The rule for points with vectors which turns the vector at a point of the height `z` towards
`(0, -1, 0)` by the amount `χ z`: the vector `ν` becomes `(1 - χ z) ν + χ z (0, -1, 0)`. -/
def reframeRule (χ : ℝ → ℝ) (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (x.1, (1 - χ x.1.2.2) • x.2 + χ x.1.2.2 • ((0, -1, 0) : ℝ × ℝ × ℝ))

/-- The rule of a cut-off function does not move the points. -/
theorem reframeRule_fst (χ : ℝ → ℝ) (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (reframeRule χ x).1 = x.1 :=
  rfl

/-- Where the cut-off function is `1` the rule gives the vector `(0, -1, 0)`. -/
theorem reframeRule_of_eq_one {χ : ℝ → ℝ} {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (h : χ x.1.2.2 = 1) : reframeRule χ x = (x.1, (0, -1, 0)) := by
  rw [reframeRule, h, sub_self, zero_smul, one_smul, zero_add]

/-- The rule of a cut-off function with values in `[0, 1]` sends a positive multiple of
`(0, -1, 0)` to a positive multiple of `(0, -1, 0)`. -/
theorem reframeRule_snd_of_pos {χ : ℝ → ℝ} (h01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {l : ℝ} (hl : 0 < l)
    (e : x.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ)) :
    ∃ l' : ℝ, 0 < l' ∧ (reframeRule χ x).2 = l' • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  refine ⟨(1 - χ x.1.2.2) * l + χ x.1.2.2, ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := h01 x.1.2.2
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0, sub_zero, one_mul, add_zero]
      exact hl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) hl.le) h0
  · show (1 - χ x.1.2.2) • x.2 + χ x.1.2.2 • ((0, -1, 0) : ℝ × ℝ × ℝ) = _
    rw [e, smul_smul, ← add_smul]

/-- **Reframing along a cut-off function of the height.**  If the framing vectors of `B` are
positive multiples of `(0, -1, 0)` at the points where the cut-off function `χ` of the height
does not vanish, then the image of `B` under the rule of `χ` is a framed tangle on the same
tangle, fixed-end isotopic to `B`. -/
theorem exists_reframe_level (B : FramedTangleB a c) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (h : ∀ x ∈ B.framing, χ x.1.2.2 ≠ 0 →
      ∃ l : ℝ, 0 < l ∧ x.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ)) :
    ∃ B₁ : FramedTangleB a c, B₁.toTangleB = B.toTangleB ∧ B.FixedEndIsotopic B₁ ∧
      B₁.framing = reframeRule χ '' B.framing := by
  -- no vector of the segment is tangent
  have key : ∀ (p ν v : ℝ × ℝ × ℝ), (p, ν) ∈ B.framing → (∀ r : ℝ, ν ≠ r • v) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
        (1 - s * χ p.2.2) • ν + (s * χ p.2.2) • ((0, -1, 0) : ℝ × ℝ × ℝ) ≠ r • v := by
    intro p ν v hp hν s hs r
    by_cases h0 : χ p.2.2 = 0
    · rw [h0, mul_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact hν r
    · obtain ⟨l, hl, e⟩ := h (p, ν) hp h0
      have e' : ν = l • ((0, -1, 0) : ℝ × ℝ × ℝ) := e
      obtain ⟨h0', h1'⟩ := h01 p.2.2
      have hpos : 0 < (1 - s * χ p.2.2) * l + s * χ p.2.2 := by
        have h2 : s * χ p.2.2 ≤ 1 := mul_le_one₀ hs.2 h0' h1'
        have h3 : 0 ≤ s * χ p.2.2 := mul_nonneg hs.1 h0'
        rcases h3.eq_or_lt with h3 | h3
        · rw [← h3, sub_zero, one_mul, add_zero]
          exact hl
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h2) hl.le) h3
      intro hr
      rw [e', smul_smul, ← add_smul] at hr
      refine hν (l * ((1 - s * χ p.2.2) * l + s * χ p.2.2)⁻¹ * r) ?_
      rw [mul_smul, ← hr, smul_smul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, e']
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hend : ∀ z : ℝ, (1 - χ z) • ((0, -1, 0) : ℝ × ℝ × ℝ) + χ z • ((0, -1, 0) : ℝ × ℝ × ℝ) =
      (0, -1, 0) := fun z => by rw [← add_smul, sub_add_cancel, one_smul]
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => χ p.2.2 :=
    hχ.comp (contDiff_snd.comp contDiff_snd)
  let B₁ : FramedTangleB a c :=
    { B.toTangleB with
      arcFrame := fun i t => (1 - χ (B.arc i t).2.2) • B.arcFrame i t +
        χ (B.arc i t).2.2 • ((0, -1, 0) : ℝ × ℝ × ℝ)
      circleFrame := fun j t => (1 - χ (B.circle j t).2.2) • B.circleFrame j t +
        χ (B.circle j t).2.2 • ((0, -1, 0) : ℝ × ℝ × ℝ)
      arcFrame_not_tangent := fun i t ht r => by
        have h2 := key _ _ _ (Or.inl ⟨i, t, ht, rfl⟩) (B.arcFrame_not_tangent i t ht) 1 h1 r
        rwa [one_mul] at h2
      arcFrame_zero := fun i => by rw [B.arcFrame_zero, hend]
      arcFrame_one := fun i => by rw [B.arcFrame_one, hend]
      arcFrame_contDiff := fun i =>
        ((contDiff_const.sub (hz.comp (B.arc_contDiff i))).smul (B.arcFrame_contDiff i)).add
          ((hz.comp (B.arc_contDiff i)).smul contDiff_const)
      circleFrame_not_tangent := fun j t r => by
        have h2 := key _ _ _ (Or.inr ⟨j, t, rfl⟩) (B.circleFrame_not_tangent j t) 1 h1 r
        rwa [one_mul] at h2
      circleFrame_periodic := fun j t => by
        show (1 - χ (B.circle j (t + 1)).2.2) • B.circleFrame j (t + 1) +
          χ (B.circle j (t + 1)).2.2 • ((0, -1, 0) : ℝ × ℝ × ℝ) = _
        rw [B.circle_periodic j t, B.circleFrame_periodic j t]
      circleFrame_contDiff := fun j =>
        ((contDiff_const.sub (hz.comp (B.circle_contDiff j))).smul
          (B.circleFrame_contDiff j)).add
          ((hz.comp (B.circle_contDiff j)).smul contDiff_const) }
  refine ⟨B₁, rfl, FramedTangleB.fixedEndIsotopic_of_segment rfl (fun i t ht s hs r => ?_)
    (fun j t s hs r => ?_), ?_⟩
  · have e : B.arcFrame i t + s • (B₁.arcFrame i t - B.arcFrame i t) =
        (1 - s * χ (B.arc i t).2.2) • B.arcFrame i t +
          (s * χ (B.arc i t).2.2) • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
      show B.arcFrame i t + s • ((1 - χ (B.arc i t).2.2) • B.arcFrame i t +
        χ (B.arc i t).2.2 • ((0, -1, 0) : ℝ × ℝ × ℝ) - B.arcFrame i t) = _
      module
    rw [e]
    exact key _ _ _ (Or.inl ⟨i, t, ht, rfl⟩) (B.arcFrame_not_tangent i t ht) s hs r
  · have e : B.circleFrame j t + s • (B₁.circleFrame j t - B.circleFrame j t) =
        (1 - s * χ (B.circle j t).2.2) • B.circleFrame j t +
          (s * χ (B.circle j t).2.2) • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
      show B.circleFrame j t + s • ((1 - χ (B.circle j t).2.2) • B.circleFrame j t +
        χ (B.circle j t).2.2 • ((0, -1, 0) : ℝ × ℝ × ℝ) - B.circleFrame j t) = _
      module
    rw [e]
    exact key _ _ _ (Or.inr ⟨j, t, rfl⟩) (B.circleFrame_not_tangent j t) s hs r
  · ext x
    constructor
    · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
      · exact ⟨(B.arc i t, B.arcFrame i t), Or.inl ⟨i, t, ht, rfl⟩, rfl⟩
      · exact ⟨(B.circle j t, B.circleFrame j t), Or.inr ⟨j, t, rfl⟩, rfl⟩
    · rintro ⟨y, (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, t, ht, rfl⟩
      · exact Or.inr ⟨j, t, rfl⟩

/-- Two framed tangles which are the same framed set off `K` have images under one rule, which
does not move the points, which are the same framed set off `K`. -/
theorem EqOff.image {B B₁ : FramedTangleB a c} {B' B₁' : FramedTangleB a' c'}
    {K : Set (ℝ × ℝ × ℝ)} {J : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (h : EqOff B B' K) (hJ : ∀ x, (J x).1 = x.1) (hB : B₁.toTangleB = B.toTangleB)
    (hB' : B₁'.toTangleB = B'.toTangleB) (hf : B₁.framing = J '' B.framing)
    (hf' : B₁'.framing = J '' B'.framing) : EqOff B₁ B₁' K := by
  obtain ⟨hw, hh, heq⟩ := h
  refine ⟨by rw [hB, hB']; exact hw, by rw [hB, hB']; exact hh, fun x hx => ?_⟩
  rw [hf, hf']
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (heq y (by rwa [hJ] at hx)).1 hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (heq y (by rwa [hJ] at hx)).2 hy, rfl⟩

/-- The cut-off function of the heights between the levels `ζ` and `p`: `0` on the side of `ζ`
away from `p` and `1` on the side of `p` away from `ζ`. -/
def levelCut (ζ p z : ℝ) : ℝ :=
  Real.smoothTransition ((z - ζ) / (p - ζ))

/-- The cut-off function of the heights between two levels is smooth. -/
theorem contDiff_levelCut (ζ p : ℝ) : ContDiff ℝ ∞ (levelCut ζ p) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The cut-off function of the heights between two levels has its values in `[0, 1]`. -/
theorem levelCut_mem_Icc (ζ p z : ℝ) : levelCut ζ p z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Below the lower level `ζ` the cut-off function between `ζ` and `p` vanishes. -/
theorem levelCut_eq_zero_of_le {ζ p z : ℝ} (hp : ζ < p) (hz : z ≤ ζ) : levelCut ζ p z = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) (sub_pos.2 hp).le)

/-- From the upper level `p` on the cut-off function between `ζ` and `p` is `1`. -/
theorem levelCut_eq_one_of_le {ζ p z : ℝ} (hp : ζ < p) (hz : p ≤ z) : levelCut ζ p z = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hp)).2 (sub_le_sub_right hz ζ))

/-- Above the upper level `ζ` the cut-off function between `ζ` and a lower level `q`
vanishes. -/
theorem levelCut_eq_zero_of_ge {ζ q z : ℝ} (hq : q < ζ) (hz : ζ ≤ z) : levelCut ζ q z = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hz) (sub_neg.2 hq).le)

/-- Up to the lower level `q` the cut-off function between `ζ` and `q` is `1`. -/
theorem levelCut_eq_one_of_ge {ζ q z : ℝ} (hq : q < ζ) (hz : z ≤ q) : levelCut ζ q z = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div_of_neg (sub_neg.2 hq)).2 (sub_le_sub_right hz ζ))

/-- **Reframing a picture at the top.**  A framed tangle which is a picture above the level
`ζ` is fixed-end isotopic to its image under the rule of the cut-off function between `ζ` and a
higher level `p`: a picture above `ζ`, on the same tangle, with the framing `(0, -1, 0)` from
the level `p` on. -/
theorem IsPictureAbove.exists_reframe {B : FramedTangleB a c} {ζ p : ℝ}
    {P : Set (ℝ × ℝ × ℝ)} (hB : IsPictureAbove ζ P B) (hp : ζ < p) :
    ∃ B₁ : FramedTangleB a c, B₁.toTangleB = B.toTangleB ∧ B.FixedEndIsotopic B₁ ∧
      B₁.framing = reframeRule (levelCut ζ p) '' B.framing ∧ IsPictureAbove ζ P B₁ ∧
      ∀ x ∈ B₁.framing, p ≤ x.1.2.2 → x.2 = (0, -1, 0) := by
  obtain ⟨hw, hh, hc, hfr⟩ := hB
  have hfr' : ∀ x ∈ B.framing, levelCut ζ p x.1.2.2 ≠ 0 →
      ∃ l : ℝ, 0 < l ∧ x.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ) := fun x hx h0 =>
    hfr x hx (le_of_not_ge fun hle => h0 (levelCut_eq_zero_of_le hp hle))
  obtain ⟨B₁, hB₁, hiso, hf⟩ :=
    exists_reframe_level B (contDiff_levelCut ζ p) (levelCut_mem_Icc ζ p) hfr'
  refine ⟨B₁, hB₁, hiso, hf, ⟨by rw [hB₁]; exact hw, by rw [hB₁]; exact hh, ?_, ?_⟩, ?_⟩
  · rw [hB₁]
    exact hc
  · rw [hf]
    rintro _ ⟨y, hy, rfl⟩ hζ
    obtain ⟨l, hl, e⟩ := hfr y hy hζ
    exact reframeRule_snd_of_pos (levelCut_mem_Icc ζ p) hl e
  · rw [hf]
    rintro _ ⟨y, hy, rfl⟩ hz
    exact congrArg Prod.snd (reframeRule_of_eq_one (x := y) (levelCut_eq_one_of_le hp hz))

/-- **Reframing a picture at the bottom.**  A framed tangle which is a picture below the level
`ζ` is fixed-end isotopic to its image under the rule of the cut-off function between `ζ` and a
lower level `q`: a picture below `ζ`, on the same tangle, with the framing `(0, -1, 0)` up to
the level `q`. -/
theorem IsPictureBelow.exists_reframe {B : FramedTangleB a c} {ζ q : ℝ}
    {P : Set (ℝ × ℝ × ℝ)} (hB : IsPictureBelow ζ P B) (hq : q < ζ) :
    ∃ B₁ : FramedTangleB a c, B₁.toTangleB = B.toTangleB ∧ B.FixedEndIsotopic B₁ ∧
      B₁.framing = reframeRule (levelCut ζ q) '' B.framing ∧ IsPictureBelow ζ P B₁ ∧
      ∀ x ∈ B₁.framing, x.1.2.2 ≤ q → x.2 = (0, -1, 0) := by
  obtain ⟨hw, hh, hc, hfr⟩ := hB
  have hfr' : ∀ x ∈ B.framing, levelCut ζ q x.1.2.2 ≠ 0 →
      ∃ l : ℝ, 0 < l ∧ x.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ) := fun x hx h0 =>
    hfr x hx (le_of_not_ge fun hle => h0 (levelCut_eq_zero_of_ge hq hle))
  obtain ⟨B₁, hB₁, hiso, hf⟩ :=
    exists_reframe_level B (contDiff_levelCut ζ q) (levelCut_mem_Icc ζ q) hfr'
  refine ⟨B₁, hB₁, hiso, hf, ⟨by rw [hB₁]; exact hw, by rw [hB₁]; exact hh, ?_, ?_⟩, ?_⟩
  · rw [hB₁]
    exact hc
  · rw [hf]
    rintro _ ⟨y, hy, rfl⟩ hζ
    obtain ⟨l, hl, e⟩ := hfr y hy hζ
    exact reframeRule_snd_of_pos (levelCut_mem_Icc ζ q) hl e
  · rw [hf]
    rintro _ ⟨y, hy, rfl⟩ hz
    exact congrArg Prod.snd (reframeRule_of_eq_one (x := y) (levelCut_eq_one_of_ge hq hz))

/-- Two pictures above `ζ` which are the same framed set off `K` are, up to fixed-end isotopy,
framed tangles with the same underlying tangles, the same framed set off `K`, and the framing
`(0, -1, 0)` from the level `p` up to the top: their images under one rule. -/
theorem exists_reframe_above {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    {P P' K : Set (ℝ × ℝ × ℝ)} {ζ p : ℝ} (hB : IsPictureAbove ζ P B)
    (hB' : IsPictureAbove ζ P' B') (heq : EqOff B B' K) (hp : ζ < p) :
    ∃ (B₁ : FramedTangleB a c) (B₁' : FramedTangleB a' c'),
      B.FixedEndIsotopic B₁ ∧ B'.FixedEndIsotopic B₁' ∧ B₁.toTangleB = B.toTangleB ∧
      B₁'.toTangleB = B'.toTangleB ∧ EqOff B₁ B₁' K ∧
      IsPictureAbove ζ P B₁ ∧ IsPictureAbove ζ P' B₁' ∧
      (∀ x ∈ B₁.framing, p ≤ x.1.2.2 → x.2 = (0, -1, 0)) ∧
      ∀ x ∈ B₁'.framing, p ≤ x.1.2.2 → x.2 = (0, -1, 0) := by
  obtain ⟨B₁, h1, hiso, hf, hP, hfr⟩ := hB.exists_reframe hp
  obtain ⟨B₁', h1', hiso', hf', hP', hfr'⟩ := hB'.exists_reframe hp
  exact ⟨B₁, B₁', hiso, hiso', h1, h1', heq.image (reframeRule_fst _) h1 h1' hf hf', hP, hP',
    hfr, hfr'⟩

/-- Two pictures below `ζ` which are the same framed set off `K` are, up to fixed-end isotopy,
framed tangles with the same underlying tangles, the same framed set off `K`, and the framing
`(0, -1, 0)` from the bottom up to the level `q`: their images under one rule. -/
theorem exists_reframe_below {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    {P P' K : Set (ℝ × ℝ × ℝ)} {ζ q : ℝ} (hB : IsPictureBelow ζ P B)
    (hB' : IsPictureBelow ζ P' B') (heq : EqOff B B' K) (hq : q < ζ) :
    ∃ (B₁ : FramedTangleB a c) (B₁' : FramedTangleB a' c'),
      B.FixedEndIsotopic B₁ ∧ B'.FixedEndIsotopic B₁' ∧ B₁.toTangleB = B.toTangleB ∧
      B₁'.toTangleB = B'.toTangleB ∧ EqOff B₁ B₁' K ∧
      IsPictureBelow ζ P B₁ ∧ IsPictureBelow ζ P' B₁' ∧
      (∀ x ∈ B₁.framing, x.1.2.2 ≤ q → x.2 = (0, -1, 0)) ∧
      ∀ x ∈ B₁'.framing, x.1.2.2 ≤ q → x.2 = (0, -1, 0) := by
  obtain ⟨B₁, h1, hiso, hf, hP, hfr⟩ := hB.exists_reframe hq
  obtain ⟨B₁', h1', hiso', hf', hP', hfr'⟩ := hB'.exists_reframe hq
  exact ⟨B₁, B₁', hiso, hiso', h1, h1', heq.image (reframeRule_fst _) h1 h1' hf hf', hP, hP',
    hfr, hfr'⟩

end Skein.Bigon
