/-
The pictures of the two smoothings of the crossing of the corner model, piece by piece.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcImage
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerDips
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerSeparation
import Canon.Lemmas.Skein.CrossingModel

/-!
# The corner model: the pictures of the smoothings, piece by piece

The picture `Skein.KCF.cornerSmoothing T` of a smoothing of the new crossing of the corner model
(`Canon.Lemmas.Skein.ChebyshevFrobenius.CornerModel`) is defined by two replacements in the
standard `0`-smoothing.  Here it is written, inside the standard ball, as a union of images of
closed rectangles under explicit strips: the two dips `Skein.KCF.cornerFinger` and
`Skein.KCF.cornerSag` cut at the ball of the new crossing, the strips of the two arcs of the
standard `0`-smoothing cut at the ends of the two dips, and the image of the picture `T` in the
ball of the new crossing.  For the two smoothings the pieces are grouped into the two strands
of the picture.

The parameters of the pieces fit together: the strip of a dip is the flat arm for `τ ≤ -2`, so
that its piece `-4 ≤ τ ≤ -3` is the stub of the arm between the boundary of the standard ball
and the chart of the dip; it ends at `τ = 3`, where the strip of the arc takes over at the
parameter `-12/5`; and the ball of the new crossing cuts the bottoms of the two dips at
`τ = -3/4` and at `τ = 3/4`.

## Main statements

* `Skein.KCF.cornerSmoothing_inter_standardBall`: the picture of a smoothing, for every picture
  `T` which contains the four ends of the standard crossing.
* `Skein.KCF.cornerSmoothing_inftySmoothing_eq_pieces`,
  `Skein.KCF.cornerSmoothing_zeroSmoothing_eq_pieces`: the two strands of the picture of the
  `∞`-smoothing and of the picture of the `0`-smoothing, each as a union of pieces.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open KauffmanSphere

/-! ### The arms of the standard `0`-smoothing -/

/-- The strip of the arc from the western arm to the northern arm, on the western arm. -/
private theorem smoothingStrip_west {T t : ℝ} (hT : T ≤ -(3 / 2)) (ht : |t| ≤ 1) :
    smoothingStrip (axis 2) (axis 1) (T, t) = !₂[T - 1 / 4, t / 4, 0] := by
  rw [smoothingStrip_of_le (Or.inr (by decide)) hT ht]
  ext k
  fin_cases k <;> simp [flatEnd, axis]
  ring

/-- The strip of the arc from the southern arm to the eastern arm, on the southern arm. -/
private theorem smoothingStrip_south {T t : ℝ} (hT : T ≤ -(3 / 2)) (ht : |t| ≤ 1) :
    smoothingStrip (axis 3) (axis 0) (T, t) = !₂[-(t / 4), T - 1 / 4, 0] := by
  rw [smoothingStrip_of_le (Or.inl (by decide)) hT ht]
  ext k
  fin_cases k <;> simp [flatEnd, axis]
  ring

/-- The arc from the western arm to the northern arm stays north of the line `y = -5/2`, and
east of the line `x = -5/2` after the western arm. -/
private theorem le_smoothingStrip_west (T : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    -(5 / 2) ≤ smoothingStrip (axis 2) (axis 1) (T, t) 1 ∧
      (-(3 / 2) ≤ T → -(5 / 2) ≤ smoothingStrip (axis 2) (axis 1) (T, t) 0) := by
  have ht' : |t| ≤ 1 := abs_le.2 ht
  rcases le_or_gt T (9 / 4) with hT2 | hT2
  · rcases le_or_gt T (-(9 / 4)) with hT1 | hT1
    · rw [smoothingStrip_west (by linarith) ht']
      refine ⟨?_, fun h => by linarith⟩
      show -(5 / 2) ≤ t / 4
      linarith [ht.1]
    · have hmem : smoothingStrip (axis 2) (axis 1) (T, t) ∈
          smoothingRegion (axis 2) (axis 1) ∩ crossBox := by
        rw [← image_smoothingStrip (Or.inr (by decide))]
        exact ⟨(T, t), ⟨⟨hT1.le, hT2⟩, ht⟩, rfl⟩
      exact ⟨(abs_le.1 (hmem.2 1)).1, fun _ => (abs_le.1 (hmem.2 0)).1⟩
  · rw [smoothingStrip_of_ge (Or.inr (by decide)) (by linarith) ht']
    constructor
    · show -(5 / 2) ≤ (T + 1 / 4) * (axis 1).2 + t / 4 * (axis 1).1
      simp only [axis, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
    · intro _
      show -(5 / 2) ≤ (T + 1 / 4) * (axis 1).1 - t / 4 * (axis 1).2
      simp only [axis, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith [ht.2]

/-- The arc from the southern arm to the eastern arm stays east of the line `x = -5/2`, and
north of the line `y = -5/2` after the southern arm. -/
private theorem le_smoothingStrip_south (T : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    -(5 / 2) ≤ smoothingStrip (axis 3) (axis 0) (T, t) 0 ∧
      (-(3 / 2) ≤ T → -(5 / 2) ≤ smoothingStrip (axis 3) (axis 0) (T, t) 1) := by
  have ht' : |t| ≤ 1 := abs_le.2 ht
  rcases le_or_gt T (9 / 4) with hT2 | hT2
  · rcases le_or_gt T (-(9 / 4)) with hT1 | hT1
    · rw [smoothingStrip_south (by linarith) ht']
      refine ⟨?_, fun h => by linarith⟩
      show -(5 / 2) ≤ -(t / 4)
      linarith [ht.2]
    · have hmem : smoothingStrip (axis 3) (axis 0) (T, t) ∈
          smoothingRegion (axis 3) (axis 0) ∩ crossBox := by
        rw [← image_smoothingStrip (Or.inl (by decide))]
        exact ⟨(T, t), ⟨⟨hT1.le, hT2⟩, ht⟩, rfl⟩
      exact ⟨(abs_le.1 (hmem.2 0)).1, fun _ => (abs_le.1 (hmem.2 1)).1⟩
  · rw [smoothingStrip_of_ge (Or.inl (by decide)) (by linarith) ht']
    constructor
    · show -(5 / 2) ≤ (T + 1 / 4) * (axis 0).1 - t / 4 * (axis 0).2
      simp only [axis, Matrix.cons_val_zero]
      linarith
    · intro _
      show -(5 / 2) ≤ (T + 1 / 4) * (axis 0).2 + t / 4 * (axis 0).1
      simp only [axis, Matrix.cons_val_zero]
      linarith [ht.1]

/-! ### The charts of the corner model, in coordinates -/

/-- The chart of the finger lies over the piece `-59/20 ≤ x ≤ -53/20` of the western arm. -/
private theorem cornerFingerChart_zero_mem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ cornerFingerChart '' standardBall) : -(59 / 20) ≤ x 0 ∧ x 0 ≤ -(53 / 20) := by
  obtain ⟨p, hp, rfl⟩ := hx
  have := abs_le.1 (hp 0)
  rw [cornerFingerChart_apply_zero]
  constructor <;> linarith

/-- The chart of the sag lies over the piece `-59/20 ≤ y ≤ -53/20` of the southern arm. -/
private theorem cornerSagChart_one_mem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ cornerSagChart '' standardBall) : -(59 / 20) ≤ x 1 ∧ x 1 ≤ -(53 / 20) := by
  obtain ⟨p, hp, rfl⟩ := hx
  have := abs_le.1 (hp 0)
  rw [cornerSagChart_apply_one]
  constructor <;> linarith

/-- The ball of the new crossing lies over the square of half-side `3/80` about the corner. -/
private theorem cornerCross_mem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ cornerCross '' standardBall) :
    (-(14 / 5) - 3 / 80 ≤ x 0 ∧ x 0 ≤ -(14 / 5) + 3 / 80) ∧
      (-(14 / 5) - 3 / 80 ≤ x 1 ∧ x 1 ≤ -(14 / 5) + 3 / 80) := by
  obtain ⟨p, hp, rfl⟩ := hx
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [cornerCross_apply_zero, cornerCross_apply_one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The finger is a part of the picture after the two dips. -/
private theorem cornerFinger_mem_cornerTangle {q : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) : cornerFinger q ∈ cornerTangle :=
  Or.inr (Or.inl ⟨cornerStrip q, ⟨q, hq, rfl⟩, rfl⟩)

/-- The sag is a part of the picture after the two dips. -/
private theorem cornerSag_mem_cornerTangle {q : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) : cornerSag q ∈ cornerTangle :=
  Or.inr (Or.inr ⟨cornerStrip q, ⟨q, hq, rfl⟩, rfl⟩)

/-- The sag lies in its chart. -/
private theorem cornerSag_mem_cornerSagChart {q : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) : cornerSag q ∈ cornerSagChart '' standardBall :=
  ⟨_, (isStripOn_cornerStrip fun j => j.elim0).mem q.1 hq.1 q.2 (abs_le.2 hq.2), rfl⟩

/-- A point of the picture after the two dips in the ball of the new crossing is a point of the
bottom of the sag or of the bottom of the finger. -/
private theorem exists_of_mem_cornerTangle_of_mem_cornerCross {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ cornerTangle) (hX : x ∈ cornerCross '' standardBall) :
    ∃ q ∈ Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ Icc (-1 : ℝ) 1, x = cornerSag q ∨ x = cornerFinger q := by
  have hmem : x ∈ cornerCross '' (crossingTangle ∩ standardBall) := by
    rw [← cornerTangle_inter_cornerCross]
    exact ⟨hx, hX⟩
  obtain ⟨p, ⟨hp, hpB⟩, rfl⟩ := hmem
  have h0 := abs_le.1 (hpB 0)
  have h1 := abs_le.1 (hpB 1)
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp0, hp2⟩
  · have hs := abs_le.1 hp1
    have e : p = overStrip (p 0, 4 * p 1) := by
      ext k
      fin_cases k
      · rfl
      · show p 1 = 4 * p 1 / 4
        ring
      · exact hp2
    refine ⟨(p 0 / 4, 4 * p 1), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, Or.inl ?_⟩
    have e' := cornerCross_overStrip_eq_cornerSag (t := p 0) (s := 4 * p 1)
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    rwa [← e] at e'
  · have hs := abs_le.1 hp0
    have e : p = underStrip (p 1, 4 * p 0) := by
      ext k
      fin_cases k
      · show p 0 = 4 * p 0 / 4
        ring
      · rfl
      · exact hp2
    refine ⟨(-p 1 / 4, 4 * p 0), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      Or.inr ?_⟩
    have e' := cornerCross_underStrip_eq_cornerFinger (t := p 1) (s := 4 * p 0)
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    rwa [← e] at e'

/-- The finger meets the ball of the new crossing in a piece of its bottom only. -/
private theorem abs_le_of_cornerFinger_mem_cornerCross {q : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)
    (hX : cornerFinger q ∈ cornerCross '' standardBall) : |q.1| ≤ 3 / 4 := by
  obtain ⟨q', hq', h | h⟩ :=
    exists_of_mem_cornerTangle_of_mem_cornerCross (cornerFinger_mem_cornerTangle hq) hX
  · have hq'' : q' ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨by linarith [hq'.1.1], by linarith [hq'.1.2]⟩, hq'.2⟩
    have hG : cornerFinger q ∈ cornerSagChart '' standardBall := by
      rw [h]
      exact cornerSag_mem_cornerSagChart hq''
    have hF : cornerFinger q ∈
        cornerFingerChart '' (cornerStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) :=
      ⟨cornerStrip q, ⟨q, hq, rfl⟩, rfl⟩
    exact absurd hG (disjoint_left.1 disjoint_cornerFinger_cornerSagChart hF)
  · rw [injective_cornerFinger h]
    exact abs_le.2 hq'.1

/-- The sag meets the ball of the new crossing in a piece of its bottom only. -/
private theorem abs_le_of_cornerSag_mem_cornerCross {q : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)
    (hX : cornerSag q ∈ cornerCross '' standardBall) : |q.1| ≤ 3 / 4 := by
  obtain ⟨q', hq', h | h⟩ :=
    exists_of_mem_cornerTangle_of_mem_cornerCross (cornerSag_mem_cornerTangle hq) hX
  · rw [injective_cornerSag h]
    exact abs_le.2 hq'.1
  · have hq'' : q' ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨by linarith [hq'.1.1], by linarith [hq'.1.2]⟩, hq'.2⟩
    have hF : cornerSag q ∈
        cornerFingerChart '' (cornerStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
      rw [h]
      exact ⟨cornerStrip q', ⟨q', hq'', rfl⟩, rfl⟩
    exact absurd (cornerSag_mem_cornerSagChart hq)
      (disjoint_left.1 disjoint_cornerFinger_cornerSagChart hF)

/-! ### The pieces of the picture of a smoothing -/

variable {T : Set (EuclideanSpace ℝ (Fin 3))}

/-- The pieces of the finger outside the open ball of the new crossing, with the western stub,
are parts of the picture of a smoothing which contains the four ends of the standard
crossing. -/
private theorem cornerFinger_mem_cornerSmoothing
    (hT : ∀ t s : ℝ, |t| = 3 → |s| ≤ 1 → overStrip (t, s) ∈ T ∧ underStrip (t, s) ∈ T)
    {τ σ : ℝ} (hτ : τ ∈ Icc (-4 : ℝ) 3) (hτ' : 3 / 4 ≤ |τ|) (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    cornerFinger (τ, σ) ∈ cornerSmoothing T ∩ standardBall := by
  have hσ' : |σ| ≤ 1 := abs_le.2 hσ
  rcases eq_or_lt_of_le hτ' with heq | hlt
  · -- on a face of the ball of the new crossing
    have h4 : |-(4 * τ)| = 3 := by
      rw [abs_neg, abs_mul, ← heq]
      norm_num
    have hmem : underStrip (-(4 * τ), σ) ∈ T ∩ standardBall := by
      refine ⟨(hT _ σ h4 hσ').2, fun k => ?_⟩
      fin_cases k
      · show |σ / 4| ≤ 3
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · exact h4.le
      · show |-hill (-(4 * τ))| ≤ 3
        rw [abs_neg]
        exact (abs_hill_le_one _).trans (by norm_num)
    have e : cornerCross (underStrip (-(4 * τ), σ)) = cornerFinger (τ, σ) := by
      rw [cornerCross_underStrip_eq_cornerFinger (by rw [h4]; norm_num) hσ']
      congr 2
      ring
    rw [← e]
    exact ⟨Or.inr ⟨_, hmem, rfl⟩, cornerCross_image_subset ⟨_, hmem.2, rfl⟩⟩
  · rcases le_or_gt (-3) τ with h3 | h3
    · -- the two legs and the bottom outside the ball of the new crossing
      have hq : (τ, σ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨h3, hτ.2⟩, hσ⟩
      refine ⟨Or.inl ⟨cornerFinger_mem_cornerTangle hq, fun hX => ?_⟩,
        cornerFinger_mem_standardBall hq⟩
      exact absurd (abs_le_of_cornerFinger_mem_cornerCross hq hX) (not_le.2 hlt)
    · -- the western stub
      have e := cornerFinger_of_le_abs (τ := τ) (by rw [abs_of_neg (by linarith)]; linarith) σ
      have e' : cornerFinger (τ, σ) =
          smoothingStrip (axis 2) (axis 1) (-(14 / 5) + τ / 20 + 1 / 4, σ) := by
        rw [e, smoothingStrip_west (by linarith) hσ', add_sub_cancel_right]
      have hreg : cornerFinger (τ, σ) ∈ smoothingRegion (axis 2) (axis 1) ∩ standardBall := by
        rw [← image_smoothingStrip_standardBall (Or.inr (by decide)), e']
        exact ⟨_, ⟨⟨by linarith [hτ.1], by linarith⟩, hσ⟩, rfl⟩
      have hz : cornerFinger (τ, σ) ∈ zeroSmoothing := by
        rw [zeroSmoothing_eq_union]
        exact Or.inr hreg.1
      have h0 : cornerFinger (τ, σ) 0 < -(59 / 20) := by
        rw [cornerFinger_apply_zero]
        linarith
      have h1 : -(1 / 4) ≤ cornerFinger (τ, σ) 1 := by
        rw [e]
        show -(1 / 4) ≤ σ / 4
        linarith [hσ.1]
      refine ⟨Or.inl ⟨Or.inl ⟨hz, ?_⟩, fun hX => ?_⟩, hreg.2⟩
      · rintro (hF | hG)
        · linarith [(cornerFingerChart_zero_mem hF).1]
        · linarith [(cornerSagChart_one_mem hG).2]
      · linarith [(cornerCross_mem hX).1.1]

/-- The pieces of the sag outside the open ball of the new crossing, with the southern stub,
are parts of the picture of a smoothing which contains the four ends of the standard
crossing. -/
private theorem cornerSag_mem_cornerSmoothing
    (hT : ∀ t s : ℝ, |t| = 3 → |s| ≤ 1 → overStrip (t, s) ∈ T ∧ underStrip (t, s) ∈ T)
    {τ σ : ℝ} (hτ : τ ∈ Icc (-4 : ℝ) 3) (hτ' : 3 / 4 ≤ |τ|) (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    cornerSag (τ, σ) ∈ cornerSmoothing T ∩ standardBall := by
  have hσ' : |σ| ≤ 1 := abs_le.2 hσ
  rcases eq_or_lt_of_le hτ' with heq | hlt
  · -- on a face of the ball of the new crossing
    have h4 : |4 * τ| = 3 := by
      rw [abs_mul, ← heq]
      norm_num
    have hmem : overStrip (4 * τ, σ) ∈ T ∩ standardBall := by
      refine ⟨(hT _ σ h4 hσ').1, fun k => ?_⟩
      fin_cases k
      · exact h4.le
      · show |σ / 4| ≤ 3
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · exact (abs_hill_le_one _).trans (by norm_num)
    have e : cornerCross (overStrip (4 * τ, σ)) = cornerSag (τ, σ) := by
      rw [cornerCross_overStrip_eq_cornerSag (by rw [h4]; norm_num) hσ']
      congr 2
      ring
    rw [← e]
    exact ⟨Or.inr ⟨_, hmem, rfl⟩, cornerCross_image_subset ⟨_, hmem.2, rfl⟩⟩
  · rcases le_or_gt (-3) τ with h3 | h3
    · -- the two legs and the bottom outside the ball of the new crossing
      have hq : (τ, σ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨h3, hτ.2⟩, hσ⟩
      refine ⟨Or.inl ⟨cornerSag_mem_cornerTangle hq, fun hX => ?_⟩,
        cornerSag_mem_standardBall hq⟩
      exact absurd (abs_le_of_cornerSag_mem_cornerCross hq hX) (not_le.2 hlt)
    · -- the southern stub
      have e := cornerSag_of_le_abs (τ := τ) (by rw [abs_of_neg (by linarith)]; linarith) σ
      have e' : cornerSag (τ, σ) =
          smoothingStrip (axis 3) (axis 0) (-(14 / 5) + τ / 20 + 1 / 4, σ) := by
        rw [e, smoothingStrip_south (by linarith) hσ', add_sub_cancel_right]
      have hreg : cornerSag (τ, σ) ∈ smoothingRegion (axis 3) (axis 0) ∩ standardBall := by
        rw [← image_smoothingStrip_standardBall (Or.inl (by decide)), e']
        exact ⟨_, ⟨⟨by linarith [hτ.1], by linarith⟩, hσ⟩, rfl⟩
      have hz : cornerSag (τ, σ) ∈ zeroSmoothing := by
        rw [zeroSmoothing_eq_union, smoothingRegion_comm (axis 3) (axis 0)]
        exact Or.inl hreg.1
      have h1 : cornerSag (τ, σ) 1 < -(59 / 20) := by
        rw [cornerSag_apply_one]
        linarith
      have h0 : -(1 / 4) ≤ cornerSag (τ, σ) 0 := by
        rw [e]
        show -(1 / 4) ≤ -(σ / 4)
        linarith [hσ.2]
      refine ⟨Or.inl ⟨Or.inl ⟨hz, ?_⟩, fun hX => ?_⟩, hreg.2⟩
      · rintro (hF | hG)
        · linarith [(cornerFingerChart_zero_mem hF).2]
        · linarith [(cornerSagChart_one_mem hG).1]
      · linarith [(cornerCross_mem hX).2.1]

/-- The arc from the western arm to the northern arm, east of the finger, is a part of the
picture of every smoothing. -/
private theorem smoothingStrip_west_mem_cornerSmoothing {τ t : ℝ}
    (hτ : τ ∈ Ioc (-(12 / 5) : ℝ) (11 / 4)) (ht : t ∈ Icc (-1 : ℝ) 1) :
    smoothingStrip (axis 2) (axis 1) (τ, t) ∈ cornerSmoothing T ∩ standardBall := by
  have hreg : smoothingStrip (axis 2) (axis 1) (τ, t) ∈
      smoothingRegion (axis 2) (axis 1) ∩ standardBall := by
    rw [← image_smoothingStrip_standardBall (Or.inr (by decide))]
    exact ⟨_, ⟨⟨by linarith [hτ.1], hτ.2⟩, ht⟩, rfl⟩
  have hz : smoothingStrip (axis 2) (axis 1) (τ, t) ∈ zeroSmoothing := by
    rw [zeroSmoothing_eq_union]
    exact Or.inr hreg.1
  obtain ⟨h1, h0⟩ := le_smoothingStrip_west τ ht
  have h0' : -(53 / 20) < smoothingStrip (axis 2) (axis 1) (τ, t) 0 := by
    rcases le_or_gt τ (-(3 / 2)) with h | h
    · rw [smoothingStrip_west h (abs_le.2 ht)]
      show -(53 / 20) < τ - 1 / 4
      linarith [hτ.1]
    · linarith [h0 h.le]
  refine ⟨Or.inl ⟨Or.inl ⟨hz, ?_⟩, fun hX => ?_⟩, hreg.2⟩
  · rintro (hF | hG)
    · linarith [(cornerFingerChart_zero_mem hF).2]
    · linarith [(cornerSagChart_one_mem hG).2]
  · linarith [(cornerCross_mem hX).1.2]

/-- The arc from the southern arm to the eastern arm, north of the sag, is a part of the
picture of every smoothing. -/
private theorem smoothingStrip_south_mem_cornerSmoothing {τ t : ℝ}
    (hτ : τ ∈ Ioc (-(12 / 5) : ℝ) (11 / 4)) (ht : t ∈ Icc (-1 : ℝ) 1) :
    smoothingStrip (axis 3) (axis 0) (τ, t) ∈ cornerSmoothing T ∩ standardBall := by
  have hreg : smoothingStrip (axis 3) (axis 0) (τ, t) ∈
      smoothingRegion (axis 3) (axis 0) ∩ standardBall := by
    rw [← image_smoothingStrip_standardBall (Or.inl (by decide))]
    exact ⟨_, ⟨⟨by linarith [hτ.1], hτ.2⟩, ht⟩, rfl⟩
  have hz : smoothingStrip (axis 3) (axis 0) (τ, t) ∈ zeroSmoothing := by
    rw [zeroSmoothing_eq_union, smoothingRegion_comm (axis 3) (axis 0)]
    exact Or.inl hreg.1
  obtain ⟨h0, h1⟩ := le_smoothingStrip_south τ ht
  have h1' : -(53 / 20) < smoothingStrip (axis 3) (axis 0) (τ, t) 1 := by
    rcases le_or_gt τ (-(3 / 2)) with h | h
    · rw [smoothingStrip_south h (abs_le.2 ht)]
      show -(53 / 20) < τ - 1 / 4
      linarith [hτ.1]
    · linarith [h1 h.le]
  refine ⟨Or.inl ⟨Or.inl ⟨hz, ?_⟩, fun hX => ?_⟩, hreg.2⟩
  · rintro (hF | hG)
    · linarith [(cornerFingerChart_zero_mem hF).2]
    · linarith [(cornerSagChart_one_mem hG).2]
  · linarith [(cornerCross_mem hX).2.2]

/-- The pieces of the bottom of the finger in the ball of the new crossing. -/
private theorem cornerFinger_mem_cornerCross {τ σ : ℝ} (hτ : |τ| ≤ 3 / 4) (hσ : |σ| ≤ 1) :
    cornerFinger (τ, σ) ∈ cornerCross '' standardBall := by
  have h4 : |-(4 * τ)| ≤ 3 := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  refine ⟨underStrip (-(4 * τ), σ), fun k => ?_, ?_⟩
  · fin_cases k
    · show |σ / 4| ≤ 3
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    · exact h4
    · show |-hill (-(4 * τ))| ≤ 3
      rw [abs_neg]
      exact (abs_hill_le_one _).trans (by norm_num)
  · rw [cornerCross_underStrip_eq_cornerFinger (h4.trans (by norm_num)) hσ]
    congr 2
    ring

/-- The pieces of the bottom of the sag in the ball of the new crossing. -/
private theorem cornerSag_mem_cornerCross {τ σ : ℝ} (hτ : |τ| ≤ 3 / 4) (hσ : |σ| ≤ 1) :
    cornerSag (τ, σ) ∈ cornerCross '' standardBall := by
  have h4 : |4 * τ| ≤ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  refine ⟨overStrip (4 * τ, σ), fun k => ?_, ?_⟩
  · fin_cases k
    · exact h4
    · show |σ / 4| ≤ 3
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    · exact (abs_hill_le_one _).trans (by norm_num)
  · rw [cornerCross_overStrip_eq_cornerSag (h4.trans (by norm_num)) hσ]
    congr 2
    ring

/-- **The picture of a smoothing of the crossing of the corner model, piece by piece.**  Let the
picture `T` contain the four ends of the standard crossing.  Then the picture
`cornerSmoothing T` is, in the standard ball, the union of: the finger up to the ball of the
new crossing, with the western stub; the sag up to that ball, with the southern stub; the
finger after that ball, followed by the arc from the western arm to the northern arm; the sag
after that ball, followed by the arc from the southern arm to the eastern arm; and the image of
`T` in the ball of the new crossing. -/
theorem cornerSmoothing_inter_standardBall
    (hT : ∀ t s : ℝ, |t| = 3 → |s| ≤ 1 → overStrip (t, s) ∈ T ∧ underStrip (t, s) ∈ T) :
    cornerSmoothing T ∩ standardBall =
      cornerFinger '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) ∪
      cornerSag '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) ∪
      (cornerFinger '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        smoothingStrip (axis 2) (axis 1) '' (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) ∪
      (cornerSag '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        smoothingStrip (axis 3) (axis 0) '' (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) ∪
      cornerCross '' (T ∩ standardBall) := by
  apply Subset.antisymm
  · rintro x ⟨⟨hx, hX⟩ | hx, hxB⟩
    · rcases hx with ⟨hz, hFG⟩ | hF | hG
      · -- a point of the `0`-smoothing off the two charts
        rw [zeroSmoothing_eq_union] at hz
        rcases hz with hz | hz
        · -- on the arc from the southern arm to the eastern arm
          have hmem : x ∈ smoothingRegion (axis 3) (axis 0) ∩ standardBall := by
            rw [smoothingRegion_comm (axis 0) (axis 3)]
            exact ⟨hz, hxB⟩
          rw [← image_smoothingStrip_standardBall (Or.inl (by decide))] at hmem
          obtain ⟨⟨τ, t⟩, ⟨hτ, ht⟩, rfl⟩ := hmem
          rcases le_or_gt (-(12 / 5)) τ with h | h
          · exact Or.inl (Or.inr (Or.inr ⟨(τ, t), ⟨⟨h, hτ.2⟩, ht⟩, rfl⟩))
          · have e := smoothingStrip_south (T := τ) (t := t) (by linarith) (abs_le.2 ht)
            have e' : -(14 / 5) + 20 * (τ - 1 / 4 + 14 / 5) / 20 = τ - 1 / 4 := by ring
            by_cases h3 : -(59 / 20) ≤ τ - 1 / 4
            · -- not in the chart of the sag
              refine absurd (Or.inr ⟨!₂[20 * (τ - 1 / 4 + 14 / 5), t / 4, 0], fun k => ?_, ?_⟩) hFG
              · fin_cases k
                · show |20 * (τ - 1 / 4 + 14 / 5)| ≤ 3
                  exact abs_le.2 ⟨by linarith, by linarith⟩
                · show |t / 4| ≤ 3
                  exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
                · show |(0 : ℝ)| ≤ 3
                  norm_num
              · rw [cornerSagChart_flat, e, e']
            · -- the southern stub
              refine Or.inl (Or.inl (Or.inl (Or.inr
                ⟨(20 * (τ - 1 / 4 + 14 / 5), t), ⟨⟨by linarith [hτ.1], by linarith⟩, ht⟩, ?_⟩)))
              rw [cornerSag_of_le_abs (by rw [abs_of_neg (by linarith)]; linarith), e, e']
        · -- on the arc from the western arm to the northern arm
          have hmem : x ∈ smoothingRegion (axis 2) (axis 1) ∩ standardBall := ⟨hz, hxB⟩
          rw [← image_smoothingStrip_standardBall (Or.inr (by decide))] at hmem
          obtain ⟨⟨τ, t⟩, ⟨hτ, ht⟩, rfl⟩ := hmem
          rcases le_or_gt (-(12 / 5)) τ with h | h
          · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨(τ, t), ⟨⟨h, hτ.2⟩, ht⟩, rfl⟩)))
          · have e := smoothingStrip_west (T := τ) (t := t) (by linarith) (abs_le.2 ht)
            have e' : -(14 / 5) + 20 * (τ - 1 / 4 + 14 / 5) / 20 = τ - 1 / 4 := by ring
            by_cases h3 : -(59 / 20) ≤ τ - 1 / 4
            · -- not in the chart of the finger
              refine absurd (Or.inl ⟨!₂[20 * (τ - 1 / 4 + 14 / 5), t / 4, 0], fun k => ?_, ?_⟩) hFG
              · fin_cases k
                · show |20 * (τ - 1 / 4 + 14 / 5)| ≤ 3
                  exact abs_le.2 ⟨by linarith, by linarith⟩
                · show |t / 4| ≤ 3
                  exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
                · show |(0 : ℝ)| ≤ 3
                  norm_num
              · rw [cornerFingerChart_flat, e, e']
            · -- the western stub
              refine Or.inl (Or.inl (Or.inl (Or.inl
                ⟨(20 * (τ - 1 / 4 + 14 / 5), t), ⟨⟨by linarith [hτ.1], by linarith⟩, ht⟩, ?_⟩)))
              rw [cornerFinger_of_le_abs (by rw [abs_of_neg (by linarith)]; linarith), e, e']
      · -- a point of the finger
        obtain ⟨_, ⟨⟨τ, σ⟩, hq, rfl⟩, rfl⟩ := hF
        have hτ : 3 / 4 < |τ| := by
          by_contra hcon
          exact hX (cornerFinger_mem_cornerCross (not_lt.1 hcon) (abs_le.2 hq.2))
        rcases lt_abs.1 hτ with h | h
        · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨(τ, σ), ⟨⟨h.le, hq.1.2⟩, hq.2⟩, rfl⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inl
            ⟨(τ, σ), ⟨⟨by linarith [hq.1.1], by linarith⟩, hq.2⟩, rfl⟩)))
      · -- a point of the sag
        obtain ⟨_, ⟨⟨τ, σ⟩, hq, rfl⟩, rfl⟩ := hG
        have hτ : 3 / 4 < |τ| := by
          by_contra hcon
          exact hX (cornerSag_mem_cornerCross (not_lt.1 hcon) (abs_le.2 hq.2))
        rcases lt_abs.1 hτ with h | h
        · exact Or.inl (Or.inr (Or.inl ⟨(τ, σ), ⟨⟨h.le, hq.1.2⟩, hq.2⟩, rfl⟩))
        · exact Or.inl (Or.inl (Or.inl (Or.inr
            ⟨(τ, σ), ⟨⟨by linarith [hq.1.1], by linarith⟩, hq.2⟩, rfl⟩)))
    · exact Or.inr hx
  · rintro x ((((hx | hx) | hx | hx) | hx | hx) | hx)
    · obtain ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩ := hx
      exact cornerFinger_mem_cornerSmoothing hT ⟨hτ.1, by linarith [hτ.2]⟩
        (by rw [abs_of_neg (by linarith [hτ.2])]; linarith [hτ.2]) hσ
    · obtain ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩ := hx
      exact cornerSag_mem_cornerSmoothing hT ⟨hτ.1, by linarith [hτ.2]⟩
        (by rw [abs_of_neg (by linarith [hτ.2])]; linarith [hτ.2]) hσ
    · obtain ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩ := hx
      exact cornerFinger_mem_cornerSmoothing hT ⟨by linarith [hτ.1], hτ.2⟩
        (by rw [abs_of_pos (by linarith [hτ.1])]; exact hτ.1) hσ
    · obtain ⟨⟨τ, t⟩, ⟨hτ, ht⟩, rfl⟩ := hx
      rcases eq_or_lt_of_le hτ.1 with h | h
      · -- the end of the finger
        have hτ' : τ = -(12 / 5) := h.symm
        have e : smoothingStrip (axis 2) (axis 1) (τ, t) = cornerFinger (3, t) := by
          rw [hτ', smoothingStrip_west (by norm_num) (abs_le.2 ht),
            cornerFinger_of_le_abs (by norm_num)]
          norm_num
        rw [e]
        exact cornerFinger_mem_cornerSmoothing hT ⟨by norm_num, le_rfl⟩ (by norm_num) ht
      · exact smoothingStrip_west_mem_cornerSmoothing ⟨h, hτ.2⟩ ht
    · obtain ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩ := hx
      exact cornerSag_mem_cornerSmoothing hT ⟨by linarith [hτ.1], hτ.2⟩
        (by rw [abs_of_pos (by linarith [hτ.1])]; exact hτ.1) hσ
    · obtain ⟨⟨τ, t⟩, ⟨hτ, ht⟩, rfl⟩ := hx
      rcases eq_or_lt_of_le hτ.1 with h | h
      · -- the end of the sag
        have hτ' : τ = -(12 / 5) := h.symm
        have e : smoothingStrip (axis 3) (axis 0) (τ, t) = cornerSag (3, t) := by
          rw [hτ', smoothingStrip_south (by norm_num) (abs_le.2 ht),
            cornerSag_of_le_abs (by norm_num)]
          norm_num
        rw [e]
        exact cornerSag_mem_cornerSmoothing hT ⟨by norm_num, le_rfl⟩ (by norm_num) ht
      · exact smoothingStrip_south_mem_cornerSmoothing ⟨h, hτ.2⟩ ht
    · exact ⟨Or.inr hx, cornerCross_image_subset (image_mono inter_subset_right hx)⟩

/-! ### The two smoothings -/

/-- The four ends of the standard crossing are ends of the flat cross, outside the box. -/
private theorem ends_mem_flatCross {t s : ℝ} (ht : |t| = 3) (hs : |s| ≤ 1) :
    (overStrip (t, s) ∈ flatCross ∧ overStrip (t, s) ∉ crossBox) ∧
      underStrip (t, s) ∈ flatCross ∧ underStrip (t, s) ∉ crossBox := by
  have hh : hill t = 0 := hill_of_one_le (by rw [ht]; norm_num)
  have hs4 : |s / 4| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  refine ⟨⟨⟨hh, Or.inl hs4⟩, fun hbox => ?_⟩, ⟨?_, Or.inr hs4⟩, fun hbox => ?_⟩
  · have h0 : |t| ≤ 5 / 2 := hbox 0
    rw [ht] at h0
    norm_num at h0
  · show -hill t = 0
    rw [hh, neg_zero]
  · have h1 : |t| ≤ 5 / 2 := hbox 1
    rw [ht] at h1
    norm_num at h1

/-- **The picture of the `∞`-smoothing of the crossing of the corner model.**  In the standard
ball it is the union of two strands.  The first runs from the western arm to the eastern arm:
the western stub and the finger up to the ball of the new crossing, the corner joining the
finger to the sag in that ball, the sag after that ball and the arc from the southern arm to the
eastern arm.  The second runs from the southern arm to the northern arm: the southern stub and
the sag up to the ball of the new crossing, the other corner in that ball, the finger after that
ball and the arc from the western arm to the northern arm. -/
theorem cornerSmoothing_inftySmoothing_eq_pieces :
    cornerSmoothing inftySmoothing ∩ standardBall =
      (cornerFinger '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) ∪
        cornerCross '' (smoothingStrip (axis 1) (axis 0) ''
          (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) ∪
        (cornerSag '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          smoothingStrip (axis 3) (axis 0) '' (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1))) ∪
      (cornerSag '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) ∪
        cornerCross '' (smoothingStrip (axis 2) (axis 3) ''
          (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) ∪
        (cornerFinger '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          smoothingStrip (axis 2) (axis 1) ''
            (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1))) := by
  have hT : ∀ t s : ℝ, |t| = 3 → |s| ≤ 1 →
      overStrip (t, s) ∈ inftySmoothing ∧ underStrip (t, s) ∈ inftySmoothing := by
    intro t s ht hs
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ends_mem_flatCross ht hs
    exact ⟨(mem_inftySmoothing_iff_of_notMem_crossBox h2).2 h1,
      (mem_inftySmoothing_iff_of_notMem_crossBox h4).2 h3⟩
  rw [cornerSmoothing_inter_standardBall hT, inftySmoothing_eq_union, union_inter_distrib_right,
    smoothingRegion_comm (axis 1) (axis 0),
    ← image_smoothingStrip_standardBall (d := 1) (d' := 0) (Or.inr (by decide)),
    ← image_smoothingStrip_standardBall (d := 2) (d' := 3) (Or.inl (by decide)), image_union]
  ext x
  simp only [mem_union]
  tauto

/-- **The picture of the `0`-smoothing of the crossing of the corner model.**  In the standard
ball it is the union of two strands.  The first runs from the western arm to the southern arm:
the western stub and the finger up to the ball of the new crossing, the corner joining the
finger to the sag in that ball, and the sag back to the southern stub.  The second runs from
the eastern arm to the northern arm, with a curl: the arc from the eastern arm to the southern
arm and the sag up to the ball of the new crossing, the other corner in that ball, the finger
after that ball and the arc from the western arm to the northern arm. -/
theorem cornerSmoothing_zeroSmoothing_eq_pieces :
    cornerSmoothing zeroSmoothing ∩ standardBall =
      (cornerFinger '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) ∪
        cornerCross '' (smoothingStrip (axis 1) (axis 2) ''
          (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) ∪
        cornerSag '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1)) ∪
      ((cornerSag '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          smoothingStrip (axis 3) (axis 0) '' (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) ∪
        cornerCross '' (smoothingStrip (axis 0) (axis 3) ''
          (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) ∪
        (cornerFinger '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          smoothingStrip (axis 2) (axis 1) ''
            (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1))) := by
  have hT : ∀ t s : ℝ, |t| = 3 → |s| ≤ 1 →
      overStrip (t, s) ∈ zeroSmoothing ∧ underStrip (t, s) ∈ zeroSmoothing := by
    intro t s ht hs
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ends_mem_flatCross ht hs
    exact ⟨(mem_zeroSmoothing_iff_of_notMem_crossBox h2).2 h1,
      (mem_zeroSmoothing_iff_of_notMem_crossBox h4).2 h3⟩
  rw [cornerSmoothing_inter_standardBall hT]
  nth_rewrite 1 [zeroSmoothing_eq_union]
  rw [union_inter_distrib_right, smoothingRegion_comm (axis 1) (axis 2),
    ← image_smoothingStrip_standardBall (d := 0) (d' := 3) (Or.inr (by decide)),
    ← image_smoothingStrip_standardBall (d := 1) (d' := 2) (Or.inl (by decide)), image_union]
  ext x
  simp only [mem_union]
  tauto

end Skein.KCF
