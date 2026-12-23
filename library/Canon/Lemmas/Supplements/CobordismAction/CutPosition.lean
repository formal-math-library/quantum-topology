import Canon.Lemmas.Supplements.CobordismAction.BeadChart
import Canon.Lemmas.Supplements.CobordismAction.RegionCollapse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Positions round the cores of a standard cell

The strand region of a standard cell is embedded in `ℝ⁷ × ℝ³` so that a neighbourhood of its cores
can be cut out: the coordinates in `ℝ⁷` are, near the strands and the beads, the radial coordinates
of the bead and of the strand, and the coordinates round a bead of `BeadChart`; away from the cores
they are constant.

## Main definitions

* `Supplements.cutPosition q`: the position of the point `q` of the strand region.
-/

open scoped ContDiff Topology
open CobordismSingularities

noncomputable section

namespace Supplements

/-! ### The position -/

/-- The weight of the coordinates round a strand at the square of the distance from it. -/
def lineWeight (r : ℝ) : ℝ := Real.smoothTransition (6 - 8 * r)

/-- The weight of the height over a bead at its square. -/
def heightWeight (r : ℝ) : ℝ := Real.smoothTransition (18 - 32 * r)

/-- The height over a bead, in the scale of `BeadChart`, constant away from the bead. -/
def coreHeight (z : ℝ) : ℝ :=
  heightWeight (z ^ 2) * (100 * z) +
    (1 - heightWeight (z ^ 2)) * (75 * (2 * Real.smoothTransition (2 * z + 1 / 2) - 1))

/-- The coordinates round a bead of the point with the offsets `z`. -/
def coreChart (z : Fin 3 → ℝ) : Fin 5 → ℝ :=
  beadChart ![100 * z 0, 100 * z 1, coreHeight (z 2)]

/-- The position of the point with the offsets `z`. -/
def offsetPosition (z : Fin 3 → ℝ) : Fin 7 → ℝ :=
  ![1, 1, 1, 0, 0, 0, 0] + lineWeight (z 0 ^ 2 + z 1 ^ 2) •
    ![coreChart z 0 - 1, coreChart z 1 - 1, 0, coreChart z 2, coreChart z 3, 0,
      heightWeight (z 2 ^ 2) * coreChart z 4]

/-- The position of a point of the strand region. -/
def cutPosition (q : Fin 3 → ℝ) : Fin 7 → ℝ := offsetPosition (gapVector q)

/-- The height over a bead is a smooth function. -/
theorem contDiff_coreHeight : ContDiff ℝ ∞ coreHeight := by
  have h : ContDiff ℝ ∞ fun z : ℝ => heightWeight (z ^ 2) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  exact (h.mul (contDiff_const.mul contDiff_id)).add ((contDiff_const.sub h).mul
    (contDiff_const.mul ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))).sub contDiff_const)))

/-- The coordinates round a bead are smooth functions. -/
theorem contDiff_coreChart : ContDiff ℝ ∞ coreChart := by
  refine contDiff_beadChart.comp (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul (contDiff_apply ℝ ℝ 0)
  · exact contDiff_const.mul (contDiff_apply ℝ ℝ 1)
  · exact contDiff_coreHeight.comp (contDiff_apply ℝ ℝ 2)

/-- The position is a smooth function of the offsets. -/
theorem contDiff_offsetPosition : ContDiff ℝ ∞ offsetPosition := by
  have hv : ∀ i, ContDiff ℝ ∞ fun z => coreChart z i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_coreChart
  have hz : ∀ i, ContDiff ℝ ∞ fun z : Fin 3 → ℝ => z i := fun i => contDiff_apply ℝ ℝ i
  refine contDiff_const.add ((Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (((hz 0).pow 2).add ((hz 1).pow 2))))).smul (contDiff_pi.2 fun i => ?_))
  fin_cases i
  · exact (hv 0).sub contDiff_const
  · exact (hv 1).sub contDiff_const
  · exact contDiff_const
  · exact hv 2
  · exact hv 3
  · exact contDiff_const
  · exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul ((hz 2).pow 2)))).mul (hv 4)

/-- The weight round a strand is one near it. -/
theorem lineWeight_eq_one {r : ℝ} (h : r ≤ 5 / 8) : lineWeight r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The weight round a strand is zero away from it. -/
theorem lineWeight_eq_zero {r : ℝ} (h : 3 / 4 ≤ r) : lineWeight r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The weight of the height is one near a bead. -/
theorem heightWeight_eq_one {r : ℝ} (h : r ≤ 17 / 32) : heightWeight r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The weight of the height is zero away from a bead. -/
theorem heightWeight_eq_zero {r : ℝ} (h : 9 / 16 ≤ r) : heightWeight r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Away from the bead the height is constant up to its sign. -/
theorem coreHeight_of_le {z : ℝ} (h : 9 / 16 ≤ z ^ 2) : coreHeight z = 75 ∨ coreHeight z = -75 := by
  rw [coreHeight, heightWeight_eq_zero h]
  rcases le_total 0 z with hz | hz
  · rw [Real.smoothTransition.one_of_one_le (by nlinarith)]
    exact Or.inl (by norm_num)
  · rw [Real.smoothTransition.zero_of_nonpos (by nlinarith)]
    exact Or.inr (by norm_num)

/-- Away from the beads the position does not see the height. -/
theorem offsetPosition_eq_of_height {z z' : Fin 3 → ℝ} (h₀ : z 0 = z' 0) (h₁ : z 1 = z' 1)
    (h₂ : 9 / 16 ≤ z 2 ^ 2) (h₂' : 9 / 16 ≤ z' 2 ^ 2) : offsetPosition z = offsetPosition z' := by
  have hc : ∀ i, i ≠ 4 → coreChart z i = coreChart z' i := fun i hi => by
    rw [coreChart, coreChart, h₀, h₁]
    have key : ∀ c, beadChart ![100 * z' 0, 100 * z' 1, -c] i =
        beadChart ![100 * z' 0, 100 * z' 1, c] i := fun c => by
      have h₃ := beadChart_reflect ![100 * z' 0, 100 * z' 1, c]
      rw [show Function.update ![100 * z' 0, 100 * z' 1, c] 2 (-![100 * z' 0, 100 * z' 1, c] 2) =
        ![100 * z' 0, 100 * z' 1, -c] by ext i; fin_cases i <;> simp] at h₃
      rw [h₃, Function.update_of_ne hi]
    rcases coreHeight_of_le h₂ with e | e <;> rcases coreHeight_of_le h₂' with e' | e' <;>
      rw [e, e']
    · exact (key 75).symm
    · exact key 75
  rw [offsetPosition, offsetPosition, h₀, h₁, heightWeight_eq_zero h₂, heightWeight_eq_zero h₂',
    zero_mul, zero_mul, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide)]

/-- The position does not see offsets that are at least one. -/
theorem offsetPosition_congr {z z' : Fin 3 → ℝ}
    (h : ∀ i, z i = z' i ∨ (1 ≤ |z i| ∧ 1 ≤ |z' i|)) : offsetPosition z = offsetPosition z' := by
  have hfar : ∀ {y : Fin 3 → ℝ}, (1 ≤ |y 0| ∨ 1 ≤ |y 1|) →
      offsetPosition y = ![1, 1, 1, 0, 0, 0, 0] := fun {y} hy => by
    have : 3 / 4 ≤ y 0 ^ 2 + y 1 ^ 2 := by
      rcases hy with hy | hy
      · linarith [(one_le_sq_iff_one_le_abs _).2 hy, sq_nonneg (y 1)]
      · linarith [(one_le_sq_iff_one_le_abs _).2 hy, sq_nonneg (y 0)]
    rw [offsetPosition, lineWeight_eq_zero this, zero_smul, add_zero]
  rcases h 0 with h₀ | ⟨h₀, h₀'⟩
  · rcases h 1 with h₁ | ⟨h₁, h₁'⟩
    · rcases h 2 with h₂ | ⟨h₂, h₂'⟩
      · congr 1
        ext i
        fin_cases i <;> assumption
      · exact offsetPosition_eq_of_height h₀ h₁
          (by linarith [(one_le_sq_iff_one_le_abs _).2 h₂])
          (by linarith [(one_le_sq_iff_one_le_abs _).2 h₂'])
    · rw [hfar (Or.inr h₁), hfar (Or.inr h₁')]
  · rw [hfar (Or.inl h₀), hfar (Or.inl h₀')]

/-- The position is a smooth function. -/
theorem contDiff_cutPosition : ContDiff ℝ ∞ cutPosition := by
  have h₁ := contDiff_comp_gapVector (f := fun p : ℝ × (Fin 3 → ℝ) => offsetPosition p.2)
    (contDiff_offsetPosition.comp contDiff_snd) fun _ _ _ h => offsetPosition_congr h
  have h₂ := h₁.comp (contDiff_prodMk_right (0 : ℝ))
  exact h₂

/-! ### The point with a given position -/

/-- The coordinates round a bead that are part of a position. -/
def positionChart (y : Fin 7 → ℝ) : Fin 5 → ℝ := ![y 0, y 1, y 3, y 4, y 6]

/-- The motion from the point with the offsets `z` to the one with the position `y`. -/
def offsetReturn (p : (Fin 7 → ℝ) × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  Real.smoothTransition (5 - 8 * (p.2 0 ^ 2 + p.2 1 ^ 2)) •
    ![beadMap (positionChart p.1) 0 / 100 - p.2 0, beadMap (positionChart p.1) 1 / 100 - p.2 1,
      Real.smoothTransition (17 - 32 * p.2 2 ^ 2) *
        (beadMap (positionChart p.1) 2 / 100 - p.2 2)]

/-- The point of the strand region with the position `y` which a collapse moves to `q`. -/
def cutReturn (p : (Fin 7 → ℝ) × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  p.2 + offsetReturn (p.1, gapVector p.2)

/-- The point with given coordinates is a smooth function. -/
theorem contDiff_beadMap : ContDiff ℝ ∞ beadMap := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_apply ℝ ℝ 2).comp contDiff_beadSystem
  · exact (contDiff_apply ℝ ℝ 3).comp contDiff_beadSystem
  · exact (contDiff_apply ℝ ℝ 4).comp contDiff_beadSystem

/-- The coordinates round a bead are smooth functions of the position. -/
theorem contDiff_positionChart : ContDiff ℝ ∞ positionChart := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_apply ℝ ℝ 0
  · exact contDiff_apply ℝ ℝ 1
  · exact contDiff_apply ℝ ℝ 3
  · exact contDiff_apply ℝ ℝ 4
  · exact contDiff_apply ℝ ℝ 6

/-- The motion is a smooth function. -/
theorem contDiff_offsetReturn : ContDiff ℝ ∞ offsetReturn := by
  have hz : ∀ i, ContDiff ℝ ∞ fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) => p.2 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  have hm : ∀ i, ContDiff ℝ ∞ fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) =>
      beadMap (positionChart p.1) i := fun i =>
    (contDiff_apply ℝ ℝ i).comp (contDiff_beadMap.comp (contDiff_positionChart.comp contDiff_fst))
  have hw : ContDiff ℝ ∞ fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) =>
      Real.smoothTransition (5 - 8 * (p.2 0 ^ 2 + p.2 1 ^ 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul (((hz 0).pow 2).add ((hz 1).pow 2))))
  refine hw.smul (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact ((hm 0).div_const _).sub (hz 0)
  · exact ((hm 1).div_const _).sub (hz 1)
  · exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul ((hz 2).pow 2)))).mul (((hm 2).div_const _).sub (hz 2))

/-- The point with a given position is a smooth function. -/
theorem contDiff_cutReturn : ContDiff ℝ ∞ cutReturn := by
  refine contDiff_snd.add (contDiff_comp_gapVector contDiff_offsetReturn fun y z z' h => ?_)
  have hfar : ∀ {x : Fin 3 → ℝ}, (1 ≤ |x 0| ∨ 1 ≤ |x 1|) →
      offsetReturn (y, x) = 0 := fun {x} hx => by
    rw [offsetReturn, Real.smoothTransition.zero_of_nonpos, zero_smul]
    rcases hx with hx | hx
    · show 5 - 8 * (x 0 ^ 2 + x 1 ^ 2) ≤ 0
      linarith [(one_le_sq_iff_one_le_abs _).2 hx, sq_nonneg (x 1)]
    · show 5 - 8 * (x 0 ^ 2 + x 1 ^ 2) ≤ 0
      linarith [(one_le_sq_iff_one_le_abs _).2 hx, sq_nonneg (x 0)]
  rcases h 0 with h₀ | ⟨h₀, h₀'⟩
  · rcases h 1 with h₁ | ⟨h₁, h₁'⟩
    · rcases h 2 with h₂ | ⟨h₂, h₂'⟩
      · congr 2
        ext i
        fin_cases i <;> assumption
      · have hw : ∀ {x : ℝ}, 1 ≤ |x| → Real.smoothTransition (17 - 32 * x ^ 2) = 0 := fun {x} hx =>
          Real.smoothTransition.zero_of_nonpos (by linarith [(one_le_sq_iff_one_le_abs x).2 hx])
        simp only [offsetReturn, h₀, h₁, hw h₂, hw h₂', zero_mul]
    · rw [hfar (Or.inr h₁), hfar (Or.inr h₁')]
  · rw [hfar (Or.inl h₀), hfar (Or.inl h₀')]

/-- Near the strands the coordinates in a position are those of `BeadChart`. -/
theorem beadMap_offsetPosition {z : Fin 3 → ℝ} (h : z 0 ^ 2 + z 1 ^ 2 ≤ 5 / 8) :
    beadMap (positionChart (offsetPosition z)) 0 = 100 * z 0 ∧
      beadMap (positionChart (offsetPosition z)) 1 = 100 * z 1 ∧
      (z 2 ^ 2 ≤ 17 / 32 → beadMap (positionChart (offsetPosition z)) 2 = 100 * z 2) := by
  have hm : beadMap (coreChart z) = ![100 * z 0, 100 * z 1, coreHeight (z 2)] := beadMap_beadChart _
  have h₀ : ∀ i, i ≠ 4 → positionChart (offsetPosition z) i = coreChart z i := fun i hi => by
    rw [positionChart, offsetPosition, lineWeight_eq_one h, one_smul]
    fin_cases i <;> simp at hi ⊢
  have hs : beadScale (positionChart (offsetPosition z)) = beadScale (coreChart z) := by
    rw [beadScale, beadScale, h₀ 0 (by decide), h₀ 1 (by decide)]
  refine ⟨?_, ?_, fun h₂ => ?_⟩
  · refine Eq.trans ?_ (congrFun hm 0)
    show beadScale _ * _ = beadScale _ * _
    rw [hs, h₀ 2 (by decide)]
  · refine Eq.trans ?_ (congrFun hm 1)
    show beadScale _ * _ = beadScale _ * _
    rw [hs, h₀ 3 (by decide)]
  · have h₃ : positionChart (offsetPosition z) 4 = coreChart z 4 := by
      rw [positionChart, offsetPosition, lineWeight_eq_one h, one_smul, heightWeight_eq_one h₂,
        one_mul]
      simp
    refine Eq.trans ?_ ((congrFun hm 2).trans ?_)
    · show Real.exp _ * _ = Real.exp _ * _
      rw [h₀ 0 (by decide), h₃]
    · show coreHeight (z 2) = _
      rw [coreHeight, heightWeight_eq_one h₂, one_mul, sub_self, zero_mul, add_zero]

/-- **A point is determined by its position and its image under a collapse.** -/
theorem cutReturn_cutPosition {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) (q : Fin 3 → ℝ) :
    cutReturn (cutPosition q, regionCollapse s q) = q := by
  set z := gapVector q with hz
  have hz' : ∀ i, gapOffset (q i) = z i := fun i => rfl
  have hg := gapVector_regionCollapse h₀ h₁ q
  simp only [hz'] at hg
  set w := coreWeight (z 0 ^ 2 + z 1 ^ 2) with hw
  set v := coreWeight (z 2 ^ 2) with hv
  obtain ⟨w₀, w₁⟩ := coreWeight_mem (z 0 ^ 2 + z 1 ^ 2)
  obtain ⟨v₀, v₁⟩ := coreWeight_mem (z 2 ^ 2)
  have hsq : ∀ {θ x : ℝ}, 0 ≤ θ → θ ≤ 1 → ((1 - θ) * x) ^ 2 ≤ x ^ 2 := fun {θ x} h h' => by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg x) (pow_le_one₀ (by linarith) (by linarith))
  have hsw : 0 ≤ s * w ∧ s * w ≤ 1 := ⟨mul_nonneg h₀ w₀, mul_le_one₀ h₁ w₀ w₁⟩
  have hswv : 0 ≤ s * w * v ∧ s * w * v ≤ 1 := ⟨mul_nonneg hsw.1 v₀, mul_le_one₀ hsw.2 v₀ v₁⟩
  -- the last coordinate
  have h2 : z 0 ^ 2 + z 1 ^ 2 ≤ 5 / 8 →
      Real.smoothTransition (17 - 32 * ((1 - s * w * v) * z 2) ^ 2) *
      (beadMap (positionChart (cutPosition q)) 2 / 100 - (1 - s * w * v) * z 2) =
        s * w * v * z 2 := fun hr => by
    rcases le_or_gt (z 2 ^ 2) (1 / 2) with h | h
    · rw [Real.smoothTransition.one_of_one_le (by linarith [hsq (x := z 2) hswv.1 hswv.2]),
        cutPosition, (beadMap_offsetPosition hr).2.2 (by linarith)]
      ring
    · have hv0 : v = 0 := coreWeight_of_le h.le
      rw [hv0, mul_zero, sub_zero, one_mul, zero_mul]
      rcases le_or_gt (z 2 ^ 2) (17 / 32) with h' | h'
      · rw [cutPosition, (beadMap_offsetPosition hr).2.2 h']
        ring
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  have key : offsetReturn (cutPosition q, gapVector (regionCollapse s q)) =
      ![s * w * z 0, s * w * z 1, s * w * v * z 2] := by
    rw [hg]
    rcases le_or_gt (z 0 ^ 2 + z 1 ^ 2) (5 / 8) with hr | hr
    · obtain ⟨e₀, e₁, -⟩ := beadMap_offsetPosition hr
      have hκ : Real.smoothTransition (5 - 8 * (((1 - s * w) * z 0) ^ 2 +
          ((1 - s * w) * z 1) ^ 2)) = 1 ∨ w = 0 := by
        rcases le_or_gt (1 / 2) (z 0 ^ 2 + z 1 ^ 2) with h | h
        · exact Or.inr (coreWeight_of_le h)
        · exact Or.inl (Real.smoothTransition.one_of_one_le
            (by linarith [hsq (x := z 0) hsw.1 hsw.2, hsq (x := z 1) hsw.1 hsw.2]))
      have hmul : ∀ x, Real.smoothTransition (5 - 8 * (((1 - s * w) * z 0) ^ 2 +
          ((1 - s * w) * z 1) ^ 2)) * (s * w * x) = s * w * x := fun x => by
        rcases hκ with h | h
        · rw [h, one_mul]
        · rw [h, mul_zero, zero_mul, mul_zero]
      ext i
      fin_cases i
      · have e : beadMap (positionChart (offsetPosition z)) 0 / 100 - (1 - s * w) * z 0 =
            s * w * z 0 := by
          rw [e₀]
          ring
        exact (congrArg (_ * ·) e).trans (hmul (z 0))
      · have e : beadMap (positionChart (offsetPosition z)) 1 / 100 - (1 - s * w) * z 1 =
            s * w * z 1 := by
          rw [e₁]
          ring
        exact (congrArg (_ * ·) e).trans (hmul (z 1))
      · refine (congrArg (_ * ·) (h2 hr)).trans ?_
        rw [mul_assoc (s * w)]
        exact hmul _
    · have hw0 : w = 0 := coreWeight_of_le (by linarith)
      rw [offsetReturn, hw0]
      ext i
      fin_cases i <;> simp [Real.smoothTransition.zero_of_nonpos
        (show 5 - 8 * (z 0 ^ 2 + z 1 ^ 2) ≤ 0 by linarith)]
  rw [cutReturn, key]
  ext i
  fin_cases i
  · show q 0 - s * (w * z 0) + s * w * z 0 = q 0
    ring
  · show q 1 - s * (w * z 1) + s * w * z 1 = q 1
    ring
  · show q 2 - s * (w * (v * z 2)) + s * w * v * z 2 = q 2
    ring

/-! ### Near the strands and the beads -/

/-- The centre of the gaps at a point. -/
def gapCentreAt (q : Fin 3 → ℝ) : Fin 3 → ℝ := q - gapVector q

/-- The factor of the plane across the strand near a bead. -/
theorem beadScale_le {v : Fin 5 → ℝ} (hv : v ∈ beadSpace) (h : v 0 ≤ 1) :
    0 < beadScale v ∧ beadScale v ≤ 36 := by
  have hu' : upperRise (v 1) ^ 2 ≤ 1 := by
    linarith [hv.2, sq_nonneg (lowerRise (v 0)), sq_nonneg (v 4)]
  have hu : upperRise (v 1) ≤ 1 := (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hu')).2
  have h₁ : Real.exp (v 1) ≤ 9 := (Real.exp_le_exp.2 (le_two_of_upperRise hu')).trans (by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1])
  have h₀ : Real.exp (v 0) ≤ 3 := (Real.exp_le_exp.2 h).trans (by linarith [Real.exp_one_lt_d9])
  have h₂ : upperRise (v 1) * Real.exp (v 0) ≤ 3 := by
    nlinarith [upperRise_nonneg (v 1), Real.exp_pos (v 0)]
  have h₃ : 0 ≤ upperRise (v 1) * Real.exp (v 0) :=
    mul_nonneg (upperRise_nonneg _) (Real.exp_pos _).le
  refine ⟨mul_pos (Real.exp_pos _) (by linarith), ?_⟩
  rw [beadScale]
  nlinarith [Real.exp_pos (v 1)]

/-- The height over a bead is small near the bead alone. -/
theorem abs_lt_of_abs_coreHeight_lt {z : ℝ} (h : |coreHeight z| < 25) : |z| < 1 / 4 := by
  by_contra! hz
  have h₀ := Real.smoothTransition.nonneg (18 - 32 * z ^ 2)
  have h₁ := Real.smoothTransition.le_one (18 - 32 * z ^ 2)
  obtain ⟨h₂, h₃⟩ := abs_lt.1 h
  rw [coreHeight, heightWeight] at h₂ h₃
  rcases le_abs.1 hz with hz | hz
  · rw [Real.smoothTransition.one_of_one_le (x := 2 * z + 1 / 2) (by linarith)] at h₃
    nlinarith
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 * z + 1 / 2) (by linarith)] at h₂
    nlinarith

/-- The position with given coordinates round a bead. -/
def chartPosition (v : Fin 5 → ℝ) : Fin 7 → ℝ := ![v 0, v 1, 1, v 2, v 3, 0, v 4]

/-- The coordinates in a position with given coordinates. -/
theorem positionChart_chartPosition (v : Fin 5 → ℝ) : positionChart (chartPosition v) = v := by
  ext i
  fin_cases i <;> rfl

/-- The position near a strand. -/
theorem offsetPosition_of_le {z : Fin 3 → ℝ} (h : z 0 ^ 2 + z 1 ^ 2 ≤ 5 / 8) : offsetPosition z =
    ![coreChart z 0, coreChart z 1, 1, coreChart z 2, coreChart z 3, 0,
      heightWeight (z 2 ^ 2) * coreChart z 4] := by
  rw [offsetPosition, lineWeight_eq_one h, one_smul]
  ext i
  fin_cases i <;> simp

/-- Where one of the radial coordinates is less than one the weight is not zero, and the coordinate
is that of `BeadChart`. -/
theorem coreChart_lt_one {z : Fin 3 → ℝ} :
    (offsetPosition z 0 < 1 → coreChart z 0 < 1) ∧
      (offsetPosition z 1 < 1 → coreChart z 1 < 1) := by
  have hw : 0 ≤ lineWeight (z 0 ^ 2 + z 1 ^ 2) := Real.smoothTransition.nonneg _
  constructor <;> intro h <;> by_contra! hv
  · have : offsetPosition z 0 = 1 + lineWeight (z 0 ^ 2 + z 1 ^ 2) * (coreChart z 0 - 1) := rfl
    rw [this] at h
    nlinarith
  · have : offsetPosition z 1 = 1 + lineWeight (z 0 ^ 2 + z 1 ^ 2) * (coreChart z 1 - 1) := rfl
    rw [this] at h
    nlinarith

/-- The offsets of the points whose radial coordinate round a bead is less than one. -/
theorem abs_le_of_coreChart_lt {z : Fin 3 → ℝ} (h : coreChart z 0 < 1) :
    z 0 ^ 2 + z 1 ^ 2 ≤ 1 / 4 ∧ z 2 ^ 2 ≤ 1 / 4 ∧ coreHeight (z 2) = 100 * z 2 := by
  have hv : coreChart z ∈ beadSpace := beadChart_mem _
  have hm : beadMap (coreChart z) = ![100 * z 0, 100 * z 1, coreHeight (z 2)] := beadMap_beadChart _
  obtain ⟨hs₀, hs₁⟩ := beadScale_le hv h.le
  have h₀ : beadScale (coreChart z) * coreChart z 2 = 100 * z 0 := congrFun hm 0
  have h₁ : beadScale (coreChart z) * coreChart z 3 = 100 * z 1 := congrFun hm 1
  have h₂ : Real.exp (coreChart z 0) * coreChart z 4 = coreHeight (z 2) := congrFun hm 2
  have hp : coreChart z 2 ^ 2 + coreChart z 3 ^ 2 ≤ 1 := by
    linarith [hv.1, sq_nonneg (lowerRise (coreChart z 1))]
  have hx : |coreChart z 4| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by
    linarith [hv.2, sq_nonneg (lowerRise (coreChart z 0)), sq_nonneg (upperRise (coreChart z 1))])
  have hz : |z 2| < 1 / 4 := by
    refine abs_lt_of_abs_coreHeight_lt ?_
    rw [← h₂, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := (Real.exp_le_exp.2 h.le).trans Real.exp_one_lt_three.le
    nlinarith [abs_nonneg (coreChart z 4), Real.exp_pos (coreChart z 0)]
  have hz2 : z 2 ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (z 2)]
  refine ⟨?_, hz2, ?_⟩
  · have : (100 * z 0) ^ 2 + (100 * z 1) ^ 2 ≤ 36 ^ 2 := by
      rw [← h₀, ← h₁, mul_pow, mul_pow, ← mul_add]
      calc _ ≤ beadScale (coreChart z) ^ 2 * 1 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
        _ ≤ 36 ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ hs₀.le hs₁ 2
    nlinarith
  · rw [coreHeight, heightWeight_eq_one (by linarith), one_mul, sub_self, zero_mul, add_zero]

/-- **The positions near a bead** are the coordinates of `BeadChart`, and the collapse moves the
points to the bead. -/
theorem cutPosition_of_lt_bead {q : Fin 3 → ℝ} (h : cutPosition q 0 < 1) :
    positionChart (cutPosition q) ∈ beadSpace ∧
      chartPosition (positionChart (cutPosition q)) = cutPosition q ∧
      beadMap (positionChart (cutPosition q)) = (100 : ℝ) • gapVector q ∧
      regionCollapse 1 q = gapCentreAt q := by
  obtain ⟨h₀, h₂, h₃⟩ := abs_le_of_coreChart_lt (coreChart_lt_one.1 h)
  have e : cutPosition q = chartPosition (coreChart (gapVector q)) := by
    rw [cutPosition, offsetPosition_of_le (by linarith), heightWeight_eq_one (by linarith), one_mul]
    rfl
  rw [e, positionChart_chartPosition]
  refine ⟨beadChart_mem _, rfl, (beadMap_beadChart _).trans ?_, ?_⟩
  · rw [h₃]
    ext i
    fin_cases i <;> rfl
  · have hw : coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by
        change 1 ≤ 2 - 4 * (gapVector q 0 ^ 2 + gapVector q 1 ^ 2)
        linarith)
    have hv : coreWeight (gapOffset (q 2) ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by
        change 1 ≤ 2 - 4 * gapVector q 2 ^ 2
        linarith)
    rw [regionCollapse, one_smul, coreDisplacement, hw, hv, one_smul, gapCentreAt]
    congr 1
    ext i
    fin_cases i <;> simp [gapVector]

/-- Small offsets of a point which is displaced from a centre. -/
theorem gapVector_add {c z : Fin 3 → ℝ} (hc : gapVector c = 0) (hz : ∀ i, |z i| < 2) :
    gapVector (c + z) = z := by
  ext i
  have h₀ : gapOffset (c i) = 0 := congrFun hc i
  have := gapOffset_sub (x := c i) (d := -z i) (by rw [h₀, zero_sub, neg_neg]; exact hz i)
  rw [h₀, zero_sub, neg_neg, sub_neg_eq_add] at this
  exact this

/-- The size of the points of `ℝ³` near a bead. -/
theorem abs_beadMap_le {v : Fin 5 → ℝ} (hv : v ∈ beadSpace) (h : v 0 ≤ 1) :
    beadMap v 0 ^ 2 + beadMap v 1 ^ 2 ≤ 36 ^ 2 ∧ |beadMap v 2| ≤ 3 := by
  obtain ⟨hs₀, hs₁⟩ := beadScale_le hv h
  have hp : v 2 ^ 2 + v 3 ^ 2 ≤ 1 := by linarith [hv.1, sq_nonneg (lowerRise (v 1))]
  have hx : |v 4| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by
    linarith [hv.2, sq_nonneg (lowerRise (v 0)), sq_nonneg (upperRise (v 1))])
  constructor
  · change (beadScale v * v 2) ^ 2 + (beadScale v * v 3) ^ 2 ≤ _
    rw [mul_pow, mul_pow, ← mul_add]
    calc _ ≤ beadScale v ^ 2 * 1 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ ≤ 36 ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ hs₀.le hs₁ 2
  · change |Real.exp (v 0) * v 4| ≤ 3
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have := (Real.exp_le_exp.2 h).trans Real.exp_one_lt_three.le
    nlinarith [abs_nonneg (v 4), Real.exp_pos (v 0)]

/-- Every point with coordinates round a bead occurs near the bead. -/
theorem cutPosition_add_beadMap {c : Fin 3 → ℝ} (hc : gapVector c = 0) {v : Fin 5 → ℝ}
    (hv : v ∈ beadSpace) (h : v 0 < 1) :
    cutPosition (c + (1 / 100 : ℝ) • beadMap v) = chartPosition v ∧
      regionCollapse 1 (c + (1 / 100 : ℝ) • beadMap v) = c := by
  obtain ⟨h₀, h₁⟩ := abs_beadMap_le hv h.le
  obtain ⟨h₂, h₃⟩ := abs_le.1 h₁
  have hz : gapVector (c + (1 / 100 : ℝ) • beadMap v) = (1 / 100 : ℝ) • beadMap v := by
    refine gapVector_add hc fun i => ?_
    have hi : beadMap v i ^ 2 ≤ 36 ^ 2 := by
      fin_cases i
      · change beadMap v 0 ^ 2 ≤ _
        linarith [sq_nonneg (beadMap v 1)]
      · change beadMap v 1 ^ 2 ≤ _
        linarith [sq_nonneg (beadMap v 0)]
      · change beadMap v 2 ^ 2 ≤ _
        nlinarith
    have := abs_le_of_sq_le_sq hi (by norm_num)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    linarith
  have hz2 : ((1 / 100 : ℝ) • beadMap v) 2 ^ 2 ≤ 1 / 4 := by
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    nlinarith
  have hch : coreChart ((1 / 100 : ℝ) • beadMap v) = v := by
    refine Eq.trans ?_ (beadChart_beadMap hv)
    rw [coreChart, coreHeight, heightWeight_eq_one (by linarith), one_mul, sub_self, zero_mul,
      add_zero]
    congr 1
    ext i
    fin_cases i <;> simp
  have e : cutPosition (c + (1 / 100 : ℝ) • beadMap v) = chartPosition v := by
    rw [cutPosition, hz, offsetPosition_of_le, hch, heightWeight_eq_one (by linarith), one_mul]
    · rfl
    · rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_pow, mul_pow]
      linarith
  refine ⟨e, ?_⟩
  have := (cutPosition_of_lt_bead (q := c + (1 / 100 : ℝ) • beadMap v) (by rw [e]; exact h)).2.2.2
  rw [this, gapCentreAt, hz, add_sub_cancel_right]

/-- The point of the core over the same height. -/
def coreLine (q : Fin 3 → ℝ) : Fin 3 → ℝ := ![q 0 - gapOffset (q 0), q 1 - gapOffset (q 1), q 2]

/-- **The positions near a strand** are a point of the plane across it and a position on it. -/
theorem cutPosition_of_lt_strand {q : Fin 3 → ℝ} (h : cutPosition q 1 < 1) :
    lowerRise (cutPosition q 1) ^ 2 + (cutPosition q 3 ^ 2 + cutPosition q 4 ^ 2) = 1 ∧
      cutPosition q 0 = cutPosition (coreLine q) 0 ∧ cutPosition q 2 = 1 ∧ cutPosition q 5 = 0 ∧
      cutPosition q 6 = cutPosition (coreLine q) 6 ∧
      regionCollapse 1 q = regionCollapse 1 (coreLine q) := by
  set z := gapVector q with hz
  have h₁ : coreChart z 1 < 1 := coreChart_lt_one.2 h
  have hv : coreChart z ∈ beadSpace := beadChart_mem _
  have hm : beadMap (coreChart z) = ![100 * z 0, 100 * z 1, coreHeight (z 2)] := beadMap_beadChart _
  have hs : beadScale (coreChart z) = Real.exp (coreChart z 1) := by
    rw [beadScale, upperRise_eq_zero h₁.le, zero_mul, add_zero, mul_one]
  have e₀ : beadScale (coreChart z) * coreChart z 2 = 100 * z 0 := congrFun hm 0
  have e₁ : beadScale (coreChart z) * coreChart z 3 = 100 * z 1 := congrFun hm 1
  have hp : coreChart z 2 ^ 2 + coreChart z 3 ^ 2 ≤ 1 := by
    linarith [hv.1, sq_nonneg (lowerRise (coreChart z 1))]
  have hP : (100 * z 0) ^ 2 + (100 * z 1) ^ 2 ≤ Real.exp 1 ^ 2 := by
    rw [← e₀, ← e₁, hs, mul_pow, mul_pow, ← mul_add]
    calc _ ≤ Real.exp (coreChart z 1) ^ 2 * 1 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ ≤ Real.exp 1 ^ 2 := by
        rw [mul_one]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 h₁.le) 2
  have hz0 : z 0 ^ 2 + z 1 ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
    nlinarith
  have hl : gapVector (coreLine q) = ![0, 0, z 2] := by
    ext i
    fin_cases i
    · exact gapOffset_sub_self _
    · exact gapOffset_sub_self _
    · rfl
  have e : cutPosition q = ![coreChart z 0, coreChart z 1, 1, coreChart z 2, coreChart z 3, 0,
      heightWeight (z 2 ^ 2) * coreChart z 4] := offsetPosition_of_le (by linarith)
  have e' : cutPosition (coreLine q) = ![coreChart ![0, 0, z 2] 0, coreChart ![0, 0, z 2] 1, 1,
      coreChart ![0, 0, z 2] 2, coreChart ![0, 0, z 2] 3, 0,
      heightWeight (z 2 ^ 2) * coreChart ![0, 0, z 2] 4] := by
    rw [cutPosition, hl, offsetPosition_of_le (by norm_num)]
    rfl
  have h₃ := beadChart_eq_in_tube (q := ![100 * z 0, 100 * z 1, coreHeight (z 2)]) hP
    (q' := ![100 * ![0, 0, z 2] 0, 100 * ![0, 0, z 2] 1, coreHeight (z 2)])
      (by simp [(Real.exp_pos _).le])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]
    exact hv.1
  · rw [e, e']
    exact congrFun h₃ 0
  · rw [e]
    rfl
  · rw [e]
    rfl
  · rw [e, e']
    exact congrArg (heightWeight (z 2 ^ 2) * ·) (congrFun h₃ 4)
  · have hw : coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by
        change 1 ≤ 2 - 4 * (z 0 ^ 2 + z 1 ^ 2)
        linarith)
    have hw' : coreWeight (gapOffset (coreLine q 0) ^ 2 + gapOffset (coreLine q 1) ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by
        rw [show gapOffset (coreLine q 0) = 0 from congrFun hl 0,
          show gapOffset (coreLine q 1) = 0 from congrFun hl 1]
        norm_num)
    rw [regionCollapse, regionCollapse, one_smul, one_smul, coreDisplacement, coreDisplacement, hw,
      hw', one_smul, one_smul]
    ext i
    fin_cases i
    · show q 0 - gapOffset (q 0) = q 0 - gapOffset (q 0) - gapOffset (q 0 - gapOffset (q 0))
      rw [gapOffset_sub_self, sub_zero]
    · show q 1 - gapOffset (q 1) = q 1 - gapOffset (q 1) - gapOffset (q 1 - gapOffset (q 1))
      rw [gapOffset_sub_self, sub_zero]
    · rfl

/-- Every point of the plane across a strand occurs near the strand. -/
theorem cutPosition_add_across {c : Fin 3 → ℝ} (h₀ : gapOffset (c 0) = 0) (h₁ : gapOffset (c 1) = 0)
    {a : ℝ} (ha : a < 1) {p : Fin 2 → ℝ} (hp : lowerRise a ^ 2 + (p 0 ^ 2 + p 1 ^ 2) = 1) :
    cutPosition (c + (Real.exp a / 100) • ![p 0, p 1, 0]) =
        ![cutPosition c 0, a, 1, p 0, p 1, 0, cutPosition c 6] ∧
      regionCollapse 1 (c + (Real.exp a / 100) • ![p 0, p 1, 0]) = regionCollapse 1 c := by
  set q := c + (Real.exp a / 100) • ![p 0, p 1, 0] with hq
  set h := coreHeight (gapOffset (c 2)) with hh
  have hexp : Real.exp a ≤ 3 := (Real.exp_le_exp.2 ha.le).trans Real.exp_one_lt_three.le
  have hpi : ∀ i, |p i| ≤ 1 := fun i => (sq_le_one_iff_abs_le_one _).1 (by
    fin_cases i
    · change p 0 ^ 2 ≤ 1
      linarith [sq_nonneg (lowerRise a), sq_nonneg (p 1)]
    · change p 1 ^ 2 ≤ 1
      linarith [sq_nonneg (lowerRise a), sq_nonneg (p 0)])
  have hsmall : ∀ i, |Real.exp a / 100 * p i| ≤ 3 / 100 := fun i => by
    rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos a) (by norm_num))]
    nlinarith [hpi i, abs_nonneg (p i), Real.exp_pos a]
  have hadd : ∀ {x y : ℝ}, gapOffset x = 0 → |y| ≤ 3 / 100 →
      gapOffset (x + y) = y := fun {x y} hx hy => by
    have := gapOffset_sub (x := x) (d := -y) (by rw [hx, zero_sub, neg_neg]; linarith)
    rwa [hx, zero_sub, neg_neg, sub_neg_eq_add] at this
  have hgc : gapVector c = ![0, 0, gapOffset (c 2)] := by
    ext i
    fin_cases i <;> [exact h₀; exact h₁; rfl]
  have hgq : gapVector q = ![Real.exp a / 100 * p 0, Real.exp a / 100 * p 1, gapOffset (c 2)] := by
    ext i
    fin_cases i
    · exact hadd h₀ (hsmall 0)
    · exact hadd h₁ (hsmall 1)
    · show gapOffset (c 2 + Real.exp a / 100 * 0) = gapOffset (c 2)
      rw [mul_zero, add_zero]
  -- the coordinates at the core
  set u := beadChart ![0, 0, h] with hu
  have hus : u ∈ beadSpace := beadChart_mem _
  have hum : beadMap u = ![0, 0, h] := beadMap_beadChart _
  have hsc : beadScale u ≠ 0 := (mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (upperRise_nonneg _) (Real.exp_pos _).le))).ne'
  have hu2 : u 2 = 0 := (mul_eq_zero.1 (congrFun hum 0 : beadScale u * u 2 = 0)).resolve_left hsc
  have hu3 : u 3 = 0 := (mul_eq_zero.1 (congrFun hum 1 : beadScale u * u 3 = 0)).resolve_left hsc
  have hu1 : upperRise (u 1) = 0 := by
    refine upperRise_eq_zero ?_
    by_contra! hlt
    have h₂ := hus.1
    rw [hu2, hu3, lowerRise, Real.smoothTransition.zero_of_nonpos (by linarith)] at h₂
    norm_num at h₂
  have hvs : ![u 0, a, p 0, p 1, u 4] ∈ beadSpace := by
    refine ⟨hp, ?_⟩
    show lowerRise (u 0) ^ 2 + upperRise a ^ 2 + u 4 ^ 2 = 1
    rw [upperRise_eq_zero ha.le, ← hu1]
    exact hus.2
  have hchart : coreChart (gapVector q) = ![u 0, a, p 0, p 1, u 4] := by
    rw [← beadChart_beadMap hvs, coreChart, hgq]
    congr 1
    ext i
    fin_cases i
    · show 100 * (Real.exp a / 100 * p 0) = Real.exp a * (1 + upperRise a * Real.exp (u 0)) * p 0
      rw [upperRise_eq_zero ha.le]
      ring
    · show 100 * (Real.exp a / 100 * p 1) = Real.exp a * (1 + upperRise a * Real.exp (u 0)) * p 1
      rw [upperRise_eq_zero ha.le]
      ring
    · exact (congrFun hum 2).symm
  have hchart' : coreChart (gapVector c) = u := by
    rw [coreChart, hgc, hu]
    congr 1
    ext i
    fin_cases i <;> simp [hh]
  have hz : gapVector q 0 ^ 2 + gapVector q 1 ^ 2 ≤ 5 / 8 := by
    rw [hgq]
    have h₂ := abs_le.1 (hsmall 0)
    have h₃ := abs_le.1 (hsmall 1)
    show (Real.exp a / 100 * p 0) ^ 2 + (Real.exp a / 100 * p 1) ^ 2 ≤ 5 / 8
    nlinarith
  have e' : cutPosition c =
      ![u 0, u 1, 1, u 2, u 3, 0, heightWeight (gapOffset (c 2) ^ 2) * u 4] := by
    rw [cutPosition, offsetPosition_of_le (by rw [hgc]; norm_num), hchart', hgc]
    rfl
  have e : cutPosition q = ![cutPosition c 0, a, 1, p 0, p 1, 0, cutPosition c 6] := by
    rw [e', cutPosition, offsetPosition_of_le hz, hchart, hgq]
    rfl
  refine ⟨e, ?_⟩
  have h₂ := (cutPosition_of_lt_strand (q := q) (by rw [e]; exact ha)).2.2.2.2.2
  rw [h₂]
  congr 1
  ext i
  fin_cases i
  · show q 0 - gapVector q 0 = c 0
    rw [hgq]
    show c 0 + Real.exp a / 100 * p 0 - Real.exp a / 100 * p 0 = c 0
    ring
  · show q 1 - gapVector q 1 = c 1
    rw [hgq]
    show c 1 + Real.exp a / 100 * p 1 - Real.exp a / 100 * p 1 = c 1
    ring
  · show c 2 + Real.exp a / 100 * 0 = c 2
    ring

end Supplements
