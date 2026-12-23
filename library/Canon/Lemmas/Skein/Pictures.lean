import Canon.Skein.Module
import Canon.Lemmas.Skein.GridAnalysis
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The standard pictures of the skein relations

Elementary facts on the subsets of `ℝ³` used in the definition of the Kauffman bracket skein
module: the two bands of the standard crossing, the two bands of each of its smoothings, and the
standard flat annulus, all inside the standard ball (a cube).

Each smoothing meets the standard ball in two disjoint compact connected bands
(`Skein.smoothingArc`), and each of these contains one end of the upper band and one end of the
lower band of the crossing; which ends are joined distinguishes the two smoothings.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-! ### The auxiliary functions -/


/-- The hill function vanishes where `x² ≥ 1`. -/
theorem hill_eq_zero {x : ℝ} (h : 1 ≤ x * x) : hill x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The hill function is positive where `x² < 1`. -/
theorem hill_pos {x : ℝ} (h : x * x < 1) : 0 < hill x :=
  Real.smoothTransition.pos_of_pos (by linarith)

/-! ### The two bands of the standard crossing -/

/-- First coordinate of a point of the upper band. -/
@[simp]
theorem overStrip_apply_zero (p : ℝ × ℝ) : overStrip p 0 = p.1 := by
  simp [overStrip]

/-- Second coordinate of a point of the upper band. -/
@[simp]
theorem overStrip_apply_one (p : ℝ × ℝ) : overStrip p 1 = p.2 / 4 := by
  simp [overStrip]

/-- Third coordinate of a point of the upper band. -/
@[simp]
theorem overStrip_apply_two (p : ℝ × ℝ) : overStrip p 2 = hill p.1 := by
  simp [overStrip]

/-- First coordinate of a point of the lower band. -/
@[simp]
theorem underStrip_apply_zero (p : ℝ × ℝ) : underStrip p 0 = p.2 / 4 := by
  simp [underStrip]

/-- Second coordinate of a point of the lower band. -/
@[simp]
theorem underStrip_apply_one (p : ℝ × ℝ) : underStrip p 1 = p.1 := by
  simp [underStrip]

/-- Third coordinate of a point of the lower band. -/
@[simp]
theorem underStrip_apply_two (p : ℝ × ℝ) : underStrip p 2 = -hill p.1 := by
  simp [underStrip]

/-- The parametrisation of the upper band is continuous. -/
theorem continuous_overStrip : Continuous overStrip := by
  unfold overStrip
  have := contDiff_hill.continuous
  fun_prop

/-- The parametrisation of the lower band is continuous. -/
theorem continuous_underStrip : Continuous underStrip := by
  unfold underStrip
  have := contDiff_hill.continuous
  fun_prop

/-- The parametrisation of the upper band is injective. -/
theorem overStrip_injective : Function.Injective overStrip := by
  intro p q h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp only [overStrip_apply_zero, overStrip_apply_one] at h0 h1
  exact Prod.ext h0 (by linarith)

/-- The parametrisation of the lower band is injective. -/
theorem underStrip_injective : Function.Injective underStrip := by
  intro p q h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp only [underStrip_apply_zero, underStrip_apply_one] at h0 h1
  exact Prod.ext h1 (by linarith)

/-- Membership in the standard ball, coordinate by coordinate. -/
theorem mem_standardBall_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ standardBall ↔ |p 0| ≤ 3 ∧ |p 1| ≤ 3 ∧ |p 2| ≤ 3 := by
  unfold standardBall
  simp only [mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

/-- The rectangle `[-3, 3] × [-1, 1]` of the upper band lies in the standard ball. -/
theorem overStrip_mem_standardBall {p : ℝ × ℝ} (hp : p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    overStrip p ∈ standardBall := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  rw [mem_standardBall_iff]
  simp only [overStrip_apply_zero, overStrip_apply_one, overStrip_apply_two]
  refine ⟨abs_le.mpr ⟨h1, h2⟩, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hill_nonneg p.1]
  · linarith [hill_le_one p.1]

/-- The rectangle `[-3, 3] × [-1, 1]` of the lower band lies in the standard ball. -/
theorem underStrip_mem_standardBall {p : ℝ × ℝ} (hp : p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    underStrip p ∈ standardBall := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  rw [mem_standardBall_iff]
  simp only [underStrip_apply_zero, underStrip_apply_one, underStrip_apply_two]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨h1, h2⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hill_le_one p.1]
  · linarith [hill_nonneg p.1]

/-- The upper and the lower band of the standard crossing are disjoint. -/
theorem overStrip_ne_underStrip {p q : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    overStrip p ≠ underStrip q := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [overStrip_apply_one, underStrip_apply_one, overStrip_apply_two,
    underStrip_apply_two] at h1 h2
  have hq : q.1 * q.1 < 1 := by
    rw [← h1]
    nlinarith [hp.1, hp.2]
  linarith [hill_pos hq, hill_nonneg p.1]

/-- Inside the standard ball the standard crossing is the union of the two rectangles
`[-3, 3] × [-1, 1]` of its upper and of its lower band. -/
theorem crossingTangle_inter_standardBall :
    crossingTangle ∩ standardBall =
      overStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        underStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  ext p
  constructor
  · rintro ⟨hp | hp, hC⟩
    · left
      rw [mem_standardBall_iff] at hC
      obtain ⟨h1, h2⟩ := hp
      refine ⟨(p 0, 4 * p 1), ⟨abs_le.mp hC.1, ?_⟩, ?_⟩
      · have := abs_le.mp h1
        constructor <;> linarith [this.1, this.2]
      · ext i
        fin_cases i
        · simp
        · simp
        · simp [h2]
    · right
      rw [mem_standardBall_iff] at hC
      obtain ⟨h1, h2⟩ := hp
      refine ⟨(p 1, 4 * p 0), ⟨abs_le.mp hC.2.1, ?_⟩, ?_⟩
      · have := abs_le.mp h1
        constructor <;> linarith [this.1, this.2]
      · ext i
        fin_cases i
        · simp
        · simp
        · simp [h2]
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · refine ⟨Or.inl ⟨?_, ?_⟩, overStrip_mem_standardBall hq⟩
      · simp only [overStrip_apply_one]
        exact abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      · simp
    · refine ⟨Or.inr ⟨?_, ?_⟩, underStrip_mem_standardBall hq⟩
      · simp only [underStrip_apply_zero]
        exact abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      · simp


/-! ### The bands of the smoothings -/

/-- One of the two bands of a standard smoothing, inside the standard ball: the points of the
plane `z = 0` in the standard ball with `|v - smoothAbs u| ≤ 1/2`, where `v = α x + β y` and
`u = β y - α x` for two signs `α` and `β`.  It joins the end `x = 3 α` of the upper band of the
standard crossing to the end `y = 3 β` of its lower band. -/
def smoothingArc (α β : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p ∈ standardBall ∧ p 2 = 0 ∧
    |α * p 0 + β * p 1 - smoothAbs (β * p 1 - α * p 0)| ≤ 1 / 2}

/-- The bands of the smoothings lie in the standard ball. -/
theorem smoothingArc_subset_standardBall (α β : ℝ) : smoothingArc α β ⊆ standardBall :=
  fun _ hp => hp.1

/-- Inside the standard ball the `0`-smoothing consists of two bands: one joins the negative end of
the upper band of the crossing to the positive end of the lower band, the other joins the
positive end of the upper band to the negative end of the lower band. -/
theorem zeroSmoothing_inter_standardBall :
    zeroSmoothing ∩ standardBall = smoothingArc (-1) 1 ∪ smoothingArc 1 (-1) := by
  ext p
  have hg := one_le_smoothAbs (p 0 + p 1)
  have e1 : (1 : ℝ) * p 1 - -1 * p 0 = p 0 + p 1 := by ring
  have e2 : -1 * p 1 - 1 * p 0 = -(p 0 + p 1) := by ring
  simp only [zeroSmoothing, smoothingArc, mem_inter_iff, mem_union, mem_ofPred_eq, e1, e2,
    smoothAbs_neg]
  constructor
  · rintro ⟨⟨h2, h⟩, hC⟩
    rcases abs_cases (p 1 - p 0) with ⟨h3, -⟩ | ⟨h3, -⟩
    · left
      refine ⟨hC, h2, ?_⟩
      rw [h3] at h
      rw [show -1 * p 0 + 1 * p 1 = p 1 - p 0 by ring]
      exact h
    · right
      refine ⟨hC, h2, ?_⟩
      rw [h3] at h
      rw [show 1 * p 0 + -1 * p 1 = -(p 1 - p 0) by ring]
      exact h
  · rintro (⟨hC, h2, h⟩ | ⟨hC, h2, h⟩)
    · refine ⟨⟨h2, ?_⟩, hC⟩
      rw [show -1 * p 0 + 1 * p 1 = p 1 - p 0 by ring] at h
      have := abs_le.mp h
      rw [abs_of_nonneg (show 0 ≤ p 1 - p 0 by linarith)]
      exact h
    · refine ⟨⟨h2, ?_⟩, hC⟩
      rw [show 1 * p 0 + -1 * p 1 = -(p 1 - p 0) by ring] at h
      have := abs_le.mp h
      rw [abs_of_nonpos (show p 1 - p 0 ≤ 0 by linarith)]
      exact h

/-- Inside the standard ball the `∞`-smoothing consists of two bands: one joins the positive ends
of the two bands of the crossing, the other joins their negative ends. -/
theorem inftySmoothing_inter_standardBall :
    inftySmoothing ∩ standardBall = smoothingArc 1 1 ∪ smoothingArc (-1) (-1) := by
  ext p
  have hg := one_le_smoothAbs (p 1 - p 0)
  have e1 : (1 : ℝ) * p 1 - 1 * p 0 = p 1 - p 0 := by ring
  have e2 : -1 * p 1 - -1 * p 0 = -(p 1 - p 0) := by ring
  simp only [inftySmoothing, smoothingArc, mem_inter_iff, mem_union, mem_ofPred_eq, e1, e2,
    smoothAbs_neg]
  constructor
  · rintro ⟨⟨h2, h⟩, hC⟩
    rcases abs_cases (p 0 + p 1) with ⟨h3, -⟩ | ⟨h3, -⟩
    · left
      refine ⟨hC, h2, ?_⟩
      rw [h3] at h
      rw [show 1 * p 0 + 1 * p 1 = p 0 + p 1 by ring]
      exact h
    · right
      refine ⟨hC, h2, ?_⟩
      rw [h3] at h
      rw [show -1 * p 0 + -1 * p 1 = -(p 0 + p 1) by ring]
      exact h
  · rintro (⟨hC, h2, h⟩ | ⟨hC, h2, h⟩)
    · refine ⟨⟨h2, ?_⟩, hC⟩
      rw [show 1 * p 0 + 1 * p 1 = p 0 + p 1 by ring] at h
      have := abs_le.mp h
      rw [abs_of_nonneg (show 0 ≤ p 0 + p 1 by linarith)]
      exact h
    · refine ⟨⟨h2, ?_⟩, hC⟩
      rw [show -1 * p 0 + -1 * p 1 = -(p 0 + p 1) by ring] at h
      have := abs_le.mp h
      rw [abs_of_nonpos (show p 0 + p 1 ≤ 0 by linarith)]
      exact h

/-- The two bands of a smoothing are disjoint. -/
theorem disjoint_smoothingArc (α β : ℝ) :
    Disjoint (smoothingArc α β) (smoothingArc (-α) (-β)) := by
  rw [Set.disjoint_left]
  rintro p ⟨-, -, h⟩ ⟨-, -, h'⟩
  have e : -β * p 1 - -α * p 0 = -(β * p 1 - α * p 0) := by ring
  rw [e, smoothAbs_neg] at h'
  have hg := one_le_smoothAbs (β * p 1 - α * p 0)
  have h1 := abs_le.mp h
  have h2 := abs_le.mp h'
  linarith [h1.1, h2.1]

/-- A parametrisation of the band `smoothingArc α β` by the rectangle `[-1, 1] × [-1/2, 1/2]`. -/
def arcParam (α β : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[α * ((smoothAbs (q.1 * (3 - q.2 / 2)) + q.2 - q.1 * (3 - q.2 / 2)) / 2),
    β * ((q.1 * (3 - q.2 / 2) + smoothAbs (q.1 * (3 - q.2 / 2)) + q.2) / 2), 0]

/-- The parametrisation of a band of a smoothing is continuous. -/
theorem continuous_arcParam (α β : ℝ) : Continuous (arcParam α β) := by
  unfold arcParam
  have := contDiff_smoothAbs.continuous
  fun_prop

/-- A band of a smoothing is the image of a rectangle under `Skein.arcParam`. -/
theorem smoothingArc_eq_image {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    smoothingArc α β = arcParam α β '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
  have hα2 : α * α = 1 := by rw [← abs_mul_abs_self, hα, mul_one]
  have hβ2 : β * β = 1 := by rw [← abs_mul_abs_self, hβ, mul_one]
  ext p
  constructor
  · rintro ⟨hC, h2, h⟩
    rw [mem_standardBall_iff] at hC
    obtain ⟨hC0, hC1, -⟩ := hC
    set u := β * p 1 - α * p 0 with hu
    set w := α * p 0 + β * p 1 - smoothAbs u with hw
    have hw' := abs_le.mp h
    have hgu := abs_le_smoothAbs u
    have h0 : |α * p 0| ≤ 3 := by rw [abs_mul, hα, one_mul]; exact hC0
    have h1 : |β * p 1| ≤ 3 := by rw [abs_mul, hβ, one_mul]; exact hC1
    have hpos : 0 < 3 - w / 2 := by linarith [hw'.2]
    have hub : |u| ≤ 3 - w / 2 := by
      have := abs_le.mp h0
      have := abs_le.mp h1
      rcases abs_cases u with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at hgu ⊢ <;> linarith
    have hr : u / (3 - w / 2) * (3 - w / 2) = u := div_mul_cancel₀ u hpos.ne'
    refine ⟨(u / (3 - w / 2), w), ⟨?_, ?_⟩, ?_⟩
    · have := (abs_le.mp hub)
      constructor
      · rw [le_div_iff₀ hpos]; linarith [this.1]
      · rw [div_le_iff₀ hpos]; linarith [this.2]
    · exact ⟨by linarith [hw'.1], hw'.2⟩
    · unfold arcParam
      simp only [hr]
      ext i
      fin_cases i
      · simp only [hw, hu]
        simp
        linear_combination (p 0) * hα2
      · simp only [hw, hu]
        simp
        linear_combination (p 1) * hβ2
      · simp [h2]
  · rintro ⟨⟨r, w⟩, ⟨⟨hr1, hr2⟩, hw1, hw2⟩, rfl⟩
    simp only at hr1 hr2 hw1 hw2
    set u := r * (3 - w / 2) with hu
    have hpos : 0 < 3 - w / 2 := by linarith
    have hub : |u| ≤ 3 - w / 2 := by
      rw [hu, abs_mul, abs_of_pos hpos]
      have : |r| ≤ 1 := abs_le.mpr ⟨hr1, hr2⟩
      nlinarith
    have hgu := abs_le_smoothAbs u
    have hgub : smoothAbs u + |u| + w ≤ 6 := by
      rcases le_or_gt 2 (u * u) with h | h
      · rw [smoothAbs_eq_abs h]; linarith
      · have := smoothAbs_le u
        have : |u| ≤ 3 / 2 := by
          rw [abs_le]
          constructor <;> nlinarith
        linarith
    have hule := le_abs_self u
    have hule' := neg_abs_le u
    have e0 : α * (α * ((smoothAbs u + w - u) / 2)) = (smoothAbs u + w - u) / 2 := by
      rw [← mul_assoc, hα2, one_mul]
    have e1 : β * (β * ((u + smoothAbs u + w) / 2)) = (u + smoothAbs u + w) / 2 := by
      rw [← mul_assoc, hβ2, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_standardBall_iff]
      simp only [arcParam, ← hu]
      refine ⟨?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero]
        rw [abs_mul, hα, one_mul, abs_le]
        constructor <;> linarith
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_mul, hβ, one_mul, abs_le]
        constructor <;> linarith
      · simp
    · simp [arcParam]
    · simp only [arcParam, ← hu]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [e0, e1]
      have e3 : (u + smoothAbs u + w) / 2 - (smoothAbs u + w - u) / 2 = u := by ring
      rw [e3]
      have e4 : (smoothAbs u + w - u) / 2 + (u + smoothAbs u + w) / 2 - smoothAbs u = w := by ring
      rw [e4]
      exact abs_le.mpr ⟨hw1, hw2⟩

/-- A band of a smoothing is compact. -/
theorem isCompact_smoothingArc {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    IsCompact (smoothingArc α β) := by
  rw [smoothingArc_eq_image hα hβ]
  exact (isCompact_Icc.prod isCompact_Icc).image (continuous_arcParam α β)

/-- A band of a smoothing is connected. -/
theorem isConnected_smoothingArc {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    IsConnected (smoothingArc α β) := by
  rw [smoothingArc_eq_image hα hβ]
  exact ((isConnected_Icc (by norm_num)).prod (isConnected_Icc (by norm_num))).image _
    (continuous_arcParam α β).continuousOn

/-- The band `smoothingArc α β` contains the end `x = 3 α` of the upper band of the crossing. -/
theorem overStrip_mem_smoothingArc {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : overStrip (3 * α, s) ∈ smoothingArc α β := by
  have hα2 : α * α = 1 := by rw [← abs_mul_abs_self, hα, mul_one]
  have hβs : |β * s| ≤ 1 := by rw [abs_mul, hβ, one_mul]; exact abs_le.mpr hs
  have hβs' := abs_le.mp hβs
  have hh : hill (3 * α) = 0 := hill_eq_zero (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · apply overStrip_mem_standardBall
    refine ⟨?_, hs⟩
    have : |3 * α| ≤ 3 := by rw [abs_mul, hα]; norm_num
    exact abs_le.mp this
  · simp [hh]
  · simp only [overStrip_apply_zero, overStrip_apply_one]
    have e1 : β * (s / 4) - α * (3 * α) = -(3 - β * s / 4) := by linear_combination (-3) * hα2
    have e2 : α * (3 * α) + β * (s / 4) = 3 + β * s / 4 := by linear_combination 3 * hα2
    rw [e1, e2, smoothAbs_neg, smoothAbs_eq_abs (by nlinarith),
      abs_of_nonneg (show 0 ≤ 3 - β * s / 4 by linarith)]
    rw [abs_le]
    constructor <;> linarith

/-- The band `smoothingArc α β` contains the end `y = 3 β` of the lower band of the crossing. -/
theorem underStrip_mem_smoothingArc {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : underStrip (3 * β, s) ∈ smoothingArc α β := by
  have hβ2 : β * β = 1 := by rw [← abs_mul_abs_self, hβ, mul_one]
  have hαs : |α * s| ≤ 1 := by rw [abs_mul, hα, one_mul]; exact abs_le.mpr hs
  have hαs' := abs_le.mp hαs
  have hh : hill (3 * β) = 0 := hill_eq_zero (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · apply underStrip_mem_standardBall
    refine ⟨?_, hs⟩
    have : |3 * β| ≤ 3 := by rw [abs_mul, hβ]; norm_num
    exact abs_le.mp this
  · simp [hh]
  · simp only [underStrip_apply_zero, underStrip_apply_one]
    have e1 : β * (3 * β) - α * (s / 4) = 3 - α * s / 4 := by linear_combination 3 * hβ2
    have e2 : α * (s / 4) + β * (3 * β) = 3 + α * s / 4 := by linear_combination 3 * hβ2
    rw [e1, e2, smoothAbs_eq_abs (by nlinarith),
      abs_of_nonneg (show 0 ≤ 3 - α * s / 4 by linarith)]
    rw [abs_le]
    constructor <;> linarith


/-- The band `smoothingArc α β` contains the point `(3 α, 0, 0)`, the middle of the end
`x = 3 α` of the upper band of the crossing. -/
theorem fst_axis_mem_smoothingArc {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    (!₂[3 * α, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc α β := by
  have h := overStrip_mem_smoothingArc hα hβ (s := 0) ⟨by norm_num, by norm_num⟩
  have hα2 : α * α = 1 := by rw [← abs_mul_abs_self, hα, mul_one]
  have hh : hill (3 * α) = 0 := hill_eq_zero (by nlinarith)
  have e : overStrip (3 * α, 0) = !₂[3 * α, 0, 0] := by
    simp [overStrip, hh]
  rwa [e] at h

/-- The band `smoothingArc α β` contains the point `(0, 3 β, 0)`, the middle of the end
`y = 3 β` of the lower band of the crossing. -/
theorem snd_axis_mem_smoothingArc {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    (!₂[0, 3 * β, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc α β := by
  have h := underStrip_mem_smoothingArc hα hβ (s := 0) ⟨by norm_num, by norm_num⟩
  have hβ2 : β * β = 1 := by rw [← abs_mul_abs_self, hβ, mul_one]
  have hh : hill (3 * β) = 0 := hill_eq_zero (by nlinarith)
  have e : underStrip (3 * β, 0) = !₂[0, 3 * β, 0] := by
    simp [underStrip, hh]
  rwa [e] at h

/-- In the union of the two bands of a smoothing, the connected component of a point of one band
is that band. -/
theorem connectedComponentIn_smoothingArc {α β α' β' : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (hα' : α' = -α) (hβ' : β' = -β) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ smoothingArc α β) :
    connectedComponentIn (smoothingArc α β ∪ smoothingArc α' β') x = smoothingArc α β := by
  subst hα' hβ'
  have hcl1 := (isCompact_smoothingArc hα hβ).isClosed
  have hcl2 := (isCompact_smoothingArc (α := -α) (β := -β) (by rwa [abs_neg])
    (by rwa [abs_neg])).isClosed
  have hxu : x ∈ smoothingArc α β ∪ smoothingArc (-α) (-β) := Or.inl hx
  apply Subset.antisymm
  · have hpre := isPreconnected_connectedComponentIn
      (F := smoothingArc α β ∪ smoothingArc (-α) (-β)) (x := x)
    have hsub := connectedComponentIn_subset (smoothingArc α β ∪ smoothingArc (-α) (-β)) x
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre _ _ hcl1 hcl2 hsub
      (by rw [(disjoint_smoothingArc α β).inter_eq, inter_empty]) with h | h
    · exact h
    · exact absurd (h (mem_connectedComponentIn hxu))
        (Set.disjoint_left.mp (disjoint_smoothingArc α β) hx)
  · exact (isConnected_smoothingArc hα hβ).isPreconnected.subset_connectedComponentIn hx
      subset_union_left


/-! ### The standard flat annulus -/

/-- The standard flat annulus lies in the standard ball. -/
theorem standardAnnulus_subset_standardBall : standardAnnulus ⊆ standardBall := by
  rintro p ⟨h2, -, h⟩
  rw [mem_standardBall_iff]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · nlinarith [mul_self_nonneg (p 1)]
  · nlinarith [mul_self_nonneg (p 1)]
  · nlinarith [mul_self_nonneg (p 0)]
  · nlinarith [mul_self_nonneg (p 0)]
  · rw [h2]; norm_num

/-- Polar coordinates on the plane `z = 0` of `ℝ³`. -/
def polarParam (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1 * Real.cos q.2, q.1 * Real.sin q.2, 0]

/-- Polar coordinates are continuous. -/
theorem continuous_polarParam : Continuous polarParam := by
  unfold polarParam
  fun_prop

/-- The standard flat annulus in polar coordinates. -/
theorem standardAnnulus_eq_image :
    standardAnnulus = polarParam '' (Icc (1 : ℝ) 2 ×ˢ Icc (-Real.pi) Real.pi) := by
  ext p
  constructor
  · rintro ⟨h2, h1, h4⟩
    set z : ℂ := ⟨p 0, p 1⟩ with hz
    have hnorm : ‖z‖ * ‖z‖ = p 0 * p 0 + p 1 * p 1 := by
      rw [← sq, ← Complex.normSq_eq_norm_sq z, Complex.normSq_apply]
    have hn0 : 0 ≤ ‖z‖ := norm_nonneg z
    refine ⟨(‖z‖, Complex.arg z),
      ⟨⟨?_, ?_⟩, (Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    · nlinarith
    · nlinarith
    · unfold polarParam
      ext i
      fin_cases i
      · simp [Complex.norm_mul_cos_arg, hz]
      · simp [Complex.norm_mul_sin_arg, hz]
      · simp [h2]
  · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, -⟩, rfl⟩
    simp only at hr1 hr2
    have e : r * Real.cos θ * (r * Real.cos θ) + r * Real.sin θ * (r * Real.sin θ) = r * r := by
      linear_combination (r * r) * Real.cos_sq_add_sin_sq θ
    refine ⟨by simp [polarParam], ?_, ?_⟩
    · simp only [polarParam, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e]; nlinarith
    · simp only [polarParam, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e]; nlinarith

/-- The standard flat annulus is compact. -/
theorem isCompact_standardAnnulus : IsCompact standardAnnulus := by
  rw [standardAnnulus_eq_image]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_polarParam

/-- The standard flat annulus is connected. -/
theorem isConnected_standardAnnulus : IsConnected standardAnnulus := by
  rw [standardAnnulus_eq_image]
  exact ((isConnected_Icc (by norm_num)).prod
    (isConnected_Icc (by linarith [Real.pi_pos]))).image _ continuous_polarParam.continuousOn

end Skein
