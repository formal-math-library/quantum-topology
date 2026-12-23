/-
The returning arc of the normal form of the moves at a wall, as a stated tangle of the half-plane.
-/
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.QuantumTrace.SquareArc
import Canon.Lemmas.Skein.CapProfile
import Canon.Lemmas.Skein.Cut.CapPictures

/-!
# The returning arc of the normal form as a stated tangle

A finger of a tangle pushed through a wall ends, beyond the wall, in the returning arc
`Skein.turnBackArc ε` of the half-plane: the vertical ribbon of half-width `1/4` over the curve
`x₁² + 2 * smoothTransition x₀ = 1`, which leaves the boundary line at the point `(0, ε)`
perpendicularly to infinite order, turns back at the point `(1/2, 0)` and returns to the boundary
line at the point `(0, -ε)`, while its middle line descends from the height `1` to the height
`0`.  Here `ε = ± 1` is the sign of the finger.  This file shows that the returning arc is a
stated tangle of the thickened half-plane, with the ends `Skein.turnEndUpper ε` and
`Skein.turnEndLower ε`, and a vertical arc.

The curve is parametrised by `t ↦ (2 t (1 - t), ε * capCoord (√(1/2) (1 - 2 t)))`, with the
parametrisation `Skein.capCoord` of the profile of the standard cap, and the heights by
`t ↦ smoothTransition (1/2 + capCoord (√(1/2) (1 - 2 t)))`.

## Main definitions and statements

* `Skein.turnBackTangle hε μ ν`: the returning arc as a stated tangle of the half-plane, with
  the label `μ` on its higher end and the label `ν` on its lower end.
* `Skein.turnBackTangle_bands`, `Skein.mem_turnBackTangle_ends`: its points are those of
  `Skein.turnBackArc ε`, its ends are `Skein.turnEndUpper ε` and `Skein.turnEndLower ε`.
* `Skein.isVerticalArc_turnBackTangle`: it is a vertical arc from the higher end to the lower
  end.
* `Skein.abs_le_of_mem_turnBackTangle`: it lies in the box of the standard pictures at the
  boundary.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### The parametrisation -/

/-- The curve of the returning arc of sign `ε`, from the point `(0, ε)` through the point
`(1/2, 0)` to the point `(0, -ε)`. -/
def turnBackCurve (ε : ℝ) (t : ℝ) : EuclideanHalfSpace 2 :=
  HalfPlaneBand.pt (2 * t * (1 - t)) (ε * capCoord (√(1 / 2) * (1 - 2 * t)))

/-- The height of the middle line of the returning arc along its curve. -/
def turnBackHeight (t : ℝ) : ℝ :=
  Real.smoothTransition (1 / 2 + capCoord (√(1 / 2) * (1 - 2 * t)))

private theorem sqrt_half_sq : √(1 / 2 : ℝ) ^ 2 = 1 / 2 :=
  Real.sq_sqrt (by norm_num)

private theorem sqrt_half_pos : 0 < √(1 / 2 : ℝ) :=
  Real.sqrt_pos.2 (by norm_num)

/-- The parametrisation of the profile of the cap reaches `1` at `√(1/2)`. -/
theorem capCoord_sqrt_half : capCoord √(1 / 2 : ℝ) = 1 :=
  capCoord_eq_one sqrt_half_pos sqrt_half_sq.ge

/-- The first coordinate of the curve of the returning arc. -/
theorem turnBackCurve_val_zero (ε : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (turnBackCurve ε t).val 0 = 2 * t * (1 - t) := by
  rw [turnBackCurve, HalfPlaneBand.pt_val_zero, max_eq_left]
  exact mul_nonneg (mul_nonneg zero_le_two ht.1) (sub_nonneg.2 ht.2)

/-- The second coordinate of the curve of the returning arc. -/
theorem turnBackCurve_val_one (ε t : ℝ) :
    (turnBackCurve ε t).val 1 = ε * capCoord (√(1 / 2) * (1 - 2 * t)) :=
  HalfPlaneBand.pt_val_one _ _

/-- The coordinates of the curve of the returning arc satisfy its equation. -/
theorem capCoord_sq_add (t : ℝ) :
    capCoord (√(1 / 2) * (1 - 2 * t)) ^ 2 + 2 * Real.smoothTransition (2 * t * (1 - t)) = 1 := by
  rw [capCoord_sq, mul_pow, sqrt_half_sq, capProfile]
  have e : 1 / 2 - 1 / 2 * (1 - 2 * t) ^ 2 = 2 * t * (1 - t) := by ring
  rw [e]
  ring

theorem turnBackCurve_zero (ε : ℝ) : turnBackCurve ε 0 = HalfPlaneBand.pt 0 ε := by
  have e : √(1 / 2 : ℝ) * (1 - 2 * 0) = √(1 / 2 : ℝ) := by ring
  rw [turnBackCurve, e, capCoord_sqrt_half, mul_one, mul_zero, zero_mul]

theorem turnBackCurve_one (ε : ℝ) : turnBackCurve ε 1 = HalfPlaneBand.pt 0 (-ε) := by
  rw [turnBackCurve]
  have e : √(1 / 2 : ℝ) * (1 - 2 * 1) = -√(1 / 2 : ℝ) := by ring
  rw [e, capCoord_neg, capCoord_sqrt_half, mul_neg, mul_one, mul_one, sub_self, mul_zero]

theorem turnBackHeight_zero : turnBackHeight 0 = 1 := by
  have e : √(1 / 2 : ℝ) * (1 - 2 * 0) = √(1 / 2 : ℝ) := by ring
  rw [turnBackHeight, e, capCoord_sqrt_half]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

theorem turnBackHeight_one : turnBackHeight 1 = 0 := by
  rw [turnBackHeight]
  have e : √(1 / 2 : ℝ) * (1 - 2 * 1) = -√(1 / 2 : ℝ) := by ring
  rw [e, capCoord_neg, capCoord_sqrt_half]
  exact Real.smoothTransition.zero_of_nonpos (by norm_num)

/-- The curve of the returning arc has no double point. -/
theorem injOn_turnBackCurve {ε : ℝ} (hε : ε ≠ 0) : InjOn (turnBackCurve ε) (Icc 0 1) := by
  intro t ht t' ht' e
  have e0 : 2 * t * (1 - t) = 2 * t' * (1 - t') := by
    rw [← turnBackCurve_val_zero ε ht, ← turnBackCurve_val_zero ε ht']
    exact congrArg (fun z : EuclideanHalfSpace 2 => z.val 0) e
  have e1 : capCoord (√(1 / 2) * (1 - 2 * t)) = capCoord (√(1 / 2) * (1 - 2 * t')) := by
    have h := congrArg (fun z : EuclideanHalfSpace 2 => z.val 1) e
    simp only [turnBackCurve_val_one] at h
    exact mul_left_cancel₀ hε h
  have h2 : (t - t') * (1 - t - t') = 0 := by linear_combination e0 / 2
  rcases mul_eq_zero.1 h2 with h | h
  · linarith
  · have e' : √(1 / 2 : ℝ) * (1 - 2 * t') = -(√(1 / 2) * (1 - 2 * t)) := by
      have : t' = 1 - t := by linarith
      rw [this]
      ring
    rw [e', capCoord_neg] at e1
    have h0 : capCoord (√(1 / 2) * (1 - 2 * t)) = 0 := by linarith
    have h3 := (mul_eq_zero.1 (capCoord_eq_zero_iff.1 h0)).resolve_left sqrt_half_pos.ne'
    linarith

/-! ### The returning arc as a stated tangle -/

/-- A coordinate of the closed half-plane is a differentiable function. -/
theorem mdifferentiableAt_halfSpace_val (k : Fin 2) (z : EuclideanHalfSpace 2) :
    MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun z : EuclideanHalfSpace 2 => z.val k) z := by
  have h1 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) => v k) ((𝓡∂ 2) z) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
  exact h1.mdifferentiableAt.comp _
    ((ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := ∞) _).mdifferentiableAt (by simp))

/-- The vertical band over the curve of the returning arc, with its heights and the half-width
`1/4`, is a boundary tangle of the thickened half-plane. -/
theorem isTangleParam_turnBackBand {ε : ℝ} (hε : ε ≠ 0) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (turnBackCurve ε) turnBackHeight (1 / 4)) := by
  have hκ : ContDiff ℝ ∞ fun t : ℝ => capCoord (√(1 / 2) * (1 - 2 * t)) :=
    contDiff_capCoord.comp
      (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hx : ContDiff ℝ ∞ fun t : ℝ => 2 * t * (1 - t) := by fun_prop
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (turnBackCurve ε) (Icc 0 1) :=
    HalfPlaneBand.contMDiffOn_pt hx.contDiffOn (contDiff_const.mul hκ).contDiffOn
      fun t ht => mul_nonneg (mul_nonneg zero_le_two ht.1) (sub_nonneg.2 ht.2)
  refine isTangleParam_verticalArc _ hsm (fun t ht => ?_) ?_ (by norm_num) (injOn_turnBackCurve hε)
    (fun t ht => ?_) ?_ ?_ (fun _ => ?_)
  · have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (turnBackCurve ε) (Icc 0 1) t :=
      (hsm t ht).mdifferentiableWithinAt (by simp)
    have hu := uniqueDiffOn_Icc zero_lt_one t ht
    by_cases h : t = 1 / 2
    · -- where the curve turns back the second coordinate moves
      refine Manifold.mfderivWithin_ne_zero_of_comp (c := ε * (2 * (√(1 / 2) * -2)))
        (π := fun z : EuclideanHalfSpace 2 => z.val 1) (mdifferentiableAt_halfSpace_val 1 _) hd hu
        ?_ (mul_ne_zero hε (mul_ne_zero two_ne_zero (mul_ne_zero sqrt_half_pos.ne' (by norm_num))))
      have e : ((fun z : EuclideanHalfSpace 2 => z.val 1) ∘ turnBackCurve ε) =
          fun s => ε * capCoord (√(1 / 2) * (1 - 2 * s)) := funext fun s => turnBackCurve_val_one ε s
      rw [e]
      have h1 : HasDerivAt (fun s : ℝ => √(1 / 2) * (1 - 2 * s)) (√(1 / 2) * -2) t := by
        have := (((hasDerivAt_id t).const_mul 2).const_sub 1).const_mul √(1 / 2 : ℝ)
        simpa using this
      have h0 : √(1 / 2 : ℝ) * (1 - 2 * t) = 0 := by
        rw [h]
        ring
      have h2 : HasDerivAt capCoord 2 (√(1 / 2) * (1 - 2 * t)) := by
        rw [h0, ← deriv_capCoord_zero]
        exact (contDiff_capCoord.differentiable (by simp)).differentiableAt.hasDerivAt
      exact ((h2.comp t h1).const_mul ε).hasDerivWithinAt
    · -- elsewhere the first coordinate moves
      refine Manifold.mfderivWithin_ne_zero_of_comp (c := 2 - 4 * t)
        (π := fun z : EuclideanHalfSpace 2 => z.val 0) (mdifferentiableAt_halfSpace_val 0 _) hd hu
        ?_ fun h0 => h (by linarith)
      have h1 : HasDerivAt (fun s : ℝ => 2 * s * (1 - s)) (2 - 4 * t) t := by
        have h2 := ((hasDerivAt_id' t).const_mul 2).mul ((hasDerivAt_id' t).const_sub 1)
        have e : 2 * 1 * (1 - t) + 2 * t * -1 = 2 - 4 * t := by ring
        rw [e] at h2
        exact h2
      exact h1.hasDerivWithinAt.congr (fun s hs => turnBackCurve_val_zero ε hs)
        (turnBackCurve_val_zero ε ht)
  · exact (Real.smoothTransition.contDiff.comp (contDiff_const.add hκ)).contDiffOn
  · rw [turnBackCurve, HalfPlaneBand.pt_mem_boundary_iff]
    constructor
    · intro h
      by_contra hne
      push Not at hne
      have h0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne.1)
      have h1 : t < 1 := lt_of_le_of_ne ht.2 hne.2
      nlinarith [mul_pos h0 (sub_pos.2 h1)]
    · rintro (rfl | rfl) <;> norm_num
  · rw [turnBackCurve_zero]
    exact HalfPlaneBand.pt_mem_boundary_iff.2 le_rfl
  · rw [turnBackCurve_one]
    exact HalfPlaneBand.pt_mem_boundary_iff.2 le_rfl
  · rw [turnBackHeight_zero, turnBackHeight_one]
    norm_num

variable {L : Type*}

/-- The returning arc of the normal form of sign `ε = ± 1` as a stated tangle of the half-plane,
with the label `μ` on its higher end, over the boundary point `(0, ε)` at the height `1`, and the
label `ν` on its lower end, over the boundary point `(0, -ε)` at the height `0`. -/
def turnBackTangle {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle (isTangleParam_turnBackBand (ε := ε) (by rcases hε with rfl | rfl <;> norm_num)) μ ν

/-- A point of the closed half-plane is the boundary point `(0, b)` exactly when its coordinates
are `0` and `b`. -/
private theorem eq_pt_zero_iff (z : EuclideanHalfSpace 2) (b : ℝ) :
    z = HalfPlaneBand.pt 0 b ↔ z.val 0 = 0 ∧ z.val 1 = b := by
  constructor
  · rintro rfl
    exact ⟨by rw [HalfPlaneBand.pt_val_zero, max_self], HalfPlaneBand.pt_val_one 0 b⟩
  · rintro ⟨h0, h1⟩
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · change z.val 0 = (HalfPlaneBand.pt 0 b).val 0
      rw [h0, HalfPlaneBand.pt_val_zero, max_self]
    · change z.val 1 = (HalfPlaneBand.pt 0 b).val 1
      rw [h1, HalfPlaneBand.pt_val_one]

/-- The points of the returning arc as a stated tangle are those of the picture
`Skein.turnBackArc ε`: the points over the curve `x₁² + 2 * smoothTransition x₀ = 1` whose height
differs from `smoothTransition (1/2 + ε x₁)` by at most `1/4`. -/
theorem turnBackTangle_bands {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (μ ν : L) :
    (turnBackTangle hε μ ν).1.1 = turnBackArc ε := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [turnBackTangle, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  ext p
  constructor
  · rintro ⟨t, ht, e, hp⟩
    have e0 : p.1.1 0 = 2 * t * (1 - t) := by rw [e, turnBackCurve_val_zero ε ht]
    have e1 : p.1.1 1 = ε * capCoord (√(1 / 2) * (1 - 2 * t)) := by rw [e, turnBackCurve_val_one]
    refine ⟨?_, ?_⟩
    · rw [e0, e1, ← sq, mul_pow, sq ε, hεε, one_mul]
      exact capCoord_sq_add t
    · rw [e1, ← mul_assoc, hεε, one_mul]
      exact hp
  · rintro ⟨h1, h2⟩
    rw [← sq] at h1
    have hx : 0 ≤ p.1.1 0 := p.1.2
    have hst : 2 * Real.smoothTransition (p.1.1 0) = 1 - p.1.1 1 ^ 2 := by linarith
    have hx2 : p.1.1 0 ≤ 1 / 2 := by
      by_contra hc
      have h3 := capProfile_neg (δ := 1 / 2 - p.1.1 0) (by linarith [not_le.1 hc])
      rw [capProfile, sub_sub_cancel] at h3
      nlinarith [sq_nonneg (p.1.1 1)]
    set s : ℝ := √(1 - 2 * p.1.1 0) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 - 2 * p.1.1 0 := Real.sq_sqrt (by linarith)
    have hs1 : s ≤ 1 := by nlinarith
    have hc0 : 0 ≤ capCoord (√(1 / 2) * s) :=
      mul_nonneg (mul_nonneg sqrt_half_pos.le hs0) (Real.sqrt_nonneg _)
    have hc2 : capCoord (√(1 / 2) * s) ^ 2 = (ε * p.1.1 1) ^ 2 := by
      rw [capCoord_sq, mul_pow, sqrt_half_sq, capProfile, mul_pow, sq ε, hεε, one_mul, hs2]
      have e : 1 / 2 - 1 / 2 * (1 - 2 * p.1.1 0) = p.1.1 0 := by ring
      rw [e]
      linarith
    have hyε : ∀ c : ℝ, ε * p.1.1 1 = c → p.1.1 1 = ε * c := fun c hc => by
      rw [← hc, ← mul_assoc, hεε, one_mul]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hc2 with hc | hc
    · -- the half of the arc on the side of its higher end
      have ht : (1 - s) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have e1 : 1 - 2 * ((1 - s) / 2) = s := by ring
      refine ⟨(1 - s) / 2, ht, ?_, ?_⟩
      · apply EuclideanHalfSpace.ext
        ext i
        fin_cases i
        · change p.1.1 0 = (turnBackCurve ε ((1 - s) / 2)).val 0
          rw [turnBackCurve_val_zero ε ht]
          nlinarith
        · change p.1.1 1 = (turnBackCurve ε ((1 - s) / 2)).val 1
          rw [turnBackCurve_val_one, e1]
          exact hyε _ hc.symm
      · rw [turnBackHeight, e1, hc]
        exact h2
    · -- the half of the arc on the side of its lower end
      have ht : (1 + s) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have e1 : √(1 / 2 : ℝ) * (1 - 2 * ((1 + s) / 2)) = -(√(1 / 2) * s) := by ring
      refine ⟨(1 + s) / 2, ht, ?_, ?_⟩
      · apply EuclideanHalfSpace.ext
        ext i
        fin_cases i
        · change p.1.1 0 = (turnBackCurve ε ((1 + s) / 2)).val 0
          rw [turnBackCurve_val_zero ε ht]
          nlinarith
        · change p.1.1 1 = (turnBackCurve ε ((1 + s) / 2)).val 1
          rw [turnBackCurve_val_one, e1, capCoord_neg]
          exact hyε _ (by linarith)
      · rw [turnBackHeight, e1, capCoord_neg]
        have e2 : ε * p.1.1 1 = -capCoord (√(1 / 2) * s) := by linarith
        rw [← e2]
        exact h2

/-- The ends of the returning arc with a given label: the higher end `Skein.turnEndUpper ε`, over
the boundary point `(0, ε)`, if the label is `μ`, and the lower end `Skein.turnEndLower ε`, over
the boundary point `(0, -ε)`, if the label is `ν`. -/
theorem mem_turnBackTangle_ends {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (μ ν l : L)
    (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (turnBackTangle hε μ ν).1.2 l ↔
      p ∈ turnEndUpper ε ∧ μ = l ∨ p ∈ turnEndLower ε ∧ ν = l := by
  rw [turnBackTangle, mem_arcTangle_verticalBand_ends (by norm_num), turnBackCurve_zero, turnBackCurve_one,
    turnBackHeight_zero, turnBackHeight_one, eq_pt_zero_iff, eq_pt_zero_iff, sub_zero]
  exact ⟨fun h => h.imp (fun h => ⟨⟨h.2.1.1, h.2.1.2, h.2.2⟩, h.1⟩)
      fun h => ⟨⟨h.2.1.1, h.2.1.2, h.2.2⟩, h.1⟩,
    fun h => h.imp (fun h => ⟨h.2, ⟨h.1.1, h.1.2.1⟩, h.1.2.2⟩)
      fun h => ⟨h.2, ⟨h.1.1, h.1.2.1⟩, h.1.2.2⟩⟩

/-- The returning arc is a vertical arc from its higher end to its lower end. -/
theorem isVerticalArc_turnBackTangle {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (μ ν : L) :
    (turnBackTangle hε μ ν).IsVerticalArc (HalfPlaneBand.pt 0 ε, 1) (HalfPlaneBand.pt 0 (-ε), 0)
      μ ν := by
  have h := isVerticalArc_arcTangle_verticalBand (by norm_num : (0 : ℝ) < 1 / 4)
    (isTangleParam_turnBackBand (ε := ε) (by rcases hε with rfl | rfl <;> norm_num))
    (injOn_turnBackCurve (by rcases hε with rfl | rfl <;> norm_num)) μ ν
  rwa [turnBackCurve_zero, turnBackCurve_one, turnBackHeight_zero, turnBackHeight_one] at h

/-- The returning arc lies in the box of the standard pictures at the boundary. -/
theorem abs_le_of_mem_turnBackTangle {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (μ ν : L)
    {p : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ (turnBackTangle hε μ ν).1.1) :
    (∀ k, |p.1.val k| ≤ 2) ∧ |p.2 - 1 / 2| ≤ 3 / 4 := by
  rw [turnBackTangle_bands] at hp
  obtain ⟨h1, h2⟩ := hp
  have hx : 0 ≤ p.1.1 0 := p.1.2
  have hst0 := Real.smoothTransition.nonneg (p.1.1 0)
  have hy : |p.1.1 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by linarith)
  have hx2 : p.1.1 0 ≤ 1 / 2 := by
    by_contra hc
    have h3 := capProfile_neg (δ := 1 / 2 - p.1.1 0) (by linarith [not_le.1 hc])
    rw [capProfile, sub_sub_cancel] at h3
    nlinarith [mul_self_nonneg (p.1.1 1)]
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · change |p.1.1 0| ≤ 2
      rw [abs_of_nonneg hx]
      linarith
    · change |p.1.1 1| ≤ 2
      linarith
  · have h3 := abs_le.1 h2
    have h4 := Real.smoothTransition.nonneg (1 / 2 + ε * p.1.1 1)
    have h5 := Real.smoothTransition.le_one (1 / 2 + ε * p.1.1 1)
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]

end Skein
