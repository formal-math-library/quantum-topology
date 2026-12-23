/-
The Hopf link of the thickened sphere is over-linked.
-/
import Canon.Lemmas.Virtual.OverLinked
import Canon.Lemmas.Virtual.SphereShell

/-!
# The Hopf link of the thickened sphere  The thickened sphere is the shell of `ℝ³` of
`Canon.Lemmas.Virtual.SphereShell`, and the Hopf link of the thickened sphere is the link of the
two circles `t ↦ (cos t, sin t, 0)` and `t ↦ (1 + cos t, 0, sin t)`.

* `Virtual.Witnesses.ringCoord`: the complex coordinate `(√(y₀² + y₁²) - 1) + y₂ i` of the
  half-planes bounded by the third axis; it vanishes exactly on the first circle and is `e^{it}`
  on the second one.
* `Virtual.Witnesses.isOverLinked_hopfS2`: the Hopf link of the thickened sphere is over-linked,
  in the sense of `Virtual.IsOverLinked`: the second circle passes once over the first.  The map
  is the coordinate above divided by its value at the foot of the vertical segment; the division
  is possible, with a continuous logarithm of the divisor, because the disc spanned by the first
  circle does not meet the inner sphere of the shell.
-/

open scoped unitInterval Topology Manifold
open Set

noncomputable section

namespace Virtual.Witnesses

/-- The complex coordinate `(√(y₀² + y₁²) - 1) + y₂ i` of a point `y` of `ℝ³` in the half-plane
through `y` bounded by the third axis, with the point of the unit circle of the plane of the
first two coordinates as origin. -/
def ringCoord (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨Real.sqrt (y 0 ^ 2 + y 1 ^ 2) - 1, y 2⟩

/-- The coordinate `ringCoord` is a continuous function on `ℝ³`. -/
theorem continuous_ringCoord : Continuous ringCoord := by
  have h : ringCoord = fun y : EuclideanSpace ℝ (Fin 3) =>
      ((Real.sqrt (y 0 ^ 2 + y 1 ^ 2) - 1 : ℝ) : ℂ) + ((y 2 : ℝ) : ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;> simp [ringCoord]
  rw [h]
  fun_prop

/-- The coordinate vanishes only on the circle `t ↦ (cos t, sin t, 0)`. -/
theorem exists_hopfCurve_zero_of_ringCoord_eq_zero {y : EuclideanSpace ℝ (Fin 3)}
    (h : ringCoord y = 0) : ∃ t, Knot.hopfCurve 0 t = y := by
  have h1 : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) - 1 = 0 := congrArg Complex.re h
  have h2 : y 2 = 0 := congrArg Complex.im h
  have h3 : y 0 ^ 2 + y 1 ^ 2 = 1 := by
    have h4 : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = 1 := by linarith
    have h5 := Real.sq_sqrt (show 0 ≤ y 0 ^ 2 + y 1 ^ 2 by positivity)
    rw [h4] at h5
    linarith
  obtain ⟨t, ht0, ht1⟩ : ∃ t : ℝ, Real.cos t = y 0 ∧ Real.sin t = y 1 := by
    have hn : ‖(⟨y 0, y 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      show Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = 1
      rw [h3, Real.sqrt_one]
    have hz0 : (⟨y 0, y 1⟩ : ℂ) ≠ 0 := fun h0 => by simp [h0] at hn
    refine ⟨Complex.arg (⟨y 0, y 1⟩ : ℂ), ?_, ?_⟩
    · rw [Complex.cos_arg hz0, hn, div_one]
    · rw [Complex.sin_arg, hn, div_one]
  refine ⟨t, ?_⟩
  ext i
  fin_cases i
  · simpa [Knot.hopfCurve] using ht0
  · simpa [Knot.hopfCurve] using ht1
  · simpa [Knot.hopfCurve] using h2.symm

/-- On the circle `t ↦ (1 + cos t, 0, sin t)` the coordinate is `e^{it}`. -/
theorem ringCoord_hopfCurve_one (t : ℝ) :
    ringCoord (Knot.hopfCurve 1 t) = Complex.exp (t * Complex.I) := by
  have h1 : Real.sqrt ((1 + Real.cos t) ^ 2) = 1 + Real.cos t :=
    Real.sqrt_sq (by linarith [Real.neg_one_le_cos t])
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
    simp [ringCoord, Knot.hopfCurve, h1]
  · rw [Complex.exp_ofReal_mul_I_im]
    simp [ringCoord, Knot.hopfCurve]

/-- On the inner sphere of the shell the coordinate lies in the slit plane: the disc spanned by
the circle `t ↦ (cos t, sin t, 0)` does not meet that sphere. -/
theorem ringCoord_shellMap_bottom_mem_slitPlane (x : S2) :
    ringCoord (shellMap (x, 0)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  rw [not_or, not_lt, not_not] at hcon
  obtain ⟨hre, him⟩ := hcon
  have hx : (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    have h1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere x
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at h1
    have h2 := Real.sq_sqrt (show 0 ≤ ‖(x : EuclideanSpace ℝ (Fin 3)) 0‖ ^ 2 +
      ‖(x : EuclideanSpace ℝ (Fin 3)) 1‖ ^ 2 + ‖(x : EuclideanSpace ℝ (Fin 3)) 2‖ ^ 2 by positivity)
    rw [h1] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h2
    linarith
  have hy : ∀ i, shellMap (x, 0) i = shellCentre i + 8 * (x : EuclideanSpace ℝ (Fin 3)) i := by
    intro i
    simp [shellMap]
  have h2 : shellMap (x, 0) 2 = 0 := him
  have hle : shellMap (x, 0) 0 ^ 2 + shellMap (x, 0) 1 ^ 2 ≤ 1 := by
    have h3 : Real.sqrt (shellMap (x, 0) 0 ^ 2 + shellMap (x, 0) 1 ^ 2) - 1 ≤ 0 := hre
    have h4 := Real.sq_sqrt (show 0 ≤ shellMap (x, 0) 0 ^ 2 + shellMap (x, 0) 1 ^ 2 by positivity)
    have h5 := Real.sqrt_nonneg (shellMap (x, 0) 0 ^ 2 + shellMap (x, 0) 1 ^ 2)
    nlinarith
  rw [hy 0, hy 1] at hle
  rw [hy 2] at h2
  simp [shellCentre] at hle h2
  rw [h2] at hx
  nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1 + 1),
    sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]

/-- **The Hopf link of the thickened sphere is over-linked**: the circle
`t ↦ (1 + cos t, 0, sin t)` passes once over the circle `t ↦ (cos t, sin t, 0)`. -/
theorem isOverLinked_hopfS2 : Virtual.IsOverLinked hopfS2.carrier := by
  have hden : ∀ x : S2, ringCoord (shellMap (x, 0)) ≠ 0 := fun x =>
    Complex.slitPlane_ne_zero (ringCoord_shellMap_bottom_mem_slitPlane x)
  have hdis : ∀ s t, hopfS2 0 s ≠ hopfS2 1 t := fun s t h =>
    absurd (hopfS2.injective h).1 (by decide)
  have hdiff : hopfS2.carrier \ Set.range (hopfS2 0) = Set.range (hopfS2 1) := by
    ext p
    constructor
    · rintro ⟨hp, hpA⟩
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
      fin_cases i
      · exact absurd ⟨t, rfl⟩ hpA
      · exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨hopfS2.apply_mem_carrier 1 t, fun ⟨s, hs⟩ => hdis s t hs⟩
  have hc : Continuous shellMap := contMDiff_shellMap.continuous
  have hfoot : Continuous fun p : S2 × unitInterval => ringCoord (shellMap (p.1, 0)) :=
    continuous_ringCoord.comp (hc.comp (continuous_fst.prodMk continuous_const))
  refine ⟨Set.range (hopfS2 0),
    fun p => ringCoord (shellMap p) / ringCoord (shellMap (p.1, 0)), ?_,
    (hopfS2.isCompact_range_component 0).isClosed, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hopfS2.apply_mem_carrier 0 t
  · rw [hdiff]
    exact (hopfS2.isCompact_range_component 1).isClosed
  · exact ((continuous_ringCoord.comp hc).div hfoot fun p => hden p.1).continuousOn
  · intro p hp h0
    rcases div_eq_zero_iff.1 h0 with h1 | h1
    · obtain ⟨t, ht⟩ := exists_hopfCurve_zero_of_ringCoord_eq_zero h1
      refine hp ⟨t, shellMap_injective ?_⟩
      rw [shellMap_hopfS2, ht]
    · exact hden p.1 h1
  · intro x
    exact div_self (hden x)
  · rw [hdiff]
    rintro ⟨θ, hθ, hθe⟩
    have hmem : ∀ t : ℝ, hopfS2 1 t ∈ Set.range (hopfS2 1) := fun t => ⟨t, rfl⟩
    have hcurve : Continuous (hopfS2 1) := (hopfS2.contMDiff 1).continuous
    refine Virtual.not_continuous_log_of_re_neg
      (φ := fun t => θ (hopfS2 1 t) + Complex.log (ringCoord (shellMap ((hopfS2 1 t).1, 0))) +
        Real.pi * Complex.I) ?_ ?_ ?_
    · exact ((hθ.comp_continuous hcurve hmem).add ((hfoot.comp hcurve).clog fun t =>
        ringCoord_shellMap_bottom_mem_slitPlane _)).add continuous_const
    · have h1 := hopfS2.periodic 1 0
      rw [zero_add] at h1
      simp only [h1]
    · intro t
      rw [Complex.exp_add, Complex.exp_add, ← hθe _ (hmem t), Complex.exp_log (hden _),
        Complex.exp_pi_mul_I, div_mul_cancel₀ _ (hden _), shellMap_hopfS2,
        ringCoord_hopfCurve_one, mul_neg_one, neg_mul, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero]
      norm_num

end Virtual.Witnesses
