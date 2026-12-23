import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CoreLoops

/-!
# Twisted fields in the coordinates of a solid torus

In a solid torus the field along the core and the radial field of the discs are changed between the
radii `1` and `7 / 4`. The pair of fields turns `m` times along the core over a shell, so that the
first field keeps its homotopy class while the second, which is transverse to it, gets new zeros:
the parallels of the meridian of radius `9 / 8` at `2 |m|` angles.

## Main definitions and results

* `Published3.Links.ChargeTwist.axisVector`: the field along the core, tilted in the shell.
* `Published3.Links.ChargeTwist.discVector`: the transverse field.
* `Published3.Links.ChargeTwist.linearIndependent_of_ge`, `linearIndependent_of_le`: the two fields
  are independent off the core and the zeros.
* `Published3.Links.ChargeTwist.hasFDerivAt_unwinding`: the transverse field turns about its zeros.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Real

namespace Published3.Links.ChargeTwist

/-- The weight of the turning factor, one up to the radius `5 / 4` and zero beyond `3 / 2`. -/
def innerWeight (r : ℝ) : ℝ := max 0 (min 1 (6 - 4 * r))

/-- The weight of the constant factor, zero up to the radius `3 / 2` and one beyond `7 / 4`. -/
def outerWeight (r : ℝ) : ℝ := max 0 (min 1 (4 * r - 6))

/-- What the two weights lack to one. -/
def tiltWeight (r : ℝ) : ℝ := 1 - innerWeight r - outerWeight r

/-- The weight with which the transverse field is turned, zero up to the radius `1` and one beyond
`5 / 4`. -/
def turnWeight (r : ℝ) : ℝ := max 0 (min 1 (4 * r - 4))

/-- The factor by which the discs are turned, `m` times along the core. -/
def factor (m : ℤ) (t r : ℝ) : ℂ :=
  (innerWeight r : ℂ) * unitPoint (m * t) + (outerWeight r : ℂ)

/-- The twisted field along the core, at the point `t` of the core and the radius `r`. -/
def axisVector (m : ℤ) (t r : ℝ) : ℝ × ℂ :=
  (Complex.normSq (factor m t r) - tiltWeight r ^ 2,
    -(2 * (tiltWeight r : ℂ) * Complex.I * factor m t r))

/-- The transverse field. -/
def discVector (m : ℤ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (2 * tiltWeight ‖p.2‖ * (factor m p.1 ‖p.2‖ * p.2).im,
    ((1 - turnWeight ‖p.2‖ : ℝ) + (turnWeight ‖p.2‖ : ℂ) * factor m p.1 ‖p.2‖ ^ 2) * p.2 +
      (tiltWeight ‖p.2‖ : ℂ) ^ 2 * starRingEnd ℂ p.2)

variable {m : ℤ} {t r : ℝ} {p : ℝ × ℂ}

/-! ### The weights -/

/-- The first weight is one near the core. -/
theorem innerWeight_of_le (h : r ≤ 5 / 4) : innerWeight r = 1 := by
  rw [innerWeight, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The first weight vanishes outside. -/
theorem innerWeight_of_ge (h : 3 / 2 ≤ r) : innerWeight r = 0 := by
  rw [innerWeight, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The second weight vanishes inside. -/
theorem outerWeight_of_le (h : r ≤ 3 / 2) : outerWeight r = 0 := by
  rw [outerWeight, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The second weight is one outside. -/
theorem outerWeight_of_ge (h : 7 / 4 ≤ r) : outerWeight r = 1 := by
  rw [outerWeight, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Near the core the fields are not tilted. -/
theorem tiltWeight_of_le (h : r ≤ 5 / 4) : tiltWeight r = 0 := by
  rw [tiltWeight, innerWeight_of_le h, outerWeight_of_le (by linarith)]
  norm_num

/-- Outside the fields are not tilted. -/
theorem tiltWeight_of_ge (h : 7 / 4 ≤ r) : tiltWeight r = 0 := by
  rw [tiltWeight, innerWeight_of_ge (by linarith), outerWeight_of_ge h]
  norm_num

/-- Near the core the transverse field is not turned. -/
theorem turnWeight_of_le (h : r ≤ 1) : turnWeight r = 0 := by
  rw [turnWeight, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- From the radius `5 / 4` on the transverse field is turned. -/
theorem turnWeight_of_ge (h : 5 / 4 ≤ r) : turnWeight r = 1 := by
  rw [turnWeight, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- In between the weight grows linearly. -/
theorem turnWeight_eq (h₁ : 1 ≤ r) (h₂ : r ≤ 5 / 4) : turnWeight r = 4 * r - 4 := by
  rw [turnWeight, min_eq_right (by linarith), max_eq_right (by linarith)]

/-! ### The factor -/

/-- The squared norm of the factor. -/
theorem normSq_factor (m : ℤ) (t r : ℝ) :
    Complex.normSq (factor m t r) = innerWeight r ^ 2 + outerWeight r ^ 2 := by
  have h1 : Complex.normSq (unitPoint (m * t)) = 1 := by rw [unitPoint, Circle.normSq_coe]
  rcases le_total r (3 / 2) with h | h
  · simp [factor, outerWeight_of_le h, h1, sq]
  · simp [factor, innerWeight_of_ge h, sq]

/-- The factor and the tilt do not vanish together. -/
theorem normSq_factor_add_pos (m : ℤ) (t r : ℝ) :
    0 < Complex.normSq (factor m t r) + tiltWeight r ^ 2 := by
  rw [normSq_factor, tiltWeight]
  nlinarith [sq_nonneg (innerWeight r - outerWeight r), sq_nonneg (innerWeight r),
    sq_nonneg (outerWeight r), sq_nonneg (1 - innerWeight r - outerWeight r),
    sq_nonneg (3 * innerWeight r - 1), sq_nonneg (3 * outerWeight r - 1)]

/-- Near the core the factor turns `m` times. -/
theorem factor_of_le (h : r ≤ 5 / 4) : factor m t r = unitPoint (m * t) := by
  simp [factor, innerWeight_of_le h, outerWeight_of_le (h.trans (by norm_num))]

/-- Outside the factor is constant. -/
theorem factor_of_ge (h : 7 / 4 ≤ r) : factor m t r = 1 := by
  simp [factor, innerWeight_of_ge ((by norm_num : (3 / 2 : ℝ) ≤ 7 / 4).trans h),
    outerWeight_of_ge h]

/-- The factor has period one along the core. -/
theorem factor_add_one (m : ℤ) (t r : ℝ) : factor m (t + 1) r = factor m t r := by
  have h := unitPoint_periodic.int_mul m (m * t)
  rw [factor, factor, mul_add, h]

/-! ### The field along the core -/

/-- Up to the radius `5 / 4` the twisted field is the axis. -/
theorem axisVector_of_le (h : r ≤ 5 / 4) : axisVector m t r = (1, 0) := by
  have h1 : Complex.normSq (unitPoint (m * t)) = 1 := by rw [unitPoint, Circle.normSq_coe]
  simp [axisVector, tiltWeight_of_le h, factor_of_le h, h1]

/-- From the radius `7 / 4` on the twisted field is the axis. -/
theorem axisVector_of_ge (h : 7 / 4 ≤ r) : axisVector m t r = (1, 0) := by
  simp [axisVector, tiltWeight_of_ge h, factor_of_ge h]

/-- The twisted field has period one along the core. -/
theorem axisVector_add_one (m : ℤ) (t r : ℝ) : axisVector m (t + 1) r = axisVector m t r := by
  rw [axisVector, axisVector, factor_add_one]

/-- The twisted field is continuous. -/
theorem continuous_axisVector (m : ℤ) : Continuous fun q : ℝ × ℝ => axisVector m q.1 q.2 := by
  unfold axisVector factor tiltWeight innerWeight outerWeight unitPoint
  fun_prop

/-- The twisted field has no zeros. -/
theorem axisVector_ne_zero (m : ℤ) (t r : ℝ) : axisVector m t r ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun q : ℝ × ℂ => Complex.normSq q.2) h
  simp only [axisVector, Prod.fst_zero, Prod.snd_zero, Complex.normSq_neg, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_I, map_zero, mul_one] at h1 h2
  have h3 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  rw [h3] at h2
  have hp := normSq_factor_add_pos m t r
  nlinarith [sq_nonneg (tiltWeight r)]

/-! ### The transverse field -/

/-- The square of a point of the circle is the point at twice the angle. -/
theorem unitPoint_sq (a : ℝ) : unitPoint a ^ 2 = unitPoint (2 * a) := by
  rw [sq, ← unitPoint_add, two_mul]

/-- Up to the radius `1` the transverse field is radial. -/
theorem discVector_of_le (h : ‖p.2‖ ≤ 1) : discVector m p = (0, p.2) := by
  have h' : ‖p.2‖ ≤ 5 / 4 := h.trans (by norm_num)
  simp [discVector, tiltWeight_of_le h', turnWeight_of_le h]

/-- From the radius `7 / 4` on the transverse field is radial. -/
theorem discVector_of_ge (h : 7 / 4 ≤ ‖p.2‖) : discVector m p = (0, p.2) := by
  simp [discVector, tiltWeight_of_ge h, factor_of_ge h]

/-- Up to the radius `5 / 4` the transverse field is the radial one times a complex factor. -/
theorem discVector_of_le' (h : ‖p.2‖ ≤ 5 / 4) :
    discVector m p = (0, ((1 - turnWeight ‖p.2‖ : ℝ) +
      (turnWeight ‖p.2‖ : ℂ) * unitPoint (2 * (m * p.1))) * p.2) := by
  simp [discVector, tiltWeight_of_le h, factor_of_le h, unitPoint_sq]

/-- The transverse field vanishes on the circles of radius `9 / 8` at certain angles. -/
theorem discVector_eq_zero (hp : ‖p.2‖ = 9 / 8) (h : unitPoint (2 * (m * p.1)) = -1) :
    discVector m p = 0 := by
  rw [discVector_of_le' (hp.trans_le (by norm_num)), h, hp, turnWeight_eq (by norm_num)
    (by norm_num)]
  norm_num

/-- The transverse field has period one along the core. -/
theorem discVector_add_one (m : ℤ) (t : ℝ) (z : ℂ) :
    discVector m (t + 1, z) = discVector m (t, z) := by
  simp only [discVector, factor_add_one]

/-- The transverse field is continuous. -/
theorem continuous_discVector (m : ℤ) : Continuous (discVector m) := by
  unfold discVector turnWeight factor tiltWeight innerWeight outerWeight unitPoint
  fun_prop

/-! ### Independence -/

/-- From the radius `5 / 4` on the two fields are independent. -/
theorem linearIndependent_of_ge (hp : 5 / 4 ≤ ‖p.2‖) :
    LinearIndependent ℝ ![axisVector m p.1 ‖p.2‖, discVector m p] := by
  have hz : 0 < Complex.normSq p.2 := by
    rw [Complex.normSq_pos]
    rintro h
    rw [h, norm_zero] at hp
    norm_num at hp
  have hpos := normSq_factor_add_pos m p.1 ‖p.2‖
  rw [LinearIndependent.pair_iff]
  intro s u h
  simp only [axisVector, discVector, turnWeight_of_ge hp] at h
  generalize factor m p.1 ‖p.2‖ = l at h hpos
  generalize tiltWeight ‖p.2‖ = c at h hpos
  generalize p.2 = z at h hz
  obtain ⟨a, b⟩ := l
  obtain ⟨x, y⟩ := z
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun q : ℝ × ℂ => q.2.re) h
  have h2 := congrArg (fun q : ℝ × ℂ => q.2.im) h
  simp [Complex.normSq_apply, sq] at h0 h1 h2 hpos hz
  have hs : s * (a * a + b * b + c * c) ^ 2 = 0 := by
    linear_combination (a * a + b * b - c * c) * h0 + 2 * c * b * h1 - 2 * c * a * h2
  have hu : u * ((x * x + y * y) * (a * a + b * b + c * c) ^ 2) = 0 := by
    linear_combination (2 * c * (a * y + b * x)) * h0 +
      ((a * a - b * b) * x - (a * b + b * a) * y + c * c * x) * h1 +
      ((a * a - b * b) * y + (a * b + b * a) * x - c * c * y) * h2
  exact ⟨(mul_eq_zero.1 hs).resolve_right (pow_ne_zero 2 hpos.ne'),
    (mul_eq_zero.1 hu).resolve_right (mul_ne_zero hz.ne' (pow_ne_zero 2 hpos.ne'))⟩

/-- Up to the radius `5 / 4` the two fields are independent off the core and the circles where the
second one vanishes. -/
theorem linearIndependent_of_le (hp : ‖p.2‖ ≤ 5 / 4) (h0 : p.2 ≠ 0)
    (hne : ¬ (‖p.2‖ = 9 / 8 ∧ unitPoint (2 * (m * p.1)) = -1)) :
    LinearIndependent ℝ ![axisVector m p.1 ‖p.2‖, discVector m p] := by
  rw [axisVector_of_le hp, discVector_of_le' hp, LinearIndependent.pair_iff]
  intro s u h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp at h1 h2
  refine ⟨h1, h2.resolve_right ?_⟩
  rintro (h3 | h3)
  · have hn : |1 - turnWeight ‖p.2‖| = |turnWeight ‖p.2‖| := by
      have h4 := congrArg norm (eq_neg_of_add_eq_zero_left h3)
      rw [norm_neg, norm_mul, norm_unitPoint, mul_one, Complex.norm_real, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real] at h4
      exact h4
    have h5 : turnWeight ‖p.2‖ = 1 / 2 := by
      rcases abs_eq_abs.1 hn with h | h <;> linarith
    refine hne ⟨?_, ?_⟩
    · rcases le_total ‖p.2‖ 1 with h | h
      · rw [turnWeight_of_le h] at h5
        norm_num at h5
      · rw [turnWeight_eq h hp] at h5
        linarith
    · rw [h5] at h3
      push_cast at h3
      linear_combination 2 * h3
  · exact h0 h3

/-! ### The zeros of the transverse field -/

/-- The complex factor of the transverse field, in logarithmic coordinates about the point at the
radius `9 / 8` and the angle `b`. -/
def unwinding (m : ℤ) (b : ℝ) (β : ℂ) : ℂ :=
  (1 - turnWeight (Real.exp β.re * (9 / 8)) : ℝ) +
    (turnWeight (Real.exp β.re * (9 / 8)) : ℂ) *
      unitPoint (2 * (m * (b + β.im / (2 * π))))

/-- The derivative of the factor at a zero. -/
def unwindingDeriv (m : ℤ) : ℂ →L[ℝ] ℂ :=
  -((9 : ℝ) • Complex.ofRealCLM.comp Complex.reCLM) -
    ((m : ℂ) * Complex.I) • Complex.ofRealCLM.comp Complex.imCLM

/-- The derivative of the factor on a vector. -/
theorem unwindingDeriv_apply (m : ℤ) (β : ℂ) :
    unwindingDeriv m β = -(9 * β.re : ℝ) - (m * β.im : ℝ) * Complex.I := by
  simp [unwindingDeriv]
  ring

/-- The factor vanishes at the angles of the zeros. -/
theorem unwinding_zero {b : ℝ} (hb : unitPoint (2 * (m * b)) = -1) : unwinding m b 0 = 0 := by
  have : turnWeight (9 / 8) = 1 / 2 := by
    rw [turnWeight_eq (by norm_num) (by norm_num)]
    norm_num
  simp [unwinding, this, hb]
  norm_num

/-- The factor is differentiable at its zeros. -/
theorem hasFDerivAt_unwinding {b : ℝ} (hb : unitPoint (2 * (m * b)) = -1) :
    HasFDerivAt (unwinding m b) (unwindingDeriv m) 0 := by
  have h1 : HasFDerivAt (fun β : ℂ => Real.exp β.re) Complex.reCLM 0 := by
    simpa using (Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).exp
  have h2 : HasFDerivAt (fun β : ℂ => Complex.exp ((2 * m * β.im : ℂ) * Complex.I))
      ((2 * (m : ℂ) * Complex.I) • Complex.ofRealCLM.comp Complex.imCLM) 0 := by
    have h3 : HasFDerivAt (fun β : ℂ => (β.im : ℂ)) (Complex.ofRealCLM.comp Complex.imCLM) 0 :=
      (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt
    refine ((h3.const_mul (2 * (m : ℂ))).mul_const Complex.I).cexp.congr_fderiv ?_
    ext
    simp
    ring
  have h5 : unwinding m b =ᶠ[𝓝 0] fun β => ((5 - Real.exp β.re * (9 / 2) : ℝ) : ℂ) -
      ((Real.exp β.re * (9 / 2) - 4 : ℝ) : ℂ) * Complex.exp ((2 * m * β.im : ℂ) * Complex.I) := by
    have hc : ContinuousAt (fun β : ℂ => Real.exp β.re * (9 / 8)) 0 := by fun_prop
    filter_upwards [hc.eventually_mem (Icc_mem_nhds (a := 1) (b := 5 / 4) (by simp; norm_num)
      (by simp; norm_num))] with β hβ
    rw [unwinding, turnWeight_eq hβ.1 hβ.2, show 2 * (m * (b + β.im / (2 * π))) =
      2 * (m * b) + m * β.im / π by field_simp, unitPoint_add, hb]
    have h6 : unitPoint (m * β.im / π) = Complex.exp ((2 * m * β.im : ℂ) * Complex.I) := by
      rw [unitPoint, Circle.coe_exp]
      congr 2
      push_cast
      field_simp
    rw [h6]
    push_cast
    ring
  refine HasFDerivAt.congr_of_eventuallyEq ?_ h5
  have h7 : HasFDerivAt (fun β : ℂ => ((Real.exp β.re * (9 / 2) : ℝ) : ℂ))
      ((9 / 2 : ℝ) • Complex.ofRealCLM.comp Complex.reCLM) 0 := by
    refine (Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) (h1.mul_const (9 / 2))).congr_fderiv ?_
    ext <;> simp
  refine (((h7.const_sub 5).sub ((h7.sub_const 4).mul h2)).congr_of_eventuallyEq
    (.of_forall fun β => ?_)).congr_fderiv ?_
  · simp
  · ext β
    rw [unwindingDeriv_apply]
    simp
    ring

end Published3.Links.ChargeTwist
