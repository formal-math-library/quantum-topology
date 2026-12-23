/-
The branches of a periodic function over the line: where they look like a line or a cross.
-/
import Canon.Lemmas.MarkedSurface.Bracelet.Profile
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Canon.Lemmas.MarkedSurface.PlanarLocal

/-!
# The branches of a profile

Let `h` be a function of period `k`.  The bracelet with the profile `h` is the image of the set
of the branches of `h`, the set of the points `x + i y` of the plane with `y = h (x + n)` for
some integer `n`, under the covering of the annulus by the strip.  This file describes that set
near each of its points: it is a line near a point that lies on one branch only, and a cross
near a point at which two branches with different slopes meet.

* `MarkedSurface.profileBranches h`: the set of the branches.
* `MarkedSurface.planarAt_line_profileBranches`, `MarkedSurface.planarAt_cross_profileBranches`:
  the two local pictures, for a `C¹` function of period `k`.
* `MarkedSurface.planarAt_profileBranches_of_simple`,
  `MarkedSurface.planarAt_profileBranches_of_double`: the same for a profile, the derivative of
  which is positive on `(0, k - 1/2)` and negative on `(k - 1/2, k)`.
-/

open Set Filter Topology

namespace MarkedSurface

variable {k : ℕ} {h : ℝ → ℝ}

/-- The branches of the function `h` over the line: the points `x + i y` of the plane with
`y = h (x + n)` for some integer `n`. -/
def profileBranches (h : ℝ → ℝ) : Set ℂ := {w | ∃ n : ℤ, w.im = h (w.re + n)}

/-- Every integer is congruent modulo `k` to a natural number less than `k`. -/
theorem exists_lt_add_mul (hk : 0 < k) (n : ℤ) : ∃ j : ℕ, j < k ∧ ∃ q : ℤ, n = j + q * k := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  refine ⟨(n % k).toNat, ?_, n / k, ?_⟩
  · have := Int.emod_lt_of_pos n hk'
    have := Int.emod_nonneg n hk'.ne'
    omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg n hk'.ne')]
    have := Int.emod_add_mul_ediv n k
    linarith [mul_comm (k : ℤ) (n / k)]

/-- A function of period `k` takes the same values on two branches whose numbers differ by a
multiple of `k`. -/
theorem eq_of_dvd_sub (hper : Function.Periodic h k) {n m : ℤ} (hd : (k : ℤ) ∣ n - m) (x : ℝ) :
    h (x + n) = h (x + m) := by
  obtain ⟨q, hq⟩ := hd
  have h1 : (n : ℝ) = m + q * k := by
    have : ((n - m : ℤ) : ℝ) = ((k * q : ℤ) : ℝ) := by rw [hq]
    push_cast at this
    linarith
  rw [h1, ← add_assoc]
  exact hper.int_mul q _

/-- The points of the branches near a point `w₀` lie on the branches through `w₀`, at an
abscissa as close to that of `w₀` as we wish. -/
theorem eventually_profileBranches (hk : 0 < k) (hc : Continuous h)
    (hper : Function.Periodic h k) (w₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝 w₀, w ∈ profileBranches h → ∃ n : ℤ, w₀.im = h (w₀.re + n) ∧
      w.im = h (w.re + n) ∧ |w.re - w₀.re| < δ := by
  have h1 : ∀ᶠ w in 𝓝 w₀, |w.re - w₀.re| < δ := by
    have hcont : ContinuousAt (fun w : ℂ => |w.re - w₀.re|) w₀ := by fun_prop
    have := hcont.eventually (gt_mem_nhds (show |w₀.re - w₀.re| < δ by simpa using hδ))
    exact this
  have h2 : ∀ᶠ w in 𝓝 w₀, ∀ j ∈ Finset.range k, w₀.im ≠ h (w₀.re + j) → w.im ≠ h (w.re + j) := by
    rw [eventually_all_finset]
    intro j _
    by_cases hj : w₀.im = h (w₀.re + j)
    · exact Eventually.of_forall fun w hw => absurd hj hw
    · have hcont : ContinuousAt (fun w : ℂ => w.im - h (w.re + j)) w₀ := by fun_prop
      have := hcont.eventually_ne (sub_ne_zero.2 hj)
      filter_upwards [this] with w hw _
      exact sub_ne_zero.1 hw
  filter_upwards [h1, h2] with w hw1 hw2
  rintro ⟨n, hn⟩
  obtain ⟨j, hj, q, hq⟩ := exists_lt_add_mul hk n
  have hdvd : (k : ℤ) ∣ n - (j : ℕ) := ⟨q, by rw [hq]; ring⟩
  have hwj : w.im = h (w.re + ((j : ℕ) : ℤ)) := by rw [hn, eq_of_dvd_sub hper hdvd]
  refine ⟨(j : ℕ), ?_, hwj, hw1⟩
  by_contra hne
  exact hw2 j (Finset.mem_range.2 hj) (by exact_mod_cast hne) (by exact_mod_cast hwj)

/-- The branch of a `C¹` function through a point of the plane, as a curve with a strict
derivative: the curve `τ ↦ (x₀ + τ) + i h (a + τ)` has the velocity `1 + i h' a` at `τ = 0`. -/
theorem hasStrictDerivAt_branch (hs : ContDiff ℝ 1 h) (a x₀ : ℝ) :
    HasStrictDerivAt (fun τ : ℝ => ((x₀ + τ : ℝ) : ℂ) + ((h (a + τ) : ℝ) : ℂ) * Complex.I)
      (1 + ((deriv h a : ℝ) : ℂ) * Complex.I) 0 := by
  have hα : ContDiff ℝ 1 fun τ : ℝ => ((x₀ + τ : ℝ) : ℂ) + ((h (a + τ) : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_id)).add
      ((Complex.ofRealCLM.contDiff.comp (hs.comp (contDiff_const.add contDiff_id))).mul
        contDiff_const)
  have h1 : HasDerivAt (fun τ : ℝ => ((x₀ + τ : ℝ) : ℂ)) ((1 : ℝ) : ℂ) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add x₀).ofReal_comp
  have h2 : HasDerivAt (fun τ : ℝ => ((h (a + τ) : ℝ) : ℂ)) ((deriv h a : ℝ) : ℂ) 0 := by
    have hd : HasDerivAt h (deriv h a) (a + 0) := by
      rw [add_zero]
      exact (hs.differentiable one_ne_zero a).hasDerivAt
    exact (hd.comp_const_add a 0).ofReal_comp
  have h3 := h1.add (h2.mul_const Complex.I)
  rw [Complex.ofReal_one] at h3
  exact hα.contDiffAt.hasStrictDerivAt' h3 one_ne_zero

/-- The value at `0` of the branch through `w₀`. -/
theorem branch_zero {w₀ : ℂ} {a : ℝ} (h0 : w₀.im = h a) :
    ((w₀.re + 0 : ℝ) : ℂ) + ((h (a + 0) : ℝ) : ℂ) * Complex.I = w₀ := by
  rw [add_zero, add_zero, ← h0]
  exact Complex.re_add_im w₀

/-- A point of the plane whose height is the value of the branch over its abscissa lies on the
branch through `w₀`. -/
theorem branch_eq {w₀ w : ℂ} {a : ℝ} (ha : h (a + (w.re - w₀.re)) = w.im) :
    ((w₀.re + (w.re - w₀.re) : ℝ) : ℂ) + ((h (a + (w.re - w₀.re)) : ℝ) : ℂ) * Complex.I = w := by
  rw [ha, add_sub_cancel]
  exact Complex.re_add_im w

/-- Near a point that lies on one branch only, up to the period, the branches of a `C¹` function
of period `k` look like a line. -/
theorem planarAt_line_profileBranches (hk : 0 < k) (hs : ContDiff ℝ 1 h)
    (hper : Function.Periodic h k) {w₀ : ℂ} {n₀ : ℤ} (h0 : w₀.im = h (w₀.re + n₀))
    (huniq : ∀ n : ℤ, w₀.im = h (w₀.re + n) → (k : ℤ) ∣ n - n₀) :
    PlanarAt (profileBranches h) w₀ {z | z.im = 0} := by
  refine planarAt_line_of_hasStrictDerivAt (hasStrictDerivAt_branch hs (w₀.re + n₀) w₀.re)
    (branch_zero h0) ?_ (Eventually.of_forall fun τ => ⟨n₀, ?_⟩) fun δ hδ => ?_
  · intro hzero
    have := congrArg Complex.re hzero
    simp at this
  · simp [add_right_comm]
  · filter_upwards [eventually_profileBranches hk hs.continuous hper w₀ hδ] with w hw hwK
    obtain ⟨n, hn0, hn, hlt⟩ := hw hwK
    refine ⟨w.re - w₀.re, hlt, branch_eq ?_⟩
    rw [hn, eq_of_dvd_sub hper (huniq n hn0)]
    congr 1
    ring

/-- Near a point at which exactly two branches meet, up to the period, with different slopes,
the branches of a `C¹` function of period `k` look like a cross. -/
theorem planarAt_cross_profileBranches (hk : 0 < k) (hs : ContDiff ℝ 1 h)
    (hper : Function.Periodic h k) {w₀ : ℂ} {n₀ n₁ : ℤ} (h0 : w₀.im = h (w₀.re + n₀))
    (h1 : w₀.im = h (w₀.re + n₁)) (hd : deriv h (w₀.re + n₀) ≠ deriv h (w₀.re + n₁))
    (hall : ∀ n : ℤ, w₀.im = h (w₀.re + n) → (k : ℤ) ∣ n - n₀ ∨ (k : ℤ) ∣ n - n₁) :
    PlanarAt (profileBranches h) w₀ cross := by
  refine planarAt_cross_of_transverse (hasStrictDerivAt_branch hs (w₀.re + n₀) w₀.re)
    (hasStrictDerivAt_branch hs (w₀.re + n₁) w₀.re) (branch_zero h0) (branch_zero h1) ?_
    (Eventually.of_forall fun τ => ⟨n₀, ?_⟩) (Eventually.of_forall fun τ => ⟨n₁, ?_⟩)
    fun δ hδ => ?_
  · have h2 : ((1 + ((deriv h (w₀.re + n₀) : ℝ) : ℂ) * Complex.I) *
        (starRingEnd ℂ) (1 + ((deriv h (w₀.re + n₁) : ℝ) : ℂ) * Complex.I)).im =
        deriv h (w₀.re + n₀) - deriv h (w₀.re + n₁) := by
      simp
      exact neg_add_eq_sub _ _
    rw [h2]
    exact sub_ne_zero.2 hd
  · simp [add_right_comm]
  · simp [add_right_comm]
  · filter_upwards [eventually_profileBranches hk hs.continuous hper w₀ hδ] with w hw hwK
    obtain ⟨n, hn0, hn, hlt⟩ := hw hwK
    refine ⟨w.re - w₀.re, hlt, ?_⟩
    rcases hall n hn0 with hdvd | hdvd
    · refine Or.inl (branch_eq ?_)
      rw [hn, eq_of_dvd_sub hper hdvd]
      congr 1
      ring
    · refine Or.inr (branch_eq ?_)
      rw [hn, eq_of_dvd_sub hper hdvd]
      congr 1
      ring

/-- Near a point that lies on one branch only, the branches of a profile look like a line. -/
theorem planarAt_profileBranches_of_simple (hk : 0 < k) (hs : ContDiff ℝ 1 h)
    (hper : Function.Periodic h k) {w₀ : ℂ} (hw₀ : w₀ ∈ profileBranches h)
    (hsimple : ∀ n₁ n₂ : ℤ, w₀.im = h (w₀.re + n₁) → w₀.im = h (w₀.re + n₂) →
      (k : ℤ) ∣ n₁ - n₂) :
    PlanarAt (profileBranches h) w₀ {z | z.im = 0} := by
  obtain ⟨n₀, h0⟩ := hw₀
  exact planarAt_line_profileBranches hk hs hper h0 fun n hn => hsimple n n₀ hn h0

/-- Near a point at which two branches meet, the branches of a profile look like a cross. -/
theorem planarAt_profileBranches_of_double (hk : 0 < k) (hs : ContDiff ℝ 1 h)
    (hper : Function.Periodic h k) (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t)
    (hneg : ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0) {w₀ : ℂ} {n₀ n₁ : ℤ}
    (hne : ¬ (k : ℤ) ∣ n₀ - n₁) (h0 : w₀.im = h (w₀.re + n₀)) (h1 : w₀.im = h (w₀.re + n₁)) :
    PlanarAt (profileBranches h) w₀ cross := by
  obtain ⟨-, -, -, -, -, -, -, -, hd⟩ := profile_meet_normal_form hk hs.continuous hper hpos hneg
    hne (h0.symm.trans h1)
  refine planarAt_cross_profileBranches hk hs hper h0 h1 hd fun n hn => ?_
  rcases profile_no_triple hk hs.continuous hper hpos hneg (hn.symm.trans h0)
    (h0.symm.trans h1) with h2 | h2 | h2
  · exact Or.inl h2
  · exact absurd h2 hne
  · exact Or.inr h2

end MarkedSurface
