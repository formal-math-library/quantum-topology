/-
Scaling the two coordinate axes of the plane near the origin by a compactly supported isotopy.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.PlaneIsotopy.Bijective
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Axis scaling by an isotopy of the plane

For positive numbers `a`, `b` the linear map `(x, y) ↦ (a x, b y)` of the plane is realised, near
the origin, as the time-one map of an isotopy which does not move the points outside a given ball
and which keeps each coordinate axis and each side of it in place.

The isotopy is the composition of two isotopies, one for each axis.  For the first axis one takes a
fixed increasing diffeomorphism `Ψ` of the line which is `x ↦ a x` near `0` and the identity far
from `0`, and moves `x` to `x + s (Ψ x - x)`, where `0 ≤ s ≤ 1` is the product of a smooth
transition in the time and of a bump function of the second coordinate.

## Main results

* `PlaneIsotopy.exists_contDiff_deriv_pos_eq_mul`: the diffeomorphism `Ψ`.
* `PlaneIsotopy.axisShear`: the family of maps of the plane moving one coordinate.
* `PlaneIsotopy.exists_isotopy_scaling_axis`: the isotopy scaling one axis.
* `PlaneIsotopy.exists_axis_scaling_isotopy`: the isotopy scaling both axes.
-/

open scoped ContDiff Manifold
open Filter

noncomputable section

namespace PlaneIsotopy

/-- A smooth increasing function of the line which is multiplication by `a` near the origin and
the identity outside the interval `(-ρ, ρ)`. -/
theorem exists_contDiff_deriv_pos_eq_mul {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∃ Ψ : ℝ → ℝ, ContDiff ℝ ∞ Ψ ∧ (∀ x, 0 < deriv Ψ x) ∧
      (∀ x, |x| ≤ r → Ψ x = a * x) ∧ ∀ x, ρ ≤ |x| → Ψ x = x := by
  have ha1 : 0 < a + 1 := by linarith
  set r : ℝ := ρ / (2 * (a + 1)) with hr
  have hrpos : 0 < r := by positivity
  have hrρ : r < ρ := by
    rw [hr, div_lt_iff₀ (by positivity)]; nlinarith
  have har : a * r < ρ := by
    rw [hr, ← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨φ₁, hφ₁, hd₁, h₁l, h₁r⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := r) (b := ρ) (α₀ := a) (β₀ := 0) (α₁ := 1) (β₁ := 0) hrρ ha one_pos (by linarith)
  obtain ⟨φ₂, hφ₂, hd₂, h₂l, h₂r⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := -ρ) (b := -r) (α₀ := 1) (β₀ := 0) (α₁ := a) (β₁ := 0) (by linarith) one_pos ha
    (by linarith)
  refine ⟨r, hrpos, hrρ.le, fun x => φ₁ (a⁻¹ * φ₂ x), ?_, ?_, ?_, ?_⟩
  · exact hφ₁.comp (contDiff_const.mul hφ₂)
  · intro x
    have hdiff₁ : DifferentiableAt ℝ φ₁ (a⁻¹ * φ₂ x) :=
      (hφ₁.differentiable (by simp)).differentiableAt
    have hdiff₂ : DifferentiableAt ℝ φ₂ x := (hφ₂.differentiable (by simp)).differentiableAt
    have h := hdiff₁.hasDerivAt.comp x (hdiff₂.hasDerivAt.const_mul a⁻¹)
    rw [show (fun x => φ₁ (a⁻¹ * φ₂ x)) = φ₁ ∘ fun x => a⁻¹ * φ₂ x from rfl, h.deriv]
    have h1 := hd₁ (a⁻¹ * φ₂ x)
    have h2 := hd₂ x
    positivity
  · intro x hx
    rw [abs_le] at hx
    have e1 : a⁻¹ * φ₂ x = x := by
      rw [h₂r x hx.1, add_zero, inv_mul_cancel_left₀ ha.ne']
    change φ₁ (a⁻¹ * φ₂ x) = a * x
    rw [e1, h₁l x hx.2, add_zero]
  · intro x hx
    change φ₁ (a⁻¹ * φ₂ x) = x
    rcases le_abs'.1 hx with h | h
    · have e1 : a⁻¹ * φ₂ x = a⁻¹ * x := by rw [h₂l x h, add_zero, one_mul]
      have e2 : a⁻¹ * x ≤ r := by
        have : a⁻¹ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 ha).le (by linarith)
        linarith
      rw [e1, h₁l _ e2, add_zero, mul_inv_cancel_left₀ ha.ne']
    · have e1 : a⁻¹ * φ₂ x = x := by
        rw [h₂r x (by linarith), add_zero, inv_mul_cancel_left₀ ha.ne']
      rw [e1, h₁r x h, add_zero, one_mul]

/-- The one-parameter family of maps of the plane which moves the coordinate `i` of a point `p`
towards `Ψ (p i)`, by the amount `smoothTransition t * lam (p j)` of the way; the other
coordinates are not changed. -/
def axisShear (Ψ lam : ℝ → ℝ) (i j : Fin 2) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  p + (Real.smoothTransition t * lam (p j) * (Ψ (p i) - p i)) • EuclideanSpace.single i (1 : ℝ)

variable {Ψ lam : ℝ → ℝ} {i j : Fin 2}

/-- The moved coordinate of a sheared point. -/
theorem axisShear_apply_self (Ψ lam : ℝ → ℝ) (i j : Fin 2) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    axisShear Ψ lam i j t p i = p i + Real.smoothTransition t * lam (p j) * (Ψ (p i) - p i) := by
  simp [axisShear]

/-- The other coordinates of a sheared point are those of the point. -/
theorem axisShear_apply_of_ne (Ψ lam : ℝ → ℝ) {i k : Fin 2} (j : Fin 2) (hk : k ≠ i) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : axisShear Ψ lam i j t p k = p k := by
  simp [axisShear, hk]

/-- The family of shears is smooth in the time and the point together. -/
theorem contDiff_axisShear (hΨ : ContDiff ℝ ∞ Ψ) (hlam : ContDiff ℝ ∞ lam) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => axisShear Ψ lam i j q.1 q.2) := by
  have hc : ∀ k : Fin 2, ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.2 k) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).contDiff.comp contDiff_snd
  exact contDiff_snd.add ((((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (hlam.comp (hc j))).mul ((hΨ.comp (hc i)).sub (hc i))).smul contDiff_const)

/-- The derivative of the interpolation `x ↦ x + s * (Ψ x - x)` between the identity and `Ψ`. -/
theorem hasDerivAt_add_mul_sub (hΨ : ContDiff ℝ ∞ Ψ) (s x : ℝ) :
    HasDerivAt (fun x => x + s * (Ψ x - x)) (1 + s * (deriv Ψ x - 1)) x := by
  have h : HasDerivAt Ψ (deriv Ψ x) x :=
    (hΨ.differentiable (by simp)).differentiableAt.hasDerivAt
  exact (hasDerivAt_id x).add ((h.sub (hasDerivAt_id x)).const_mul s)

/-- A convex combination of `1` and a positive number is positive. -/
theorem one_add_mul_sub_one_pos {s d : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 < d) :
    0 < 1 + s * (d - 1) := by
  rcases hs0.eq_or_lt with rfl | hs
  · simp
  · have := mul_pos hs hd
    nlinarith

/-- The interpolation `x ↦ x + s * (Ψ x - x)`, `0 ≤ s ≤ 1`, between the identity and a function
with positive derivative is strictly increasing. -/
theorem strictMono_add_mul_sub (hΨ : ContDiff ℝ ∞ Ψ) (hΨd : ∀ x, 0 < deriv Ψ x) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : StrictMono (fun x => x + s * (Ψ x - x)) :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_add_mul_sub hΨ s x).deriv]
    exact one_add_mul_sub_one_pos hs0 hs1 (hΨd x)

/-- The interpolation `x ↦ x + s * (Ψ x - x)` between the identity and a continuous function
which is the identity outside a bounded interval is onto. -/
theorem surjective_add_mul_sub (hΨ : ContDiff ℝ ∞ Ψ) {ρ : ℝ} (hΨρ : ∀ x, ρ ≤ |x| → Ψ x = x)
    (s : ℝ) : Function.Surjective (fun x => x + s * (Ψ x - x)) := by
  have hc : Continuous (fun x => x + s * (Ψ x - x)) :=
    continuous_id.add (continuous_const.mul (hΨ.continuous.sub continuous_id))
  refine hc.surjective ?_ ?_
  · refine SmoothReparam.tendsto_atTop_of_eq_affine (b := |ρ|) (α := 1) (β := 0) one_pos
      fun x hx => ?_
    rw [hΨρ x ((le_abs_self ρ).trans (hx.trans (le_abs_self x)))]
    ring
  · refine SmoothReparam.tendsto_atBot_of_eq_affine (a := -|ρ|) (α := 1) (β := 0) one_pos
      fun x hx => ?_
    rw [hΨρ x ((le_abs_self ρ).trans ((le_neg.1 hx).trans (neg_le_abs x)))]
    ring

/-- Each of two distinct indices in `Fin 2` is one or the other. -/
theorem fin_two_eq_or_eq_of_ne (hij : i ≠ j) (k : Fin 2) : k = i ∨ k = j := by
  omega

/-- The interpolation parameter of a shear lies in the unit interval. -/
theorem smoothTransition_mul_mem (hlam : ∀ y, 0 ≤ lam y ∧ lam y ≤ 1) (t y : ℝ) :
    0 ≤ Real.smoothTransition t * lam y ∧ Real.smoothTransition t * lam y ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg t) (hlam y).1,
    mul_le_one₀ (Real.smoothTransition.le_one t) (hlam y).1 (hlam y).2⟩

/-- Each axisShear is a bijection of the plane. -/
theorem bijective_axisShear (hij : i ≠ j) (hΨ : ContDiff ℝ ∞ Ψ) (hΨd : ∀ x, 0 < deriv Ψ x) {ρ : ℝ}
    (hΨρ : ∀ x, ρ ≤ |x| → Ψ x = x) (hlam : ∀ y, 0 ≤ lam y ∧ lam y ≤ 1) (t : ℝ) :
    Function.Bijective (axisShear Ψ lam i j t) := by
  have hs := smoothTransition_mul_mem hlam t
  constructor
  · intro p q hpq
    have hj : p j = q j := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v j) hpq
      simpa only [axisShear_apply_of_ne Ψ lam j hij.symm] using h
    have hi : p i = q i := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) hpq
      simp only [axisShear_apply_self, hj] at h
      exact (strictMono_add_mul_sub hΨ hΨd (hs (q j)).1 (hs (q j)).2).injective h
    ext k
    rcases fin_two_eq_or_eq_of_ne hij k with rfl | rfl
    · exact hi
    · exact hj
  · intro q
    obtain ⟨x, hx⟩ := surjective_add_mul_sub hΨ hΨρ (Real.smoothTransition t * lam (q j)) (q i)
    have hx' : x + Real.smoothTransition t * lam (q j) * (Ψ x - x) = q i := hx
    refine ⟨q + (x - q i) • EuclideanSpace.single i (1 : ℝ), ?_⟩
    have e1 : (q + (x - q i) • EuclideanSpace.single i (1 : ℝ)) i = x := by simp
    have e2 : (q + (x - q i) • EuclideanSpace.single i (1 : ℝ)) j = q j := by
      simp [hij.symm]
    ext k
    rcases fin_two_eq_or_eq_of_ne hij k with rfl | rfl
    · rw [axisShear_apply_self, e1, e2, hx']
    · rw [axisShear_apply_of_ne Ψ lam _ hij.symm, e2]

/-- Each axisShear has an invertible derivative at every point. -/
theorem exists_hasFDerivAt_axisShear (hij : i ≠ j) (hΨ : ContDiff ℝ ∞ Ψ) (hΨd : ∀ x, 0 < deriv Ψ x)
    (hlamc : ContDiff ℝ ∞ lam) (hlam : ∀ y, 0 ≤ lam y ∧ lam y ≤ 1) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ f' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (axisShear Ψ lam i j t)
        (f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) p := by
  have hs := smoothTransition_mul_mem hlam t (p j)
  have hpi : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) => p i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt
  have hpj : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) => p j)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).hasFDerivAt
  have hΨ' : HasDerivAt Ψ (deriv Ψ (p i)) (p i) :=
    (hΨ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hlam' : HasDerivAt lam (deriv lam (p j)) (p j) :=
    (hlamc.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 := hΨ'.comp_hasFDerivAt p hpi
  have h2 := hlam'.comp_hasFDerivAt p hpj
  have h3 := (h2.const_mul (Real.smoothTransition t)).mul (h1.sub hpi)
  have h4 := (hasFDerivAt_id p).add (h3.smul_const (EuclideanSpace.single i (1 : ℝ)))
  set c' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (Real.smoothTransition t * lam (p j)) •
        (deriv Ψ (p i) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i -
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) +
      (Ψ (p i) - p i) •
        Real.smoothTransition t • deriv lam (p j) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j
    with hc'
  set f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ _ + c'.smulRight (EuclideanSpace.single i (1 : ℝ)) with hf'
  have h5 : HasFDerivAt (axisShear Ψ lam i j t) f' p := h4
  have hinj : Function.Injective f' := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hvj : v j = 0 := by
      have h := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w j) hv
      simpa [hf', hij.symm] using h
    have hvi : v i = 0 := by
      have h := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w i) hv
      have h' : v i * (1 + Real.smoothTransition t * lam (p j) * (deriv Ψ (p i) - 1)) = 0 := by
        simp [hf', hc', hvj] at h
        linear_combination h
      rcases mul_eq_zero.1 h' with h0 | h0
      · exact h0
      · exact absurd h0 (one_add_mul_sub_one_pos hs.1 hs.2 (hΨd (p i))).ne'
    ext k
    rcases fin_two_eq_or_eq_of_ne hij k with rfl | rfl
    · exact hvi
    · exact hvj
  refine ⟨ContinuousLinearEquiv.ofBijective f' (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj)), ?_⟩
  rw [ContinuousLinearEquiv.coe_ofBijective]
  exact h5

/-- A smooth bump function of the line with values in the unit interval, equal to `1` on
`[-ρ / 2, ρ / 2]` and to `0` outside `(-ρ, ρ)`. -/
theorem exists_contDiff_bump_abs {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ lam : ℝ → ℝ, ContDiff ℝ ∞ lam ∧ (∀ y, 0 ≤ lam y ∧ lam y ≤ 1) ∧
      (∀ y, |y| ≤ ρ / 2 → lam y = 1) ∧ ∀ y, ρ ≤ |y| → lam y = 0 := by
  have h : (ρ / 2) ^ 2 < ρ ^ 2 := by nlinarith
  refine ⟨fun y => 1 - SmoothReparam.step ((ρ / 2) ^ 2) (ρ ^ 2) (y ^ 2), ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub ((SmoothReparam.contDiff_step _ _).comp (contDiff_id.pow 2))
  · intro y
    exact ⟨sub_nonneg.2 (SmoothReparam.step_le_one _ _ _),
      sub_le_self _ (SmoothReparam.step_nonneg _ _ _)⟩
  · intro y hy
    have h1 : y ^ 2 ≤ (ρ / 2) ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) hy 2
    simp [SmoothReparam.step_of_le h h1]
  · intro y hy
    have h1 : ρ ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ hρ.le hy 2
    simp [SmoothReparam.step_of_ge h h1]

/-- Scaling of one axis of the plane near the origin by an isotopy: for distinct coordinates
`i`, `j` and `a, ρ > 0` there is a diffeomorphism of `ℝ × ℝ²` preserving the time, which is the
identity at time `0` and at the points with `ρ ≤ |x i|` or `ρ ≤ |x j|`, multiplies the coordinate
`i` by `a` at time `1` near the origin, never changes the coordinate `j` and always multiplies the
coordinate `i` by a positive number. -/
theorem exists_isotopy_scaling_axis {i j : Fin 2} (hij : i ≠ j) {a ρ : ℝ} (ha : 0 < a)
    (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ ∃ G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2),
        𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × EuclideanSpace ℝ (Fin 2)),
      (∀ t x, (G (t, x)).1 = t) ∧ (∀ x, G (0, x) = (0, x)) ∧
      (∀ t x, (ρ ≤ |x i| ∨ ρ ≤ |x j|) → G (t, x) = (t, x)) ∧
      (∀ x, |x i| ≤ r → |x j| ≤ r → (G (1, x)).2 i = a * x i) ∧
      (∀ t x, (G (t, x)).2 j = x j) ∧
      ∀ t x, ∃ α : ℝ, 0 < α ∧ (G (t, x)).2 i = α * x i := by
  obtain ⟨r₀, hr₀, -, Ψ, hΨ, hΨd, hΨr, hΨρ⟩ := exists_contDiff_deriv_pos_eq_mul ha hρ
  obtain ⟨lam, hlamc, hlam, hlam1, hlam0⟩ := exists_contDiff_bump_abs hρ
  obtain ⟨G, hG⟩ := exists_isotopy_of_bijective (h := axisShear Ψ lam i j)
    (contDiff_axisShear hΨ hlamc i j) (bijective_axisShear hij hΨ hΨd hΨρ hlam)
    (exists_hasFDerivAt_axisShear hij hΨ hΨd hlamc hlam)
  have h0 : Ψ 0 = 0 := by rw [hΨr 0 (by simpa using hr₀.le), mul_zero]
  refine ⟨min r₀ (ρ / 2), lt_min hr₀ (by positivity), G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x
    rw [hG]
  · intro x
    rw [hG]
    simp [axisShear]
  · intro t x hx
    rw [hG]
    have h : Real.smoothTransition t * lam (x j) * (Ψ (x i) - x i) = 0 := by
      rcases hx with h | h
      · rw [hΨρ _ h, sub_self, mul_zero]
      · rw [hlam0 _ h, mul_zero, zero_mul]
    simp [axisShear, h]
  · intro x hxi hxj
    rw [hG, axisShear_apply_self, Real.smoothTransition.one, hlam1 _ (hxj.trans (min_le_right _ _)),
      hΨr _ (hxi.trans (min_le_left _ _))]
    ring
  · intro t x
    rw [hG]
    exact axisShear_apply_of_ne Ψ lam j hij.symm t x
  · intro t x
    rw [hG]
    have hs := smoothTransition_mul_mem hlam t (x j)
    have hmono := strictMono_add_mul_sub hΨ hΨd hs.1 hs.2
    change ∃ α : ℝ, 0 < α ∧ axisShear Ψ lam i j t x i = α * x i
    rw [axisShear_apply_self]
    rcases lt_trichotomy (x i) 0 with h | h | h
    · refine ⟨(x i + Real.smoothTransition t * lam (x j) * (Ψ (x i) - x i)) / x i,
        div_pos_of_neg_of_neg ?_ h, ?_⟩
      · have h1 := hmono h
        simpa [h0] using h1
      · rw [div_mul_cancel₀ _ h.ne]
    · refine ⟨1, one_pos, ?_⟩
      rw [h, h0]
      ring
    · refine ⟨(x i + Real.smoothTransition t * lam (x j) * (Ψ (x i) - x i)) / x i,
        div_pos ?_ h, ?_⟩
      · have h1 := hmono h
        simpa [h0] using h1
      · rw [div_mul_cancel₀ _ h.ne']

/-- **Axis scaling by an isotopy of the plane.**  For `a, b, R > 0` there are a radius `r > 0`
and a diffeomorphism of `ℝ × ℝ²` which preserves the time coordinate, is the identity at time `0`
and outside the closed ball of radius `R`, at time `1` multiplies the two coordinates of the
points of the closed ball of radius `r` by `a` and by `b`, and at every time multiplies each
coordinate of every point by a positive number. -/
theorem exists_axis_scaling_isotopy {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ∃ G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2),
        𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × EuclideanSpace ℝ (Fin 2)),
      (∀ q, (G q).1 = q.1) ∧ (∀ x, G (0, x) = (0, x)) ∧
      (∀ t, ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, G (t, x) = (t, x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
        (G (1, x)).2 0 = a * x 0 ∧ (G (1, x)).2 1 = b * x 1) ∧
      ∀ t x, ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ (G (t, x)).2 0 = α * x 0 ∧ (G (t, x)).2 1 = β * x 1 := by
  obtain ⟨r₁, hr₁, G₁, h₁t, h₁0, h₁id, h₁s, h₁j, h₁pos⟩ :=
    exists_isotopy_scaling_axis (i := 0) (j := 1) (by decide) ha (half_pos hR)
  obtain ⟨r₂, hr₂, G₂, h₂t, h₂0, h₂id, h₂s, h₂j, h₂pos⟩ :=
    exists_isotopy_scaling_axis (i := 1) (j := 0) (by decide) hb (half_pos hR)
  have e₁ : ∀ t x, G₁ (t, x) = (t, (G₁ (t, x)).2) := fun t x => Prod.ext (h₁t t x) rfl
  have hcoord : ∀ (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2), |x k| ≤ ‖x‖ := fun x k => by
    simpa using PiLp.norm_apply_le x k
  have hfar : ∀ x : EuclideanSpace ℝ (Fin 2), x ∉ Metric.closedBall 0 R →
      R / 2 ≤ |x 0| ∨ R / 2 ≤ |x 1| := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have h1 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h2 : x 0 ^ 2 < (R / 2) ^ 2 := by
      rw [← sq_abs (x 0)]
      exact pow_lt_pow_left₀ hcon.1 (abs_nonneg _) two_ne_zero
    have h3 : x 1 ^ 2 < (R / 2) ^ 2 := by
      rw [← sq_abs (x 1)]
      exact pow_lt_pow_left₀ hcon.2 (abs_nonneg _) two_ne_zero
    nlinarith [norm_nonneg x]
  refine ⟨min r₁ (min r₂ (r₂ / a)), lt_min hr₁ (lt_min hr₂ (div_pos hr₂ ha)), G₁.trans G₂,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, x⟩
    rw [Diffeomorph.coe_trans, Function.comp_apply, e₁ t x, h₂t]
  · intro x
    rw [Diffeomorph.coe_trans, Function.comp_apply, h₁0, h₂0]
  · intro t x hx
    have h := hfar x hx
    rw [Diffeomorph.coe_trans, Function.comp_apply, h₁id t x h, h₂id t x h.symm]
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx₁ : ∀ k, |x k| ≤ r₁ := fun k => (hcoord x k).trans (hx.trans (min_le_left _ _))
    have hx₂ : ∀ k, |x k| ≤ r₂ := fun k =>
      (hcoord x k).trans (hx.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hx₃ : |x 0| * a ≤ r₂ :=
      (le_div_iff₀ ha).1 ((hcoord x 0).trans (hx.trans ((min_le_right _ _).trans
        (min_le_right _ _))))
    have hy0 : (G₁ (1, x)).2 0 = a * x 0 := h₁s x (hx₁ 0) (hx₁ 1)
    have hy1 : (G₁ (1, x)).2 1 = x 1 := h₁j 1 x
    rw [Diffeomorph.coe_trans, Function.comp_apply, e₁ 1 x]
    constructor
    · rw [h₂j 1, hy0]
    · rw [h₂s _ (by rw [hy1]; exact hx₂ 1)
        (by rw [hy0, abs_mul, abs_of_pos ha, mul_comm]; exact hx₃), hy1]
  · intro t x
    obtain ⟨α, hα, hαx⟩ := h₁pos t x
    obtain ⟨β, hβ, hβy⟩ := h₂pos t (G₁ (t, x)).2
    refine ⟨α, β, hα, hβ, ?_, ?_⟩
    · rw [Diffeomorph.coe_trans, Function.comp_apply, e₁ t x, h₂j t, hαx]
    · rw [Diffeomorph.coe_trans, Function.comp_apply, e₁ t x, hβy, h₁j t x]

end PlaneIsotopy
