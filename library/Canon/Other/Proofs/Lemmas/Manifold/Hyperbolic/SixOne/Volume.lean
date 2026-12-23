import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.SaddleValue
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Volume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.BlochWigner
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Gluing

/-!
# The volume of the four tetrahedra for the knot `6₁`

The four tetrahedra have the cross ratios `1 / r`, `1 / (u r)`, `u`, `1 / r`, the second over a
triangle with an obtuse angle. So the glued space has a sum of values of the Bloch–Wigner function
as hyperbolic volume, and by the five-term relation this is, at a saddle of the potential of `6₁`,
`2π` times the real part of the potential.

## Main results

* `Canon.SixOne.hasHyperbolicVolume_gluing`
* `Canon.SixOne.IsSaddle.hasHyperbolicVolume_gluing`
-/

noncomputable section

open Real

namespace Canon.SixOne

open UpperHalfSpace3 IdealTetrahedron

variable {u : ℂ}

/-- The sign of the real part of a signed product of powers is that of the cosine of its
argument. -/
theorem re_monomialValue (hu : IsShape u) {p : Monomial} (hp : p ∈ shapes) :
    (|shapeArg u p| < π / 2 → 0 < (monomialValue u p).re) ∧
      (π / 2 < |shapeArg u p| → (monomialValue u p).re < 0) := by
  obtain ⟨hlt, hne⟩ := abs_shapeArg hu hp
  have e := arg_monomialValue hu hp
  have hn : 0 < ‖monomialValue u p‖ :=
    norm_pos_iff.2 fun h0 => hne (by rw [← e, h0, Complex.arg_zero])
  rw [← Complex.norm_mul_cos_arg (monomialValue u p), e, ← cos_abs]
  refine ⟨fun h => mul_pos hn (cos_pos_of_mem_Ioo ⟨?_, h⟩), fun h => ?_⟩
  · linarith [pi_pos, abs_nonneg (shapeArg u p)]
  · exact mul_neg_of_pos_of_neg hn (cos_neg_of_pi_div_two_lt_of_lt h (by linarith [pi_pos]))

/-- The flag of each tetrahedron that presents it over a triangle with the apex at its shape. -/
def shapeFlag (i : Fin 4) : Equiv.Perm (Fin 4) :=
  if i = 0 ∨ i = 2 then Equiv.swap 1 2 else tilePerm 1 3

/-- The shapes of the four tetrahedra. -/
def tileShape (u : ℂ) : Fin 4 → ℂ := ![(ratio u)⁻¹, (u * ratio u)⁻¹, u, (ratio u)⁻¹]

theorem shapeFlag_exp : ∀ i, flagExp (i, shapeFlag i) =
    ![((0, -1, 1) : Monomial), (-1, -1, 1), (1, 0, 1), (0, -1, 1)] i := by
  decide +kernel

/-- The measure of each tetrahedron. -/
theorem hyperbolicMeasure_cell_tileVertex (hu : IsShape u) (i : Fin 4) :
    0 ≤ blochWigner (tileShape u i) ∧
      hyperbolicMeasure (cell (tileVertex u i)) = ENNReal.ofReal (blochWigner (tileShape u i)) := by
  obtain ⟨a1, a2⟩ := hu.arg_mem
  obtain ⟨b1, b2⟩ := hu.arg_ratio_mem
  have c1 := hu.add_neg
  have c2 := hu.three_add_lt
  have c3 := hu.two_sub_lt
  have hπ := pi_pos
  have h0 := hu.ne_zero
  have hr := hu.ratio_ne_zero
  have h := hu.quartic
  have hw := hu.sq_mul_invSq
  rw [← cell_comp_perm (tileVertex u i) (shapeFlag i)]
  have hz := crossRatio_tileVertex hu (i, shapeFlag i)
  simp only [shapeFlag_exp] at hz
  have hval : monomialValue u
      (![((0, -1, 1) : Monomial), (-1, -1, 1), (1, 0, 1), (0, -1, 1)] i) = tileShape u i := by
    fin_cases i <;> simp [monomialValue, tileShape, mul_comm]
  rw [hval] at hz
  have mem : ∀ p ∈ ([(0, -1, 1), (-1, -1, 1), (1, 0, 1), (2, 0, -1), (-2, -1, 1), (-2, 0, -1),
      (4, 1, -1), (3, 1, 1), (3, 0, 1)] : List Monomial), p ∈ shapes := by decide +kernel
  have him : 0 < (tileShape u i).im := by
    have hs : ∀ p ∈ ([(0, -1, 1), (-1, -1, 1), (1, 0, 1)] : List Monomial),
        p ∈ shapes ∧ imSign p = 1 := by decide +kernel
    obtain ⟨hp, hsign⟩ := hs _ (show ![((0, -1, 1) : Monomial), (-1, -1, 1), (1, 0, 1),
      (0, -1, 1)] i ∈ _ by fin_cases i <;> simp)
    have := imSign_mul_im_pos hu hp
    rw [hval, hsign, Int.cast_one, one_mul] at this
    exact this
  have hv : IsIndependent (tileVertex u i ∘ shapeFlag i) := by
    refine isIndependent_of_crossRatio ?_ ?_ ?_ ?_ fun h' => ?_
    iterate 4
      exact vecDet_tileVertex_ne_zero hu i ((shapeFlag i).injective.ne (by decide))
    simp only [Function.comp_apply] at h'
    rw [hz] at h'
    exact him.ne' h'
  refine hyperbolicMeasure_cell_eq_blochWigner hv hz him ?_
  have hn : 0 < Complex.normSq (tileShape u i) :=
    Complex.normSq_pos.2 fun h' => by simp [h'] at him
  have pos : ∀ {p : Monomial}, p ∈ shapes → -(π / 2) < shapeArg u p → shapeArg u p < π / 2 →
      0 < (monomialValue u p).re := fun hp l r => (re_monomialValue hu hp).1 (abs_lt.2 ⟨l, r⟩)
  have key : ∀ {z : ℂ}, 0 < Complex.normSq z →
      (0 < (1 - 1 / z).re → z.re < Complex.normSq z) ∧
        ((1 - 1 / z).re < 0 → Complex.normSq z < z.re) := fun {z} hz => by
    simp [Complex.inv_re, div_lt_one hz, one_lt_div hz]
  obtain ⟨k1, k2⟩ := key hn
  rcases (show i = 1 ∨ i = 2 ∨ i = 0 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | hi
  · right
    refine k2 ?_
    have e : 1 - 1 / tileShape u 1 = monomialValue u (3, 0, 1) := by
      simp [tileShape, monomialValue, ratio, invSq]
      norm_cast
      grind
    rw [e]
    refine (re_monomialValue hu (mem _ (by simp))).2 (lt_of_lt_of_le ?_ (le_abs_self _))
    norm_num [shapeArg, turns]
    linarith
  · left
    have e1 : 1 - tileShape u 2 = monomialValue u (4, 1, -1) := by
      simp [tileShape, monomialValue, ratio, invSq]
      norm_cast
      grind
    have e2 : 1 - 1 / tileShape u 2 = monomialValue u (3, 1, 1) := by
      simp [tileShape, monomialValue, ratio, invSq]
      norm_cast
      grind
    have r0 := pos (mem (1, 0, 1) (by simp)) (by norm_num [shapeArg, turns]; linarith)
      (by norm_num [shapeArg, turns]; linarith)
    have r1 := pos (mem (4, 1, -1) (by simp)) (by norm_num [shapeArg, turns]; linarith)
      (by norm_num [shapeArg, turns]; linarith)
    have r2 := pos (mem (3, 1, 1) (by simp)) (by norm_num [shapeArg, turns]; linarith)
      (by norm_num [shapeArg, turns]; linarith)
    rw [← e1] at r1
    rw [← e2] at r2
    refine ⟨by simpa [tileShape, monomialValue] using r0, by simpa using r1, k1 r2⟩
  · left
    have e : tileShape u i = (ratio u)⁻¹ := by rcases hi with rfl | rfl <;> rfl
    rw [e] at k1 ⊢
    have e1 : 1 - (ratio u)⁻¹ = monomialValue u (-2, -1, 1) := by
      simp [monomialValue, ratio]
      rw [show (u ^ (2 : ℕ))⁻¹ = invSq u from (eq_inv_of_mul_eq_one_right hw).symm]
      have : 1 + invSq u ≠ 0 := hr
      field_simp
      ring
    have e2 : 1 - 1 / (ratio u)⁻¹ = monomialValue u (-2, 0, -1) := by
      simp [monomialValue, ratio]
      exact eq_inv_of_mul_eq_one_right hw
    have r0 := pos (mem (0, -1, 1) (by simp)) (by norm_num [shapeArg, turns]; linarith)
      (by norm_num [shapeArg, turns]; linarith)
    have r1 := pos (mem (-2, -1, 1) (by simp)) (by norm_num [shapeArg, turns]; linarith)
      (by norm_num [shapeArg, turns]; linarith)
    have r2 := pos (mem (-2, 0, -1) (by simp)) (by norm_num [shapeArg, turns]; linarith)
      (by norm_num [shapeArg, turns]; linarith)
    rw [← e1] at r1
    rw [← e2] at r2
    refine ⟨by simpa [monomialValue] using r0, by simpa using r1, k1 r2⟩

/-- The four glued tetrahedra have the sum of their Bloch–Wigner values as hyperbolic volume. -/
theorem hasHyperbolicVolume_gluing (hu : IsShape u) :
    HasHyperbolicVolume (Quot (gluing hu).Glue)
      (2 * blochWigner (ratio u)⁻¹ + blochWigner (u * ratio u)⁻¹ + blochWigner u) := by
  have h := IdealGluing.hasHyperbolicVolume (isMatched_gluing hu) (isGauge_gluing hu)
    (fun i => (hyperbolicMeasure_cell_tileVertex hu i).1)
    (fun i => (hyperbolicMeasure_cell_tileVertex hu i).2)
  convert h using 1
  simp [Fin.sum_univ_four, tileShape]
  ring

variable {x₀ y₀ : ℂ}

/-- The root of the quartic given by a saddle. -/
def saddleShape (x₀ y₀ : ℂ) : ℂ :=
  -(Complex.exp (2 * π * Complex.I * x₀) * Complex.exp (2 * π * Complex.I * y₀))⁻¹

/-- The algebra at a saddle. -/
theorem IsSaddle.quartic (hs : IsSaddle x₀ y₀) :
    saddleShape x₀ y₀ ^ 4 + saddleShape x₀ y₀ ^ 2 - saddleShape x₀ y₀ + 1 = 0 ∧
      ratio (saddleShape x₀ y₀) = Complex.exp (2 * π * Complex.I * x₀) := by
  obtain ⟨h1, h2⟩ := hs.exp_equations
  obtain ⟨hX, -, -⟩ := hs.mem_strips
  simp only [saddleShape]
  set r := Complex.exp (2 * π * Complex.I * x₀)
  set z := Complex.exp (2 * π * Complex.I * y₀)
  have hr : r ≠ 0 := Complex.exp_ne_zero _
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hr1 : 1 - r ≠ 0 :=
    Complex.slitPlane_ne_zero (QuantumDilog.one_sub_exp_mem_slitPlane _ hX.1 hX.2)
  have hQ : r ^ 4 - 3 * r ^ 3 + 6 * r ^ 2 - 5 * r + 2 = 0 := by
    refine mul_left_cancel₀ (mul_ne_zero hr hr1) ?_
    grind
  have k1 : (r * z) ^ 2 = r - 1 := by grind
  have k2 : (r - 1) * (r * z) = r - 1 - r ^ 2 := by grind
  have hq : (-(r * z)⁻¹) ^ 4 + (-(r * z)⁻¹) ^ 2 - -(r * z)⁻¹ + 1 = 0 := by
    have hne : r * z ≠ 0 := mul_ne_zero hr hz
    field_simp
    grind
  refine ⟨hq, ?_⟩
  have hu2 : (-(r * z)⁻¹) ^ 2 * invSq (-(r * z)⁻¹) = 1 := by
    simp only [invSq]
    linear_combination (-(-(r * z)⁻¹) - 1) * hq
  have : invSq (-(r * z)⁻¹) = (r * z) ^ 2 := by
    have hne : r * z ≠ 0 := mul_ne_zero hr hz
    generalize invSq (-(r * z)⁻¹) = w at hu2
    field_simp at hu2
    linear_combination hu2
  rw [ratio, this, k1]
  ring

/-- The real and imaginary part of a number in polar form. -/
theorem re_im_polar {w : ℂ} {θ : ℝ} (h : w = (‖w‖ : ℂ) * Complex.exp (θ * Complex.I)) :
    w.re = ‖w‖ * cos θ ∧ w.im = ‖w‖ * sin θ := by
  constructor <;> conv_lhs => rw [h]
  · simp [Complex.exp_ofReal_mul_I_re]
  · simp [Complex.exp_ofReal_mul_I_im]

/-- The arguments at a saddle. -/
theorem IsSaddle.arg_shape (hs : IsSaddle x₀ y₀) :
    (saddleShape x₀ y₀).arg = 3 * π - 2 * π * (x₀.re + y₀.re) ∧
      (Complex.exp (2 * π * Complex.I * x₀)).arg = 2 * π * x₀.re - 2 * π := by
  obtain ⟨a1, a2⟩ := hs.re_fst
  obtain ⟨b1, b2⟩ := hs.re_snd
  have hπ := pi_pos
  have argExp : ∀ (t : ℂ) (θ : ℝ) (k : ℤ), θ = t.im + k * (2 * π) → -π < θ → θ ≤ π →
      (Complex.exp t).arg = θ := by
    intro t θ k h l1 l2
    have e : Complex.exp t = Complex.exp (t + k * (2 * π * Complex.I)) := by
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [e, Complex.arg_exp, (toIocMod_eq_self _).2 (by simp; constructor <;> linarith)]
    simp [h]
  refine ⟨?_, argExp _ _ (-1) (by simp; ring) (by nlinarith) (by nlinarith)⟩
  rw [saddleShape, ← Complex.exp_add, ← Complex.exp_neg, ← neg_one_mul,
    ← Complex.exp_pi_mul_I, ← Complex.exp_add]
  exact argExp _ _ 1 (by simp; ring) (by nlinarith) (by nlinarith)

/-- The number `exp (2 π i x)` at a saddle lies in the fourth quadrant, right of `1 / 2`. -/
theorem IsSaddle.re_exp_fst (hs : IsSaddle x₀ y₀) :
    1 / 2 < (Complex.exp (2 * π * Complex.I * x₀)).re ∧
      (Complex.exp (2 * π * Complex.I * x₀)).im < 0 := by
  obtain ⟨a1, a2⟩ := hs.re_fst
  obtain ⟨c1, c2⟩ := hs.im_fst
  have hπ := pi_pos
  set β := 2 * π * x₀.re - 2 * π with hβ
  have hexp : (Complex.exp (2 * π * Complex.I * x₀)).re = exp (-(2 * π * x₀.im)) * cos β ∧
      (Complex.exp (2 * π * Complex.I * x₀)).im = exp (-(2 * π * x₀.im)) * sin β := by
    rw [hβ, cos_sub_two_pi, sin_sub_two_pi]
    simp [Complex.exp_im, Complex.exp_re]
  rw [hexp.1, hexp.2]
  refine ⟨?_, mul_neg_of_pos_of_neg (exp_pos _)
    (sin_neg_of_neg_of_neg_pi_lt (by rw [hβ]; nlinarith) (by rw [hβ]; nlinarith))⟩
  have hc : 1 / 2 - 7 / 250 ≤ cos β := by
    have h := cos_le_cos_of_nonneg_of_le_pi (x := -β) (y := π / 3 + π / 250)
      (by rw [hβ]; nlinarith) (by linarith) (by rw [hβ]; nlinarith)
    rw [cos_neg, cos_add, cos_pi_div_three, sin_pi_div_three] at h
    have h1 : 1 - (π / 250) ^ 2 / 2 ≤ cos (π / 250) := one_sub_sq_div_two_le_cos
    have h2 : sin (π / 250) ≤ π / 250 := sin_le (by positivity)
    have h3 : sqrt 3 ≤ 7 / 4 := Real.sqrt_le_iff.2 (by norm_num)
    have h4 : 0 ≤ sin (π / 250) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    nlinarith [Real.pi_lt_d6, mul_le_mul h3 h2 h4 (by norm_num : (0 : ℝ) ≤ 7 / 4)]
  have he : 3 / 2 ≤ exp (-(2 * π * x₀.im)) :=
    le_trans (by nlinarith [Real.pi_gt_d6]) (add_one_le_exp _)
  nlinarith

/-- The bound on the real part of the product at a saddle. -/
theorem IsSaddle.neg_one_lt_re_mul (hs : IsSaddle x₀ y₀) :
    -1 < (Complex.exp (2 * π * Complex.I * x₀) * Complex.exp (2 * π * Complex.I * y₀)).re := by
  obtain ⟨a1, a2⟩ := hs.re_fst
  obtain ⟨b1, b2⟩ := hs.re_snd
  obtain ⟨c1, c2⟩ := hs.im_fst
  obtain ⟨d1, d2⟩ := hs.im_snd
  have hπ := pi_pos
  rw [← Complex.exp_add, ← mul_add, show (Complex.exp (2 * π * Complex.I * (x₀ + y₀))).re =
    exp (-(2 * π * (x₀.im + y₀.im))) * cos (2 * π * (x₀.re + y₀.re)) by
      simp [Complex.exp_re]]
  set t := -(2 * π * (x₀.im + y₀.im)) with ht
  have ht' : t ≤ 2 / 9 := by
    have := mul_le_mul_of_nonneg_left (show -(x₀.im + y₀.im) ≤ 353 / 10000 by linarith)
      (by positivity : (0 : ℝ) ≤ 2 * π)
    rw [ht]
    linarith [Real.pi_lt_d6]
  have het : exp t ≤ 9 / 7 :=
    (exp_le_exp.2 ht').trans ((exp_bound_div_one_sub_of_interval (by norm_num)
      (by norm_num)).trans (by norm_num))
  have hlow : -(3 / 4) ≤ cos (2 * π * (x₀.re + y₀.re)) := by
    rw [← cos_sub_two_pi]
    have h := cos_le_cos_of_nonneg_of_le_pi (x := 2 * π * (x₀.re + y₀.re) - 2 * π)
      (y := 3 * π / 4) (by nlinarith) (by linarith) (by nlinarith)
    rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four] at h
    have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 (by norm_num)
    linarith
  nlinarith [exp_pos t]

/-- At a saddle the root is a shape. -/
theorem IsSaddle.isShape (hs : IsSaddle x₀ y₀) : IsShape (saddleShape x₀ y₀) := by
  obtain ⟨hq, hratio⟩ := hs.quartic
  obtain ⟨hargu, hargr⟩ := hs.arg_shape
  obtain ⟨hre, hrim⟩ := hs.re_exp_fst
  obtain ⟨a1, a2⟩ := hs.re_fst
  obtain ⟨b1, b2⟩ := hs.re_snd
  have hrz := hs.neg_one_lt_re_mul
  have hπ := pi_pos
  have hy : 1 / 2 < y₀.re := lt_of_le_of_ne b1 (Ne.symm hs.re_snd_ne_half)
  set r := Complex.exp (2 * π * Complex.I * x₀)
  set u := saddleShape x₀ y₀ with hu
  set α := 3 * π - 2 * π * (x₀.re + y₀.re) with hα
  set β := 2 * π * x₀.re - 2 * π with hβ
  have hu2 : u ^ 2 * (r - 1) = 1 := by
    rw [← hratio, ratio, invSq]
    linear_combination (-u - 1) * hq
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu2
  have hr0 : r ≠ 0 := Complex.exp_ne_zero _
  have himp : (r ^ 2 - r).im < 0 := by
    simp [pow_two]
    nlinarith
  have pU : u = (‖u‖ : ℂ) * Complex.exp (α * Complex.I) := by
    rw [← hargu, Complex.norm_mul_exp_arg_mul_I]
  have pR : r = (‖r‖ : ℂ) * Complex.exp (β * Complex.I) := by
    rw [← hargr, Complex.norm_mul_exp_arg_mul_I]
  have e3 : u * u * u = (r ^ 2 - r + 1)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hratio, ratio, invSq]
    grind
  have h3 : 3 * α < π := by
    by_contra hc
    push Not at hc
    have hsin : sin (α + α + α) ≤ 0 := by
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by rw [hα]; nlinarith) (by linarith)
    have h := (re_im_polar (polar_mul (polar_mul pU pU) pU)).2
    have hpos : 0 < (u * u * u).im := by
      rw [e3, Complex.inv_im]
      refine div_pos (by simpa using himp) (Complex.normSq_pos.2 fun h0 => ?_)
      rw [h0, inv_zero] at e3
      simp [hu0] at e3
    nlinarith [norm_nonneg (u * u * u)]
  have h2 : 2 * α - β < π := by
    by_contra hc
    push Not at hc
    have hsin : sin (α + α - β) ≤ 0 := by
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by rw [hα, hβ]; nlinarith) (by linarith)
    have h := (re_im_polar (polar_div (polar_mul pU pU) pR)).2
    have h' : u * u / r = (r ^ 2 - r)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      field_simp
      linear_combination hu2
    have hpos : 0 < (u * u / r).im := by
      rw [h', Complex.inv_im]
      refine div_pos (neg_pos.2 himp) (Complex.normSq_pos.2 fun h0 => ?_)
      simp [h0] at himp
    nlinarith [norm_nonneg (u * u / r)]
  have h31 : 3 * α + β < π / 2 := by
    by_contra hc
    push Not at hc
    have hcos : cos (α + α + α + β) ≤ 0 :=
      cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by rw [hα, hβ]; nlinarith)
    have h := (re_im_polar (polar_mul (polar_mul (polar_mul pU pU) pU) pR)).1
    have heq : u * u * u * r = 1 + r * Complex.exp (2 * π * Complex.I * y₀) := by
      have hinv : r * Complex.exp (2 * π * Complex.I * y₀) = -u⁻¹ := by
        rw [hu, saddleShape, inv_neg, inv_inv, neg_neg]
      rw [hinv]
      field_simp
      linear_combination hq + u ^ 2 * hu2
    have hpos : 0 < (u * u * u * r).re := by
      rw [heq, Complex.add_re, Complex.one_re]
      linarith
    nlinarith [norm_nonneg (u * u * u * r)]
  exact ⟨hq, by rw [hargu]; exact ⟨by rw [hα]; nlinarith, by linarith⟩,
    by rw [hratio, hargr]; exact ⟨by rw [hβ]; nlinarith, by rw [hβ]; nlinarith⟩,
    by rw [hratio, hargu, hargr, hα, hβ]; nlinarith, by rw [hratio, hargu, hargr]; exact h31,
    by rw [hratio, hargu, hargr]; exact h2⟩

/-- At a saddle the glued tetrahedra have `2π` times the real part of the potential as hyperbolic
volume. -/
theorem IsSaddle.hasHyperbolicVolume_gluing (hs : IsSaddle x₀ y₀) :
    HasHyperbolicVolume (Quot (gluing hs.isShape).Glue) (2 * π * (potential x₀ y₀).re) := by
  convert SixOne.hasHyperbolicVolume_gluing hs.isShape using 1
  rw [hs.two_pi_mul_re_potential, hs.quartic.2]
  obtain ⟨-, h2⟩ := hs.exp_equations
  obtain ⟨hX, hY, hZ⟩ := hs.mem_strips
  obtain ⟨a1, a2⟩ := hs.re_fst
  obtain ⟨b1, b2⟩ := hs.re_snd
  have hy : 1 / 2 < y₀.re := lt_of_le_of_ne b1 (Ne.symm hs.re_snd_ne_half)
  have hπ := pi_pos
  have sin_ne : ∀ t : ℂ, t.re ∈ Set.Ioo (0 : ℝ) (1 / 2) ∨ t.re ∈ Set.Ioo (1 / 2 : ℝ) 1 →
      (Complex.exp (2 * π * Complex.I * t)).im ≠ 0 := by
    intro t ht
    simp [Complex.exp_im, (exp_pos _).ne']
    rcases ht with ⟨l, r⟩ | ⟨l, r⟩
    · exact (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).ne'
    · rw [← sin_sub_two_pi]
      exact (sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)).ne
  have hxi := sin_ne x₀ (.inr ⟨by linarith, by linarith⟩)
  have hyi := sin_ne y₀ (.inr ⟨hy, by linarith⟩)
  have hzi := sin_ne (x₀ - y₀) (.inl ⟨by simp; linarith, by simp; linarith⟩)
  rw [mul_sub, Complex.exp_sub] at hzi
  have hny : 1 - Complex.exp (2 * π * Complex.I * y₀) ≠ 0 :=
    Complex.slitPlane_ne_zero (QuantumDilog.one_sub_exp_mem_slitPlane _ hY.1 hY.2)
  rw [saddleShape]
  set r := Complex.exp (2 * π * Complex.I * x₀) with hr
  set z := Complex.exp (2 * π * Complex.I * y₀) with hz
  have hr0 : r ≠ 0 := Complex.exp_ne_zero _
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hzy : z⁻¹.im ≠ 0 := by simp [Complex.inv_im, hyi, hz0]
  have five := blochWigner_five_term hxi hzy (by simpa [div_eq_mul_inv] using hzi)
  rw [← div_eq_mul_inv] at five
  have hne : ∀ {w : ℂ}, w.im ≠ 0 → w ≠ 0 ∧ w ≠ 1 :=
    fun h => ⟨fun e => h (by simp [e]), fun e => h (by simp [e])⟩
  have hzr : z - r = r * z * (1 - z) := by linear_combination h2
  have hden : 1 - r / z = r * (1 - z) := by field_simp; linear_combination hzr
  have eY : (1 - z⁻¹) / (1 - r / z) = -(r * z)⁻¹ := by
    rw [hden]; field_simp; ring
  have eX : (1 - r) / (1 - r / z) = 1 - 1 / (-z) := by
    rw [hden]; field_simp; linear_combination h2
  have hn : (-z).im ≠ 0 := by simpa using hyi
  have eW : (-(r * z)⁻¹ * r)⁻¹ = -z := by field_simp
  rw [eX, eY, blochWigner_one_sub, blochWigner_one_sub, one_div (-z),
    blochWigner_inv (hne hn).1 (hne hn).2, blochWigner_inv (hne hyi).1 (hne hyi).2] at five
  rw [eW, blochWigner_inv hr0 (hne hxi).2]
  linarith

end Canon.SixOne

end
