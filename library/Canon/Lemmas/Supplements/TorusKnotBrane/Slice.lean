/-
A slice of the brane of a torus knot.
-/
import Canon.Lemmas.Supplements.TorusKnotBrane.Isotropic

/-!
# A slice of the brane of a torus knot

The points of the brane whose covectors stand over one point of the knot form a surface.  On it the
coordinate `ζ` is a parameter: the other two coordinates are explicit functions of `ζ`.

## Main results

* `Supplements.TorusKnotBrane.slicePoint_mem_brane`: the points of the slice lie on the brane.
* `Supplements.TorusKnotBrane.eq_slicePoint`: they are all points over this point of the knot.
-/

noncomputable section

namespace Supplements.TorusKnotBrane

open Complex ComplexConjugate GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

/-- The pairing of the covector with the velocity of the knot, up to a positive factor. -/
def sliceValue (P Q : ℕ) (ε : ℝ) (ζ : ℂ) : ℝ :=
  (Q - P * ‖ζ‖ ^ 2) * ‖1 - √(1 + ε ^ 2) * conj ζ‖ ^ 2 +
    (P - Q * ‖ζ‖ ^ 2) * ‖√(1 + ε ^ 2) + conj ζ‖ ^ 2

/-- The factor for which the pairing has the value that it has on the disc. -/
def sliceRadius (P Q : ℕ) (ε : ℝ) (ζ : ℂ) : ℝ :=
  √((Q + P * (1 + ε ^ 2)) / sliceValue P Q ε ζ)

/-- The squared length of the coordinates `(y, z)` after the radial map. -/
def sliceNorm (P Q : ℕ) (ε : ℝ) (ζ : ℂ) : ℝ :=
  (1 + ‖ζ‖ ^ 2) * (sliceRadius P Q ε ζ * ‖√(1 + ε ^ 2) + conj ζ‖) ^ 2

/-- The point of the slice with the coordinate `ζ`. -/
def slicePoint (P Q : ℕ) (ε : ℝ) (ζ : ℂ) : Fin 3 → ℂ :=
  ![sliceRadius P Q ε ζ * (1 - √(1 + ε ^ 2) * conj ζ),
    sliceRadius P Q ε ζ * (√(1 + ε ^ 2) + conj ζ) * √(1 - ε ^ 2 / sliceNorm P Q ε ζ), ζ]

/-- The points of the slice lie on the brane. -/
theorem slicePoint_mem_brane {P Q : ℕ} (hQ : 0 < Q) {ε : ℝ} {ζ : ℂ}
    (h : 0 < sliceValue P Q ε ζ) (h' : ε ^ 2 < sliceNorm P Q ε ζ) :
    slicePoint P Q ε ζ ∈ brane P Q ε := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hC : 0 < Q + P * (1 + ε ^ 2) := by positivity
  refine mem_brane_of_eq (Real.sqrt_pos.2 (div_pos hC h)) ?_ h'
  rw [sliceRadius, Real.sq_sqrt (div_pos hC h).le]
  exact div_mul_cancel₀ _ h.ne'

/-- The pairing is a smooth function. -/
theorem differentiable_sliceValue (P Q : ℕ) (ε : ℝ) : Differentiable ℝ (sliceValue P Q ε) := by
  intro ζ
  have h1 : DifferentiableAt ℝ (fun ζ : ℂ => ζ) ζ := differentiableAt_id
  exact ((((h1.norm_sq ℂ).const_mul _).const_sub _).mul
    (((h1.star.const_mul (√(1 + ε ^ 2) : ℂ)).const_sub 1).norm_sq ℂ)).add
      ((((h1.norm_sq ℂ).const_mul _).const_sub _).mul ((h1.star.const_add _).norm_sq ℂ))

/-- The factor is a smooth function where the pairing is positive. -/
theorem differentiableAt_sliceRadius {P Q : ℕ} (hQ : 0 < Q) {ε : ℝ} {ζ : ℂ}
    (h : 0 < sliceValue P Q ε ζ) : DifferentiableAt ℝ (sliceRadius P Q ε) ζ := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hC : 0 < Q + P * (1 + ε ^ 2) := by positivity
  have h1 : DifferentiableAt ℝ (fun ζ => (Q + P * (1 + ε ^ 2)) / sliceValue P Q ε ζ) ζ :=
    ((differentiable_sliceValue P Q ε ζ).inv h.ne').const_mul _
  exact h1.sqrt (div_pos hC h).ne'

/-- The squared length is a smooth function outside the ball. -/
theorem differentiableAt_sliceNorm {P Q : ℕ} (hQ : 0 < Q) {ε : ℝ} {ζ : ℂ}
    (h : 0 < sliceValue P Q ε ζ) (h' : ε ^ 2 < sliceNorm P Q ε ζ) :
    DifferentiableAt ℝ (sliceNorm P Q ε) ζ := by
  have h0 : √(1 + ε ^ 2) + conj ζ ≠ 0 := by
    intro h0
    rw [sliceNorm, h0, norm_zero, mul_zero, zero_pow two_ne_zero, mul_zero] at h'
    exact h'.not_ge (sq_nonneg ε)
  have h1 : DifferentiableAt ℝ (fun ζ : ℂ => ζ) ζ := differentiableAt_id
  exact ((h1.norm_sq ℂ).const_add 1).mul (((differentiableAt_sliceRadius hQ h).mul
    ((h1.star.const_add _).norm ℂ h0)).pow 2)

/-- The point of the slice depends smoothly on `ζ`. -/
theorem differentiableAt_slicePoint {P Q : ℕ} (hQ : 0 < Q) {ε : ℝ} {ζ : ℂ}
    (h : 0 < sliceValue P Q ε ζ) (h' : ε ^ 2 < sliceNorm P Q ε ζ) :
    DifferentiableAt ℝ (slicePoint P Q ε) ζ := by
  have h1 : DifferentiableAt ℝ (fun ζ : ℂ => ζ) ζ := differentiableAt_id
  have hN0 : 0 < sliceNorm P Q ε ζ := (sq_nonneg ε).trans_lt h'
  have h2 : DifferentiableAt ℝ (fun s => 1 - ε ^ 2 / sliceNorm P Q ε s) ζ :=
    (((differentiableAt_sliceNorm hQ h h').inv hN0.ne').const_mul _).const_sub 1
  have hτ : DifferentiableAt ℝ (fun s => (√(1 - ε ^ 2 / sliceNorm P Q ε s) : ℂ)) ζ :=
    ofRealCLM.differentiableAt.comp ζ (h2.sqrt (sub_pos.2 ((div_lt_one hN0).2 h')).ne')
  have hr : DifferentiableAt ℝ (fun s => (sliceRadius P Q ε s : ℂ)) ζ :=
    ofRealCLM.differentiableAt.comp ζ (differentiableAt_sliceRadius hQ h)
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact hr.mul ((h1.star.const_mul (√(1 + ε ^ 2) : ℂ)).const_sub 1)
  · exact (hr.mul (h1.star.const_add _)).mul hτ
  · exact h1

/-- The parameters of the slice form an open set. -/
theorem eventually_slice {P Q : ℕ} (hQ : 0 < Q) {ε : ℝ} {ζ : ℂ}
    (h : 0 < sliceValue P Q ε ζ) (h' : ε ^ 2 < sliceNorm P Q ε ζ) :
    ∀ᶠ s in nhds ζ, 0 < sliceValue P Q ε s ∧ ε ^ 2 < sliceNorm P Q ε s :=
  ((differentiable_sliceValue P Q ε).continuous.continuousAt.eventually_const_lt h).and
    ((differentiableAt_sliceNorm hQ h h').continuousAt.eventually_const_lt h')

/-- The coordinates of a point whose base point is a positive multiple of the point `(1, √(1 + ε²))`
of the knot. -/
theorem eq_of_base {ε R : ℝ} {p : Fin 3 → ℂ} (hA : baseFst ε p = R)
    (hB : baseSnd ε p = R * √(1 + ε ^ 2)) :
    p 0 = (R / (1 + normSq (p 2)) : ℝ) * (1 - √(1 + ε ^ 2) * conj (p 2)) ∧
      stretch ε p * p 1 = (R / (1 + normSq (p 2)) : ℝ) * (√(1 + ε ^ 2) + conj (p 2)) := by
  have hn : 1 + normSq (p 2) ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg _)).ne'
  have hrn : ((R / (1 + normSq (p 2)) : ℝ) : ℂ) * (1 + p 2 * conj (p 2)) = R := by
    rw [mul_conj, ← ofReal_one, ← ofReal_add, ← ofReal_mul, div_mul_cancel₀ _ hn]
  have hn' : 1 + p 2 * conj (p 2) ≠ 0 := by
    rw [mul_conj, ← ofReal_one, ← ofReal_add]
    exact ofReal_ne_zero.2 hn
  generalize R / (1 + normSq (p 2)) = r at *
  have h1 := congrArg conj hB
  simp only [baseSnd, map_sub, map_mul, conj_conj, conj_ofReal] at h1
  rw [baseFst, map_mul, map_mul, conj_ofReal] at hA
  have hx : p 0 = r * (1 - √(1 + ε ^ 2) * conj (p 2)) := by
    refine mul_right_cancel₀ hn' ?_
    linear_combination hA - conj (p 2) * h1 - (1 - √(1 + ε ^ 2) * conj (p 2)) * hrn
  refine ⟨hx, ?_⟩
  have h2 := congrArg conj hx
  simp only [map_sub, map_mul, map_one, conj_conj, conj_ofReal] at h2
  rw [baseSnd, map_mul] at hB
  linear_combination hB + conj (p 2) * h2 - √(1 + ε ^ 2) * hrn

/-- The radial factor is positive. -/
theorem stretch_pos (ε : ℝ) {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) : 0 < stretch ε p := by
  have h : 0 < ‖p 1‖ ^ 2 := by positivity
  rw [stretch]
  positivity

/-- Every point of the brane over the point `(1, √(1 + ε²))` of the knot is a point of the slice. -/
theorem eq_slicePoint {P Q : ℕ} (hQ : 0 < Q) {ε R : ℝ} {p : Fin 3 → ℂ} (hp : p ∈ brane P Q ε)
    (hR : 0 < R) (hA : baseFst ε p = R) (hB : baseSnd ε p = R * √(1 + ε ^ 2)) :
    0 < sliceValue P Q ε (p 2) ∧ ε ^ 2 < sliceNorm P Q ε (p 2) ∧ p = slicePoint P Q ε (p 2) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hC : 0 < Q + P * (1 + ε ^ 2) := by positivity
  obtain ⟨hx, hy⟩ := eq_of_base hA hB
  have hr0 : 0 < R / (1 + normSq (p 2)) :=
    div_pos hR (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg _))
  generalize R / (1 + normSq (p 2)) = r at *
  have hval : r ^ 2 * sliceValue P Q ε (p 2) = Q + P * (1 + ε ^ 2) := by
    obtain ⟨-, -, -, -, -, -, h⟩ := mem_brane_iff.1 hp
    rw [← h, ← mul_assoc, hy, hx, sliceValue]
    simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    ring
  have hpos : 0 < sliceValue P Q ε (p 2) := pos_of_mul_pos_right (hval ▸ hC) (sq_nonneg r)
  have hrad : sliceRadius P Q ε (p 2) = r := by
    rw [sliceRadius, ← hval, mul_div_cancel_right₀ _ hpos.ne', Real.sqrt_sq hr0.le]
  have hN : sliceNorm P Q ε (p 2) = stretch ε p ^ 2 * (‖p 1‖ ^ 2 * (1 + ‖p 2‖ ^ 2)) := by
    have h1 := congrArg norm hy
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hr0] at h1
    rw [sliceNorm, hrad, ← h1, mul_pow, sq_abs]
    ring
  have hy0 : 0 < ‖p 1‖ ^ 2 * (1 + ‖p 2‖ ^ 2) := by
    have := hp.1
    positivity
  have hN' : sliceNorm P Q ε (p 2) = ‖p 1‖ ^ 2 * (1 + ‖p 2‖ ^ 2) + ε ^ 2 := by
    rw [hN, stretch_sq ε hp.1, add_mul, one_mul, div_mul_cancel₀ _ hy0.ne']
  have hs := stretch_pos ε hp.1
  refine ⟨hpos, by rw [hN']; linarith, ?_⟩
  ext i
  fin_cases i
  · change p 0 = sliceRadius P Q ε (p 2) * (1 - √(1 + ε ^ 2) * conj (p 2))
    rw [hrad, hx]
  · have h2 : 1 - ε ^ 2 / sliceNorm P Q ε (p 2) = (stretch ε p)⁻¹ ^ 2 := by
      rw [hN', one_sub_div (by positivity), add_sub_cancel_right, ← hN', hN, inv_pow,
        div_mul_cancel_right₀ hy0.ne']
    change p 1 = sliceRadius P Q ε (p 2) * (√(1 + ε ^ 2) + conj (p 2)) *
      √(1 - ε ^ 2 / sliceNorm P Q ε (p 2))
    rw [h2, Real.sqrt_sq (inv_pos.2 hs).le, hrad, ← hy, mul_right_comm, ofReal_inv,
      mul_inv_cancel₀ (ofReal_ne_zero.2 hs.ne'), one_mul]
  · rfl

/-- The base points of the slice are positive multiples of the point `(1, √(1 + ε²))`. -/
theorem baseFst_slicePoint {P Q : ℕ} {ε : ℝ} {ζ : ℂ} (h' : ε ^ 2 < sliceNorm P Q ε ζ) :
    baseFst ε (slicePoint P Q ε ζ) = (sliceRadius P Q ε ζ * (1 + ‖ζ‖ ^ 2) : ℝ) := by
  have hN0 : 0 < sliceNorm P Q ε ζ := (sq_nonneg ε).trans_lt h'
  have hτ : 0 < 1 - ε ^ 2 / sliceNorm P Q ε ζ := sub_pos.2 ((div_lt_one hN0).2 h')
  set p := slicePoint P Q ε ζ with hp
  have h2 : ‖p 1‖ ^ 2 + ‖p 1 * p 2‖ ^ 2 = sliceNorm P Q ε ζ - ε ^ 2 := by
    have h3 : ‖p 1‖ ^ 2 = (sliceRadius P Q ε ζ * ‖√(1 + ε ^ 2) + conj ζ‖) ^ 2 *
        (1 - ε ^ 2 / sliceNorm P Q ε ζ) := by
      simp [hp, slicePoint, mul_pow, Real.sq_sqrt hτ.le]
    rw [norm_mul, mul_pow, ← mul_one_add, h3, show p 2 = ζ from rfl]
    field_simp
    rw [sliceNorm]
    ring
  have hs : stretch ε p = (√(1 - ε ^ 2 / sliceNorm P Q ε ζ))⁻¹ := by
    rw [stretch, h2, sub_add_cancel, ← Real.sqrt_inv, ← Real.sqrt_div hN0.le]
    congr 1
    field_simp
  have hs' : (stretch ε p : ℂ) * p 1 = sliceRadius P Q ε ζ * (√(1 + ε ^ 2) + conj ζ) := by
    have : (√(1 - ε ^ 2 / sliceNorm P Q ε ζ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hτ).ne'
    rw [hs, ofReal_inv, inv_mul_eq_iff_eq_mul₀ this, mul_comm]
    rfl
  have h := mul_conj ζ
  rw [normSq_eq_norm_sq] at h
  rw [baseFst, ← mul_assoc, hs']
  push_cast at h ⊢
  simp [hp, slicePoint]
  linear_combination sliceRadius P Q ε ζ * h

end Supplements.TorusKnotBrane

end
