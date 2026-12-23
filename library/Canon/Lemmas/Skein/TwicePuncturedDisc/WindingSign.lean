/-
The winding characters of the skein algebra of the twice-punctured disc.
-/
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.TwicePuncturedDisc
import Canon.Skein.TwicePuncturedDisc.Orientation

/-!
# The winding characters of the skein algebra of the twice-punctured disc

For a parameter `A` with `A + A⁻¹ = 1`, the skein algebra of a surface has a character for every
continuous complex function without zeros on the surface (`Skein.SkeinAlgebra.sqrtSignChar`): the
class of a framed link is sent to `(-1) ^ k`, where `k` is the number of components along which
the function has no continuous square root.  On the interior of the twice-punctured disc the
functions `(x, y) ↦ (x - a) + y i` for `a = ±2`, the complex coordinates centred at the two
holes, give two characters which count modulo `2` how often the components of a link wind around
each hole.  They tell the loops around the two holes and the loop around both apart.  The file
contains lemmas only.

## Main definitions and results

* `Skein.TwicePuncturedDisc.holeCoord a`: the complex coordinate centred at `(a, 0)`.
* `Skein.TwicePuncturedDisc.windingChar R A ha hA`: the winding character around the hole of
  centre `(a, 0)`.
* `Skein.TwicePuncturedDisc.windingChar_mk_of_circle`: its value on a framed knot whose band
  lies over a round circle with centre on the horizontal axis: `-1` when the circle encloses the
  centre of the hole and `1` when it does not.
-/

open Set Real TopologicalSpace SqrtSection
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The complex coordinate of the interior of the twice-punctured disc centred at the point
`(a, 0)` of the horizontal axis: the point `(x, y)` is sent to `(x - a) + y i`. -/
def holeCoord (a : ℝ) (p : Opens.interior twicePuncturedDisc) : ℂ :=
  ⟨(p : EuclideanSpace ℝ (Fin 2)) 0 - a, (p : EuclideanSpace ℝ (Fin 2)) 1⟩

/-- The coordinate centred at `(a, 0)` is continuous. -/
theorem continuous_holeCoord (a : ℝ) : Continuous (holeCoord a) := by
  have h0 : Continuous fun p : Opens.interior twicePuncturedDisc =>
      (p : EuclideanSpace ℝ (Fin 2)) 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  have h1 : Continuous fun p : Opens.interior twicePuncturedDisc =>
      (p : EuclideanSpace ℝ (Fin 2)) 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  have h : holeCoord a = fun p : Opens.interior twicePuncturedDisc =>
      (((p : EuclideanSpace ℝ (Fin 2)) 0 - a : ℝ) : ℂ) +
        (((p : EuclideanSpace ℝ (Fin 2)) 1 : ℝ) : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [holeCoord]
  rw [h]
  exact (Complex.continuous_ofReal.comp (h0.sub continuous_const)).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

/-- The coordinates centred at the centres `(2, 0)` and `(-2, 0)` of the two holes have no zero
in the interior of the twice-punctured disc. -/
theorem holeCoord_ne_zero {a : ℝ} (ha : a = 2 ∨ a = -2)
    (p : Opens.interior twicePuncturedDisc) : holeCoord a p ≠ 0 := by
  intro h
  have h0 : (p : EuclideanSpace ℝ (Fin 2)) 0 = a := by
    have := congrArg Complex.re h
    simp only [holeCoord, Complex.zero_re] at this
    linarith
  have h1 : (p : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
    have := congrArg Complex.im h
    simpa only [holeCoord, Complex.zero_im] using this
  have hp : (p : EuclideanSpace ℝ (Fin 2)) = !₂[a, 0] := by
    rw [← euclidean_two_eta (p : EuclideanSpace ℝ (Fin 2)), h0, h1]
  have hmem : (p : EuclideanSpace ℝ (Fin 2)) ∈ twicePuncturedDisc := interior_subset p.2
  rcases ha with rfl | rfl
  · have := hmem.2.2
    rw [hp, dist_self] at this
    norm_num at this
  · have := hmem.2.1
    rw [hp, dist_self] at this
    norm_num at this

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The winding character around a hole.**  For `A + A⁻¹ = 1` and `a = ±2`, the homomorphism of
algebras from the skein algebra of the twice-punctured disc to the ring of coefficients which
sends the class of a framed link to `(-1) ^ k`, where `k` is the number of components of the link
along which the coordinate centred at `(a, 0)` has no continuous square root: the components
that wind an odd number of times around the hole of centre `(a, 0)`. -/
def windingChar {a : ℝ} (ha : a = 2 ∨ a = -2) (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    SkeinAlgebra orientation R A →ₐ[R] R :=
  SkeinAlgebra.sqrtSignChar orientation R A (holeCoord a) (continuous_holeCoord a)
    (holeCoord_ne_zero ha) hA

/-- The winding character of the class of a framed link is its sign for the coordinate centred
at the hole. -/
theorem windingChar_mk {a : ℝ} (ha : a = 2 ∨ a = -2) (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)) :
    windingChar R A ha hA (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      ((L.sqrtSign (fun p => holeCoord a p.1) : ℤ) : R) :=
  SkeinAlgebra.sqrtSignChar_mk orientation R A (holeCoord a) (continuous_holeCoord a)
    (holeCoord_ne_zero ha) hA L

/-- Along a band over the round circle of centre `(c, 0)` and radius `ρ`, the coordinate centred
at `(a, 0)` is `(c - a) + ρ e ^ (2πti)`. -/
theorem holeCoord_of_circle {a c ρ : ℝ} {b : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ}
    (hfst : ∀ t s, ((b (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[c + ρ * cos (2 * π * t), ρ * sin (2 * π * t)]) (t s : ℝ) :
    holeCoord a (b (t, s)).1 =
      ((c - a : ℝ) : ℂ) + (ρ : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp only [holeCoord, hfst, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    simp
    ring
  · simp only [holeCoord, hfst, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, zero_mul, add_zero, zero_add, Complex.exp_ofReal_mul_I_im]
    simp

/-- A complex number `1 + r e ^ (θ i)` with `|r| < 1` lies in the slit plane. -/
theorem one_add_mul_exp_mem_slitPlane {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    1 + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h : (1 + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = 1 + r * cos θ := by
    simp [Complex.exp_ofReal_mul_I_re]
  rw [h]
  have h3 : |r * cos θ| < 1 := by
    rw [abs_mul]
    calc |r| * |cos θ| ≤ |r| * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one θ) (abs_nonneg r)
      _ < 1 := by rwa [mul_one]
  linarith [(abs_lt.1 h3).1]

/-- Along a band over a round circle which encloses the point `(a, 0)`, the coordinate centred at
this point has no continuous square root: the square root `√ρ e ^ (πti) √(1 + …)` along the
parametrisation changes sign after one turn. -/
theorem not_hasSqrtOn_band_of_circle {a c ρ : ℝ} (ha : a = 2 ∨ a = -2) (hρ : 0 < ρ)
    {b : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => b)
    (hfst : ∀ t s, ((b (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[c + ρ * cos (2 * π * t), ρ * sin (2 * π * t)]) (hd : |c - a| < ρ) :
    ¬ HasSqrtOn (fun p : Opens.interior twicePuncturedDisc × ℝ => holeCoord a p.1)
      (band (fun _ : Fin 1 => b) 0) := by
  have hr : |-((c - a) / ρ)| < 1 := by
    rw [abs_neg, abs_div, abs_of_pos hρ, div_lt_one hρ]
    exact hd
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  -- the factor of the coordinate that does not wind
  set w : ℝ → ℂ := fun t =>
    1 + ((-((c - a) / ρ) : ℝ) : ℂ) * Complex.exp (((π + -(2 * π * t) : ℝ) : ℂ) * Complex.I) with hw
  have hwmem : ∀ t, w t ∈ Complex.slitPlane := fun t => one_add_mul_exp_mem_slitPlane hr _
  have hwne : ∀ t, w t ≠ 0 := fun t => Complex.slitPlane_ne_zero (hwmem t)
  have hwc : Continuous w := by
    simp only [hw]
    fun_prop
  set S : ℝ × ℝ → ℂ := fun p =>
    ((Real.sqrt ρ : ℝ) : ℂ) * Complex.exp (((π * p.1 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (Complex.log (w p.1) / 2) with hS
  have hSc : Continuous S := by
    have h1 : Continuous fun p : ℝ × ℝ => Complex.log (w p.1) :=
      (hwc.comp continuous_fst).clog fun p => hwmem p.1
    simp only [hS]
    fun_prop
  have hS2 : ∀ p, S p ^ 2 = holeCoord a ((fun _ : Fin 1 => b) 0 p).1 := by
    rintro ⟨t, s⟩
    rw [holeCoord_of_circle hfst]
    simp only [hS, mul_pow]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hρ.le, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (Complex.log (w t) / 2) = Complex.log (w t) by push_cast; ring,
      Complex.exp_log (hwne t)]
    simp only [hw]
    have e1 : Complex.exp (((π + -(2 * π * t) : ℝ) : ℂ) * Complex.I) =
        -(Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring_nf
    have e2 : ((2 : ℕ) : ℂ) * (((π * t : ℝ) : ℂ) * Complex.I) =
        ((2 * π * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e1, e2]
    have hE : Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    field_simp
    ring
  rw [hb.hasSqrtOn_band_iff (fun x => holeCoord_ne_zero ha x.1) 0 hSc hS2]
  intro h
  simp only [hS, hw] at h
  have e1 : (((π * 1 : ℝ) : ℂ) * Complex.I) = (π : ℂ) * Complex.I := by push_cast; ring
  have e0 : (((π * 0 : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
  have e3 : Complex.exp (((π + -(2 * π * 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((π + -(2 * π * 0) : ℝ) : ℂ) * Complex.I) := by
    have : (((π + -(2 * π * 1) : ℝ) : ℂ) * Complex.I) =
        (((π + -(2 * π * 0) : ℝ) : ℂ) * Complex.I) - 2 * π * Complex.I := by push_cast; ring
    rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [e1, e0, e3, Complex.exp_pi_mul_I, Complex.exp_zero] at h
  have hne : ((Real.sqrt ρ : ℝ) : ℂ) * Complex.exp (Complex.log (1 + ((-((c - a) / ρ) : ℝ) : ℂ) *
      Complex.exp (((π + -(2 * π * 0) : ℝ) : ℂ) * Complex.I)) / 2) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hρ)) (Complex.exp_ne_zero _)
  apply hne
  linear_combination (-1 / 2 : ℂ) * h

/-- Along a band over a round circle which does not enclose the point `(a, 0)`, the coordinate
centred at this point has a continuous square root. -/
theorem hasSqrtOn_band_of_circle {a c ρ : ℝ} (ha : a = 2 ∨ a = -2) (hρ : 0 < ρ)
    {b : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => b)
    (hfst : ∀ t s, ((b (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[c + ρ * cos (2 * π * t), ρ * sin (2 * π * t)]) (hd : ρ < |c - a|) :
    HasSqrtOn (fun p : Opens.interior twicePuncturedDisc × ℝ => holeCoord a p.1)
      (band (fun _ : Fin 1 => b) 0) := by
  have hd0 : c - a ≠ 0 := fun h => by
    rw [h, abs_zero] at hd
    exact absurd hd (not_lt.2 hρ.le)
  have hr : |ρ / (c - a)| < 1 := by
    rw [abs_div, abs_of_pos hρ, div_lt_one (abs_pos.2 hd0)]
    exact hd
  have hdc : ((c - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd0
  set w : ℝ → ℂ := fun t =>
    1 + ((ρ / (c - a) : ℝ) : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) with hw
  have hwmem : ∀ t, w t ∈ Complex.slitPlane := fun t => one_add_mul_exp_mem_slitPlane hr _
  have hwne : ∀ t, w t ≠ 0 := fun t => Complex.slitPlane_ne_zero (hwmem t)
  have hwc : Continuous w := by
    simp only [hw]
    fun_prop
  set S : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (Complex.log ((c - a : ℝ) : ℂ) / 2) * Complex.exp (Complex.log (w p.1) / 2)
    with hS
  have hSc : Continuous S := by
    have h1 : Continuous fun p : ℝ × ℝ => Complex.log (w p.1) :=
      (hwc.comp continuous_fst).clog fun p => hwmem p.1
    simp only [hS]
    fun_prop
  have hS2 : ∀ p, S p ^ 2 = holeCoord a ((fun _ : Fin 1 => b) 0 p).1 := by
    rintro ⟨t, s⟩
    rw [holeCoord_of_circle hfst]
    simp only [hS, mul_pow]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (Complex.log (w t) / 2) = Complex.log (w t) by push_cast; ring,
      show ((2 : ℕ) : ℂ) * (Complex.log ((c - a : ℝ) : ℂ) / 2) = Complex.log ((c - a : ℝ) : ℂ) by
        push_cast; ring,
      Complex.exp_log (hwne t), Complex.exp_log hdc]
    simp only [hw]
    push_cast at hdc ⊢
    field_simp
  rw [hb.hasSqrtOn_band_iff (fun x => holeCoord_ne_zero ha x.1) 0 hSc hS2]
  simp only [hS, hw]
  have e : Complex.exp (((2 * π * 1 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * 0 : ℝ) : ℂ) * Complex.I) := by
    have h1 : (((2 * π * 1 : ℝ) : ℂ) * Complex.I) = 2 * π * Complex.I := by push_cast; ring
    have h0 : (((2 * π * 0 : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
    rw [h1, h0, Complex.exp_two_pi_mul_I, Complex.exp_zero]
  rw [e]

/-- **The winding character of a round loop.**  Let a framed knot of the thickened
twice-punctured disc be swept out by a band which lies over the round circle of centre `(c, 0)`
and radius `ρ`, run through once.  The winding character around the hole of centre `(a, 0)` takes
the value `-1` on its class when the circle encloses the point `(a, 0)`, and the value `1` when
this point lies outside the circle. -/
theorem windingChar_mk_of_circle {a : ℝ} (ha : a = 2 ∨ a = -2)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) {c ρ : ℝ} (hρ : 0 < ρ)
    {b : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => b)
    (hfst : ∀ t s, ((b (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[c + ρ * cos (2 * π * t), ρ * sin (2 * π * t)])
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ))
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet fun _ : Fin 1 => b) :
    (|c - a| < ρ →
        windingChar R A ha hA (SkeinModule.mk (thickenedOrientation orientation) R A L) = -1) ∧
      (ρ < |c - a| →
        windingChar R A ha hA (SkeinModule.mk (thickenedOrientation orientation) R A L) = 1) := by
  have hval : windingChar R A ha hA (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      ((pieceSign (fun p : Opens.interior twicePuncturedDisc × ℝ => holeCoord a p.1)
        (band (fun _ : Fin 1 => b) 0) : ℤ) : R) := by
    rw [windingChar_mk, L.sqrtSign_eq_prod_band hb hL, Fin.prod_univ_one]
  rw [hval]
  constructor
  · intro hd
    rw [pieceSign_of_not_hasSqrtOn (not_hasSqrtOn_band_of_circle ha hρ hb hfst hd)]
    simp
  · intro hd
    rw [pieceSign_of_hasSqrtOn (hasSqrtOn_band_of_circle ha hρ hb hfst hd)]
    simp

end Skein.TwicePuncturedDisc
