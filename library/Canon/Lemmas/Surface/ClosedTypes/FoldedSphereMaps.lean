/-
Coordinates on the two halves of a polygon with paired sides.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The two halves of the polygon of a sphere with crosscaps

The `2 k`-gon with the word `a₁ a₁ ⋯ a_k a_k` lies over the digon by `ζ ↦ ζ ^ k`.  After the
homeomorphism `Surface.FoldedSphere.shift` of the disc, which fixes the boundary, the two halves
`0 ≤ re u` and `re u ≤ 0` of the digon go by `Surface.FoldedSphere.halfCoord` onto the two halves
of the plane without the open disc of radius one about `-3/2`, the points `±1` to infinity, and
`Surface.FoldedSphere.planePart` is the lift of this map which is the identity on arguments.

* `Surface.FoldedSphere.planePart_pow`, `Surface.FoldedSphere.planePart_inj`,
  `Surface.FoldedSphere.exists_planePart_eq`: it is a bijection over each half.
* `Surface.FoldedSphere.planePart_eq_rho`: on the cut it runs on the circle of one hole.
* `Surface.FoldedSphere.planePart_next`: it takes one value on the two sides of a letter.
-/

open Set Real

noncomputable section

namespace Surface

namespace FoldedSphere

/-! ### Roots -/

/-- The principal root of order `k`. -/
def root (k : ℕ) (a : ℂ) : ℂ := a ^ (k : ℂ)⁻¹

/-- The `k`-th power of a root. -/
theorem root_pow {k : ℕ} (hk : 0 < k) (a : ℂ) : root k a ^ k = a :=
  Complex.cpow_nat_inv_pow a hk.ne'

/-- A root of a number other than zero is not zero. -/
theorem root_ne_zero {k : ℕ} (hk : 0 < k) {a : ℂ} (ha : a ≠ 0) : root k a ≠ 0 := fun h =>
  ha (by rw [← root_pow hk a, h, zero_pow hk.ne'])

/-- Roots of numbers of the right half plane multiply. -/
theorem root_mul_root_div (k : ℕ) {a b : ℂ} (ha : 0 < a.re) (hb : 0 ≤ b.re) (hb0 : b ≠ 0) :
    root k b * root k (a / b) = root k a := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have harg : |a.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
  have hbarg : |b.arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 hb
  rw [abs_lt] at harg
  rw [abs_le] at hbarg
  have hpi : b.arg ≠ π := by linarith [pi_pos, hbarg.2]
  have hlog : Complex.log (a / b) = Complex.log a - Complex.log b := by
    rw [div_eq_mul_inv, (Complex.log_mul_eq_add_log_iff ha0 (inv_ne_zero hb0)).2 ?_,
      Complex.log_inv b hpi, sub_eq_add_neg]
    rw [Complex.arg_inv, if_neg hpi, mem_Ioc]
    constructor <;> linarith [pi_pos, harg.1, harg.2, hbarg.1, hbarg.2]
  rw [root, root, root, Complex.cpow_def_of_ne_zero hb0,
    Complex.cpow_def_of_ne_zero (div_ne_zero ha0 hb0), Complex.cpow_def_of_ne_zero ha0,
    ← Complex.exp_add, hlog]
  ring_nf

/-- Passing from `-g` to `g` across the upper half plane turns the root by `π / k`. -/
theorem exp_mul_root_neg (k : ℕ) {g : ℂ} (hg : 0 < g.im) :
    Complex.exp (π / k * Complex.I) * root k (-g) = root k g := by
  have h0 : g ≠ 0 := fun h => by simp [h] at hg
  have hlog : Complex.log (-g) = Complex.log g - π * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hg]
  rw [root, root, Complex.cpow_def_of_ne_zero (neg_ne_zero.2 h0),
    Complex.cpow_def_of_ne_zero h0, ← Complex.exp_add, hlog]
  ring_nf

/-- The `k`-th roots of `-1`. -/
def rho (k : ℕ) (j : Fin k) : ℂ := Complex.exp (π * (2 * (j : ℕ) + 1) / k * Complex.I)

/-- They are roots of `-1`. -/
theorem rho_pow {k : ℕ} (j : Fin k) : rho k j ^ k = -1 := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  rw [rho, ← Complex.exp_nat_mul, show (k : ℂ) * (π * (2 * (j : ℕ) + 1) / k * Complex.I) =
    (j : ℕ) * (2 * π * Complex.I) + π * Complex.I by field_simp, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]

/-- They are different. -/
theorem rho_injective (k : ℕ) : Function.Injective (rho k) := by
  intro i j h
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 i.pos
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re, mul_one, mul_zero,
    add_zero, Complex.intCast_re, Complex.intCast_im, zero_mul] at him
  norm_num [Complex.div_natCast_re, Complex.div_natCast_im] at him
  field_simp at him
  have h1 : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) + n * k := by
    exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (j : ℕ) + (n : ℝ) * k)
  have hi : ((i : ℕ) : ℤ) < k := by exact_mod_cast i.isLt
  have hj : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.isLt
  refine Fin.ext (Int.ofNat.inj ?_)
  rcases lt_trichotomy n 0 with hn' | rfl | hn'
  · nlinarith
  · simpa using h1
  · nlinarith

/-- Every root of `-1` is one of them. -/
theorem exists_rho_eq {k : ℕ} (hk : 0 < k) {w : ℂ} (hw : w ^ k = -1) : ∃ j, w = rho k j := by
  have : NeZero k := ⟨hk.ne'⟩
  have h0 : rho k ⟨0, hk⟩ ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨i, hi, h⟩ := (Complex.isPrimitiveRoot_exp k hk.ne').eq_pow_of_pow_eq_one
    (ξ := w / rho k ⟨0, hk⟩) (by rw [div_pow, hw, rho_pow, div_self (by norm_num)])
  refine ⟨⟨i, hi⟩, ?_⟩
  rw [← (eq_div_iff h0).1 h, ← Complex.exp_nat_mul, rho, rho, ← Complex.exp_add]
  congr 1
  simp only [Nat.cast_zero]
  field_simp
  ring

/-! ### Shifting the centre of the disc -/

/-- The map of the disc which fixes the boundary and takes the centre to `5/13`. -/
def shift (η : ℂ) : ℂ := η + ((5 / 13 * (1 - ‖η‖) : ℝ) : ℂ)

/-- The shift is continuous. -/
theorem continuous_shift : Continuous shift := by
  unfold shift
  fun_prop

/-- The shift keeps imaginary parts. -/
theorem shift_im (η : ℂ) : (shift η).im = η.im := by simp [shift]

/-- The shift in real parts. -/
theorem shift_re (η : ℂ) : (shift η).re = η.re + 5 / 13 * (1 - ‖η‖) := by simp [shift]

/-- The shift fixes the boundary. -/
theorem shift_of_norm_eq_one {η : ℂ} (h : ‖η‖ = 1) : shift η = η := by simp [shift, h]

/-- The shift maps the disc to itself. -/
theorem norm_shift_le {η : ℂ} (h : ‖η‖ ≤ 1) : ‖shift η‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- The shift is injective. -/
theorem shift_injective : Function.Injective shift := by
  intro a b h
  have him : a.im = b.im := by rw [← shift_im a, h, shift_im]
  have hre := congrArg Complex.re h
  rw [shift_re, shift_re] at hre
  refine Complex.ext ?_ him
  have h1 := abs_norm_sub_norm_le a b
  have h2 : ‖a - b‖ = |a.re - b.re| := by
    have : a - b = ((a.re - b.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  rw [h2] at h1
  have h3 : a.re - b.re = 5 / 13 * (‖a‖ - ‖b‖) := by linarith
  rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 13)] at h1
  have h4 : |‖a‖ - ‖b‖| = 0 := by linarith [abs_nonneg (‖a‖ - ‖b‖)]
  rw [abs_eq_zero.1 h4, mul_zero] at h3
  linarith

/-- The shift is onto the disc. -/
theorem exists_shift_eq {u : ℂ} (h : ‖u‖ ≤ 1) : ∃ η, ‖η‖ ≤ 1 ∧ shift η = u := by
  obtain ⟨t, ht, he⟩ : (0 : ℝ) ∈ (fun t : ℝ => t - (1 - ‖u - ((5 / 13 * t : ℝ) : ℂ)‖)) '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one (by fun_prop) ⟨by simp; linarith, by simp⟩
  refine ⟨u - ((5 / 13 * t : ℝ) : ℂ), by linarith [ht.1], ?_⟩
  rw [shift, show (1 : ℝ) - ‖u - ((5 / 13 * t : ℝ) : ℂ)‖ = t by linarith, sub_add_cancel]

/-! ### The coordinate of a half -/

/-- The coordinate of the half `0 ≤ σ re u` of the disc. -/
def halfCoord (σ : ℝ) (u : ℂ) : ℂ :=
  ((σ / (1 - σ * u.re) : ℝ) : ℂ) * ⟨√(1 - u.re ^ 2 - u.im ^ 2), u.im⟩ - 3 / 2

/-- The real part of the coordinate. -/
theorem halfCoord_re (σ : ℝ) (u : ℂ) :
    (halfCoord σ u).re = σ / (1 - σ * u.re) * √(1 - u.re ^ 2 - u.im ^ 2) - 3 / 2 := by
  rw [halfCoord, Complex.sub_re, Complex.re_ofReal_mul]
  norm_num

/-- The imaginary part of the coordinate. -/
theorem halfCoord_im (σ : ℝ) (u : ℂ) : (halfCoord σ u).im = σ / (1 - σ * u.re) * u.im := by
  rw [halfCoord, Complex.sub_im, Complex.im_ofReal_mul]
  norm_num

/-- A point of the half of the disc and its sign. -/
structure IsHalfPoint (σ : ℝ) (u : ℂ) : Prop where
  sq_eq : σ ^ 2 = 1
  norm_le : ‖u‖ ≤ 1
  nonneg : 0 ≤ σ * u.re

namespace IsHalfPoint

variable {σ : ℝ} {u u' : ℂ}

/-- The squares of the coordinates of a point of the disc. -/
theorem sq_add_sq_le (h : IsHalfPoint σ u) : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
  have h1 : Complex.normSq u ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [h.norm_le, norm_nonneg u]
  rw [Complex.normSq_apply] at h1
  linarith

/-- The first coordinate is at most one. -/
theorem mul_re_le (h : IsHalfPoint σ u) : σ * u.re ≤ 1 := by
  have h2 : (σ * u.re) ^ 2 ≤ 1 := by
    rw [mul_pow, h.sq_eq, one_mul]
    nlinarith [h.sq_add_sq_le]
  nlinarith [h2, h.nonneg]

/-- The coordinate lies on the side of its sign. -/
theorem sign_re (h : IsHalfPoint σ u) : 0 ≤ σ * ((halfCoord σ u).re + 3 / 2) := by
  rw [halfCoord_re, sub_add_cancel, ← mul_assoc, ← mul_div_assoc, ← sq, h.sq_eq]
  exact mul_nonneg (div_nonneg zero_le_one (by linarith [h.mul_re_le])) (Real.sqrt_nonneg _)

/-- The distance of the coordinate from `-3/2`. -/
theorem normSq_add (h : IsHalfPoint σ u) (hne : σ * u.re ≠ 1) :
    Complex.normSq (halfCoord σ u + 3 / 2) = (1 + σ * u.re) / (1 - σ * u.re) := by
  have hs : √(1 - u.re ^ 2 - u.im ^ 2) * √(1 - u.re ^ 2 - u.im ^ 2) = 1 - u.re ^ 2 - u.im ^ 2 :=
    Real.mul_self_sqrt (by linarith [h.sq_add_sq_le])
  rw [halfCoord, sub_add_cancel, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mk, hs,
    div_mul_div_comm, ← sq σ, h.sq_eq]
  have : 1 - σ * u.re ≠ 0 := sub_ne_zero.2 hne.symm
  field_simp
  linear_combination u.re ^ 2 * h.sq_eq

/-- The coordinate stays outside the open disc about `-3/2`. -/
theorem one_le_norm (h : IsHalfPoint σ u) (hne : σ * u.re ≠ 1) :
    1 ≤ ‖halfCoord σ u + 3 / 2‖ := by
  have h1 := h.normSq_add hne
  rw [Complex.normSq_eq_norm_sq] at h1
  have h2 : (1 : ℝ) ≤ ‖halfCoord σ u + 3 / 2‖ ^ 2 := by
    rw [h1, le_div_iff₀ (by linarith [lt_of_le_of_ne h.mul_re_le hne])]
    linarith [h.nonneg]
  nlinarith [norm_nonneg (halfCoord σ u + 3 / 2)]

/-- The coordinate determines the point. -/
theorem eq_of_halfCoord_eq (h : IsHalfPoint σ u) (h' : IsHalfPoint σ u') (hne : σ * u.re ≠ 1)
    (hne' : σ * u'.re ≠ 1) (he : halfCoord σ u = halfCoord σ u') : u = u' := by
  have h1 : (1 + σ * u.re) / (1 - σ * u.re) = (1 + σ * u'.re) / (1 - σ * u'.re) := by
    rw [← h.normSq_add hne, ← h'.normSq_add hne', he]
  rw [div_eq_div_iff (sub_ne_zero.2 hne.symm) (sub_ne_zero.2 hne'.symm)] at h1
  have hx : u.re = u'.re := by linear_combination σ * h1 / 2 - (u.re - u'.re) * h.sq_eq
  have h2 := congrArg Complex.im he
  rw [halfCoord_im, halfCoord_im, ← hx] at h2
  refine Complex.ext hx (mul_left_cancel₀ (div_ne_zero ?_ (sub_ne_zero.2 hne.symm)) h2)
  exact fun h0 => by simpa [h0] using h.sq_eq

end IsHalfPoint

/-- A coordinate outside the open disc comes from the half of its sign. -/
theorem exists_halfCoord_eq {σ : ℝ} (hσ : σ ^ 2 = 1) {Q : ℂ} (h1 : 1 ≤ ‖Q + 3 / 2‖)
    (h2 : 0 ≤ σ * (Q.re + 3 / 2)) :
    ∃ u, IsHalfPoint σ u ∧ σ * u.re ≠ 1 ∧ halfCoord σ u = Q := by
  set N := Complex.normSq (Q + 3 / 2) with hN
  have hN1 : 1 ≤ N := by
    rw [hN, Complex.normSq_eq_norm_sq]
    nlinarith
  have hN' : N = (Q.re + 3 / 2) ^ 2 + Q.im ^ 2 := by
    rw [hN, Complex.normSq_apply]
    simp
    ring
  have hx : σ * (σ * ((N - 1) / (N + 1))) = (N - 1) / (N + 1) := by
    rw [← mul_assoc, ← sq, hσ, one_mul]
  have hN0 : N + 1 ≠ 0 := by linarith
  let u : ℂ := ⟨σ * ((N - 1) / (N + 1)), σ * Q.im * (2 / (N + 1))⟩
  have hsq : 1 - u.re ^ 2 - u.im ^ 2 = (2 * (σ * (Q.re + 3 / 2)) / (N + 1)) ^ 2 := by
    simp only [u]
    field_simp
    linear_combination (-(N - 1) ^ 2 - 4 * Q.im ^ 2 - 4 * (Q.re + 3 / 2) ^ 2) * hσ +
      4 * hN'
  have hu : ‖u‖ ≤ 1 := by
    have : Complex.normSq u ≤ 1 := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg (2 * (σ * (Q.re + 3 / 2)) / (N + 1))]
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg u]
  have hne : σ * u.re ≠ 1 := by
    show σ * (σ * _) ≠ 1
    rw [hx, Ne, div_eq_one_iff_eq hN0]
    linarith
  have hd : σ / (1 - (N - 1) / (N + 1)) = σ * (N + 1) / 2 := by
    rw [one_sub_div hN0, div_div_eq_mul_div]
    ring_nf
  have hnn : 0 ≤ σ * u.re := by
    show 0 ≤ σ * (σ * _)
    rw [hx]
    exact div_nonneg (by linarith) (by linarith)
  refine ⟨u, ⟨hσ, hu, hnn⟩, hne, Complex.ext ?_ ?_⟩
  · rw [halfCoord_re, hsq, Real.sqrt_sq (by positivity)]
    show σ / (1 - σ * (σ * _)) * _ - _ = _
    rw [hx, hd]
    field_simp
    linear_combination (2 * Q.re + 3) * hσ
  · rw [halfCoord_im]
    show σ / (1 - σ * (σ * _)) * _ = _
    rw [hx, hd]
    show σ * (N + 1) / 2 * (σ * Q.im * (2 / (N + 1))) = Q.im
    field_simp
    linear_combination Q.im * hσ

/-! ### The lift -/

/-- The lift of the coordinate of a half to the polygon. -/
def planePart (k : ℕ) (σ : ℝ) (ζ : ℂ) : ℂ :=
  ζ * root k (halfCoord σ (shift (ζ ^ k)) / ζ ^ k)

/-- A point of the polygon over one half, not a vertex. -/
structure IsLiftPoint (k : ℕ) (σ : ℝ) (ζ : ℂ) : Prop where
  isHalfPoint : IsHalfPoint σ (shift (ζ ^ k))
  norm_le : ‖ζ‖ ≤ 1
  ne_one : σ * (shift (ζ ^ k)).re ≠ 1

namespace IsLiftPoint

variable {k : ℕ} {σ : ℝ} {ζ : ℂ}

/-- The power of a point of the disc is in the disc. -/
theorem norm_pow_le (h : IsLiftPoint k σ ζ) : ‖ζ ^ k‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h.norm_le

/-- The coordinate vanishes only over the centre. -/
theorem halfCoord_eq_zero_iff (h : IsLiftPoint k σ ζ) :
    halfCoord σ (shift (ζ ^ k)) = 0 ↔ ζ ^ k = 0 := by
  constructor
  · intro h0
    have hN := h.isHalfPoint.normSq_add h.ne_one
    have hs := h.isHalfPoint.sign_re
    have him := congrArg Complex.im h0
    rw [h0, zero_add, eq_div_iff (sub_ne_zero.2 h.ne_one.symm)] at hN
    norm_num at hN
    rw [h0, Complex.zero_re, zero_add] at hs
    have hσ : σ = 1 := by
      rcases sq_eq_one_iff.1 h.isHalfPoint.sq_eq with rfl | rfl
      · rfl
      · norm_num at hs
    subst hσ
    rw [halfCoord_im, Complex.zero_im, mul_eq_zero] at him
    refine shift_injective (Complex.ext ?_ ?_)
    · rw [shift_re 0, norm_zero, Complex.zero_re]
      linarith
    · rw [shift_im 0, Complex.zero_im]
      exact him.resolve_left (div_ne_zero one_ne_zero (sub_ne_zero.2 h.ne_one.symm))
  · intro h0
    have hne := h.ne_one
    have hs := h.isHalfPoint.nonneg
    have hu : shift (ζ ^ k) = ((5 / 13 : ℝ) : ℂ) := by rw [h0]; simp [shift]
    rw [hu, Complex.ofReal_re] at hne hs
    obtain rfl | rfl := sq_eq_one_iff.1 h.isHalfPoint.sq_eq
    · rw [hu]
      refine Complex.ext ?_ ?_
      · rw [halfCoord_re, Complex.ofReal_re, Complex.ofReal_im,
          show (1 : ℝ) - (5 / 13) ^ 2 - 0 ^ 2 = (12 / 13) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        norm_num
      · simp [halfCoord_im]
    · norm_num at hs

/-- The quotient of the coordinate by the power stays off the negative half line. -/
theorem div_mem_slitPlane (h : IsLiftPoint k σ ζ) (h0 : ζ ^ k ≠ 0) :
    halfCoord σ (shift (ζ ^ k)) / ζ ^ k ∈ Complex.slitPlane := by
  set η := ζ ^ k with hη
  set g := halfCoord σ (shift η) / η with hgdef
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  rw [not_or, not_lt, not_not] at hc
  have hQ : halfCoord σ (shift η) = g * η := (div_mul_cancel₀ _ h0).symm
  have hre := congrArg Complex.re hQ
  have him := congrArg Complex.im hQ
  simp only [Complex.mul_re, Complex.mul_im, hc.2, zero_mul, sub_zero, add_zero] at hre him
  rw [halfCoord_im, shift_im] at him
  have hg0 : g.re ≠ 0 := fun hg => h0 (h.halfCoord_eq_zero_iff.1 (by
    rw [hQ, Complex.ext (by simpa using hg) (by simpa using hc.2) (z := g) (w := 0), zero_mul]))
  have hgneg : g.re < 0 := lt_of_le_of_ne hc.1 hg0
  have hx := shift_re η
  have hden : 0 < 1 - σ * (shift η).re := by
    linarith [lt_of_le_of_ne h.isHalfPoint.mul_re_le h.ne_one]
  obtain rfl | rfl := sq_eq_one_iff.1 h.isHalfPoint.sq_eq
  · -- on the right half
    rw [one_mul] at him hden
    have hy : η.im = 0 := by
      have h2 : (1 / (1 - (shift η).re) - g.re) * η.im = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left (by
        have : 0 < 1 / (1 - (shift η).re) := by positivity
        linarith)
    have hN := h.isHalfPoint.normSq_add h.ne_one
    have hsgn := h.isHalfPoint.sign_re
    rw [← hη] at hN hsgn
    have hQim : (halfCoord 1 (shift η)).im = 0 := by rw [halfCoord_im, shift_im, hy, mul_zero]
    have hN' : ((halfCoord 1 (shift η)).re + 3 / 2) ^ 2 * (1 - (shift η).re) =
        1 + (shift η).re := by
      have h3 := hN
      rw [one_mul, Complex.normSq_apply, eq_div_iff hden.ne'] at h3
      simp [hQim] at h3
      nlinarith [h3]
    have hn : ‖η‖ = |η.re| := by
      rw [show η = ((η.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [hy]),
        Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    have hle : |η.re| ≤ 1 := hn ▸ h.norm_pow_le
    have hre0 : η.re ≠ 0 := fun hh => h0 (Complex.ext (by simpa using hh) (by simpa using hy))
    rw [hn] at hx
    rw [hre] at hN' hsgn
    rcases lt_or_gt_of_ne hre0 with hneg | hpos
    · rw [abs_of_neg hneg] at hx
      have : 0 < g.re * η.re := mul_pos_of_neg_of_neg hgneg hneg
      nlinarith
    · rw [abs_of_pos hpos] at hx hle
      have : g.re * η.re < 0 := mul_neg_of_neg_of_pos hgneg hpos
      nlinarith
  · -- on the left half
    have hs := h.isHalfPoint.sign_re
    have hn := h.isHalfPoint.nonneg
    have h5 : η.re ≤ (shift η).re := by linarith [h.norm_pow_le]
    have : 0 ≤ g.re * η.re := mul_nonneg_of_nonpos_of_nonpos hgneg.le (by linarith)
    linarith

/-- The power of the lift is the coordinate. -/
theorem planePart_pow (h : IsLiftPoint k σ ζ) (hk : 0 < k) :
    planePart k σ ζ ^ k = halfCoord σ (shift (ζ ^ k)) := by
  rw [planePart, mul_pow, root_pow hk]
  by_cases h0 : ζ ^ k = 0
  · rw [h0, zero_mul]
    have := h.halfCoord_eq_zero_iff.2 h0
    rw [h0] at this
    exact this.symm
  · rw [mul_div_cancel₀ _ h0]

/-- The lift is injective over each half. -/
theorem planePart_inj (h : IsLiftPoint k σ ζ) (hk : 0 < k) {ζ' : ℂ} (h' : IsLiftPoint k σ ζ')
    (he : planePart k σ ζ = planePart k σ ζ') : ζ = ζ' := by
  have hQ : halfCoord σ (shift (ζ ^ k)) = halfCoord σ (shift (ζ' ^ k)) := by
    rw [← h.planePart_pow hk, he, h'.planePart_pow hk]
  have hu := shift_injective (h.isHalfPoint.eq_of_halfCoord_eq h'.isHalfPoint h.ne_one h'.ne_one hQ)
  by_cases h0 : ζ ^ k = 0
  · exact (eq_zero_of_pow_eq_zero h0).trans (eq_zero_of_pow_eq_zero (hu.symm.trans h0)).symm
  · rw [planePart, planePart, ← hu] at he
    exact mul_right_cancel₀ (root_ne_zero hk (Complex.slitPlane_ne_zero
      (h.div_mem_slitPlane h0))) he

end IsLiftPoint

/-- On a point of non-positive real power the lift is read off a root of `-1`. -/
theorem planePart_eq_rho {k : ℕ} {σ : ℝ} {ζ : ℂ} {j : Fin k} (hre : (ζ ^ k).re ≤ 0)
    (h0 : ζ ^ k ≠ 0) (hQ : (halfCoord σ (shift (ζ ^ k))).re < 0)
    (hζ : ζ = rho k j * root k (-ζ ^ k)) :
    planePart k σ ζ = rho k j * root k (-halfCoord σ (shift (ζ ^ k))) := by
  set Q := halfCoord σ (shift (ζ ^ k))
  rw [planePart, ← root_mul_root_div k (a := -Q) (b := -ζ ^ k) (by simpa using hQ)
    (by simpa using hre) (neg_ne_zero.2 h0), neg_div_neg_eq, ← mul_assoc, ← hζ]


/-- Every point outside the holes is a value of the lift. -/
theorem exists_planePart_eq {k : ℕ} (hk : 0 < k) {σ : ℝ} (hσ : σ ^ 2 = 1) {z : ℂ}
    (h1 : 1 ≤ ‖z ^ k + 3 / 2‖) (h2 : 0 ≤ σ * ((z ^ k).re + 3 / 2)) :
    ∃ ζ, IsLiftPoint k σ ζ ∧ planePart k σ ζ = z := by
  obtain ⟨u, hu, hne, hQ⟩ := exists_halfCoord_eq hσ h1 h2
  obtain ⟨η, hη, rfl⟩ := exists_shift_eq hu.norm_le
  have hw : IsLiftPoint k σ (root k η) := by
    refine ⟨?_, ?_, ?_⟩
    · rwa [root_pow hk]
    · by_contra hc
      have := one_lt_pow₀ (not_le.1 hc) hk.ne'
      rw [← norm_pow, root_pow hk] at this
      linarith
    · rwa [root_pow hk]
  -- any lift differs from `z` by a root of unity
  by_cases h0 : η = 0
  · have : halfCoord σ (shift η) = 0 := by
      have := hw.halfCoord_eq_zero_iff.2 (by rw [root_pow hk, h0])
      rwa [root_pow hk] at this
    refine ⟨root k η, hw, ?_⟩
    have hz : z ^ k = 0 := hQ ▸ this
    rw [eq_zero_of_pow_eq_zero hz, planePart,
      eq_zero_of_pow_eq_zero (x := root k η) (by rw [root_pow hk, h0]), zero_mul]
  · set r := root k (halfCoord σ (shift η) / η)
    have hr : r ≠ 0 := root_ne_zero hk (Complex.slitPlane_ne_zero (by
      have := hw.div_mem_slitPlane (by rwa [root_pow hk])
      rwa [root_pow hk] at this))
    have hp : (z / r) ^ k = η := by
      rw [div_pow, root_pow hk, ← hQ, div_div_cancel₀]
      exact fun hc => h0 (by
        have := hw.halfCoord_eq_zero_iff.1 (by rw [root_pow hk]; exact hc)
        rwa [root_pow hk] at this)
    refine ⟨z / r, ⟨by rwa [hp], ?_, by rwa [hp]⟩, ?_⟩
    · by_contra hc
      have := one_lt_pow₀ (not_le.1 hc) hk.ne'
      rw [← norm_pow, hp] at this
      linarith
    · rw [planePart, hp, div_mul_cancel₀ _ hr]

/-- The lifts over the two halves agree on the two sides of a letter. -/
theorem planePart_next {k : ℕ} (hk : 0 < k) {σ : ℝ} {ζ : ℂ} (h : IsLiftPoint k σ ζ)
    (h1 : ‖ζ‖ = 1) (him : 0 < (ζ ^ k).im) :
    IsLiftPoint k (-σ) (ζ * Complex.exp (π / k * Complex.I)) ∧
      planePart k (-σ) (ζ * Complex.exp (π / k * Complex.I)) = planePart k σ ζ := by
  have hω : Complex.exp (π / k * Complex.I) ^ k = -1 := by
    have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    field_simp
  have hη : ‖ζ ^ k‖ = 1 := by rw [norm_pow, h1, one_pow]
  have hu : shift (ζ ^ k) = ζ ^ k := shift_of_norm_eq_one hη
  have hu' : shift (-ζ ^ k) = -ζ ^ k := shift_of_norm_eq_one (by rwa [norm_neg])
  have hp : (ζ * Complex.exp (π / k * Complex.I)) ^ k = -ζ ^ k := by
    rw [mul_pow, hω, mul_neg, mul_one]
  have hsq : (ζ ^ k).re ^ 2 + (ζ ^ k).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (ζ ^ k)
    rw [Complex.normSq_apply, hη] at this
    linarith
  have hne := h.ne_one
  have hnn := h.isHalfPoint.nonneg
  rw [hu] at hne hnn
  have hQ : halfCoord (-σ) (-ζ ^ k) = halfCoord σ (ζ ^ k) := by
    apply Complex.ext
    · rw [halfCoord_re, halfCoord_re, Complex.neg_re, Complex.neg_im, neg_sq, neg_sq,
        show (1 : ℝ) - (ζ ^ k).re ^ 2 - (ζ ^ k).im ^ 2 = 0 by linarith, Real.sqrt_zero,
        mul_zero, mul_zero]
    · rw [halfCoord_im, halfCoord_im, Complex.neg_re, Complex.neg_im, neg_mul_neg, neg_div,
        neg_mul_neg]
  refine ⟨⟨⟨by rw [neg_sq]; exact h.isHalfPoint.sq_eq, by rw [hp, hu', norm_neg, hη],
    by rw [hp, hu', Complex.neg_re, neg_mul_neg]; exact hnn⟩,
    by rw [norm_mul, h1, one_mul]; simp [Complex.norm_exp, Complex.div_natCast_re],
    by rw [hp, hu', Complex.neg_re, neg_mul_neg]; exact hne⟩, ?_⟩
  have hg : 0 < (halfCoord σ (ζ ^ k) / ζ ^ k).im := by
    rw [Complex.div_im, Complex.normSq_apply, halfCoord_re, halfCoord_im,
      show (1 : ℝ) - (ζ ^ k).re ^ 2 - (ζ ^ k).im ^ 2 = 0 by linarith, Real.sqrt_zero,
      show (ζ ^ k).re * (ζ ^ k).re + (ζ ^ k).im * (ζ ^ k).im = 1 by linarith]
    have h2 : 0 < 1 - σ * (ζ ^ k).re := by
      have := h.isHalfPoint.mul_re_le
      rw [hu] at this
      linarith [lt_of_le_of_ne this hne]
    have h3 : 0 ≤ σ * (ζ ^ k).re / (1 - σ * (ζ ^ k).re) := div_nonneg hnn h2.le
    calc (0 : ℝ) < (σ * (ζ ^ k).re / (1 - σ * (ζ ^ k).re) + 3 / 2) * (ζ ^ k).im := by positivity
      _ = _ := by ring
  rw [planePart, planePart, hp, hu', hu, hQ, div_neg, mul_assoc, exp_mul_root_neg k hg]

end FoldedSphere

end Surface
