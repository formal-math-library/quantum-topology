import Canon.Lemmas.JonesRep.PathModel
import Mathlib.NumberTheory.Niven
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Algebraic numbers in the path model

The entries of the braid matrices of the path model are algebraic numbers, and so are their real
and imaginary parts; the braid matrices have finite order. A real algebraic number can be found
by bisection: it is isolated by a rational interval on which an integer polynomial has the sign
of the distance to the number.

* `UnitaryApprox.exists_isolating_interval`: the isolating interval of a real algebraic number;
* `Complex.isAlgebraic_re_of_isAlgebraic`, `Complex.isAlgebraic_im_of_isAlgebraic`: the real and
  imaginary parts of an algebraic complex number are algebraic;
* `Real.isAlgebraic_sqrt`: the square root of an algebraic real number is algebraic;
* `JonesRep.kauffmanA_pow_four_mul`: `A ^ (4 r) = 1`;
* `JonesRep.braidMatrix_pow_four_mul`: the braid matrices have order dividing `4 r`;
* `JonesRep.isAlgebraic_braidMatrix_re`, `JonesRep.isAlgebraic_braidMatrix_im`,
  `JonesRep.isAlgebraic_star_braidMatrix_re`, `JonesRep.isAlgebraic_star_braidMatrix_im`: the
  entries of the braid matrices and of their inverses have algebraic real and imaginary parts.
-/

open Polynomial

namespace UnitaryApprox

/-- Near a simple root `x`, a real polynomial `p` has the sign of `y - x` times the sign of the
derivative of `p` at `x`. -/
theorem exists_pos_forall_sign_of_simple_root (p : ℝ[X]) {x : ℝ} (hx : p.eval x = 0)
    (hd : p.derivative.eval x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y - x| < δ →
      SignType.sign (p.eval y) = SignType.sign (p.derivative.eval x) * SignType.sign (y - x) := by
  set q : ℝ[X] := p /ₘ (X - C x) with hq
  have hp : (X - C x) * q = p := mul_divByMonic_eq_iff_isRoot.mpr hx
  have hqx : q.eval x = p.derivative.eval x := by
    rw [← hp]
    simp
  have hq0 : q.eval x ≠ 0 := hqx ▸ hd
  have hcont : ContinuousAt (fun y => q.eval y) x := q.continuous.continuousAt
  have hev : ∀ᶠ y in nhds x, SignType.sign (q.eval y) = SignType.sign (q.eval x) := by
    rcases lt_or_gt_of_ne hq0 with h | h
    · filter_upwards [hcont.eventually_lt continuousAt_const h] with y hy
      rw [sign_neg hy, sign_neg h]
    · filter_upwards [continuousAt_const.eventually_lt hcont h] with y hy
      rw [sign_pos hy, sign_pos h]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have h1 : SignType.sign (q.eval y) = SignType.sign (q.eval x) := hball (by rwa [Real.dist_eq])
  have key : p.eval y = (y - x) * q.eval y := by
    rw [← hp]
    simp
  rw [key, sign_mul, h1, hqx, mul_comm]

/-- A real algebraic number `x` is isolated by an integer polynomial and a rational interval:
there are a polynomial `P` with integer coefficients and rationals `a < x < b` such that, for
every real `y` of the closed interval from `a` to `b`, the sign of `P y` is the sign of
`y - x`. So `x` is the only root of `P` in the interval, `P` is negative to the left of `x` and
positive to the right of it; bisection with the sign of `P` at the midpoint finds `x`. -/
theorem exists_isolating_interval {x : ℝ} (hx : IsAlgebraic ℤ x) :
    ∃ (P : ℤ[X]) (a b : ℚ), (a : ℝ) < x ∧ x < (b : ℝ) ∧
      ∀ y : ℝ, (a : ℝ) ≤ y → y ≤ (b : ℝ) →
        SignType.sign (aeval y P) = SignType.sign (y - x) := by
  have hxQ : IsAlgebraic ℚ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mp hx
  have hint : IsIntegral ℚ x := hxQ.isIntegral
  set m : ℚ[X] := minpoly ℚ x with hm
  have hsep : m.Separable := (minpoly.irreducible hint).separable
  have hroot : aeval x m = 0 := minpoly.aeval ℚ x
  have hder : aeval x (derivative m) ≠ 0 := hsep.aeval_derivative_ne_zero hroot
  obtain ⟨c, hcM, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) m
  set P₀ : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) m with hP₀
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hcM
  set p : ℝ[X] := P₀.map (algebraMap ℤ ℝ) with hpdef
  have hpm : p = C (c : ℝ) * m.map (algebraMap ℚ ℝ) := by
    have h1 : p = (P₀.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℝ) := by
      rw [hpdef, Polynomial.map_map]
      congr 1
    rw [h1, hc]
    ext i
    simp [Algebra.smul_def]
  have hpx : p.eval x = 0 := by
    rw [hpm, eval_mul, eval_map_algebraMap, hroot, mul_zero]
  have hpd : p.derivative.eval x ≠ 0 := by
    rw [hpm, derivative_C_mul, eval_mul, eval_C, derivative_map, eval_map_algebraMap]
    exact mul_ne_zero hc0 hder
  obtain ⟨δ, hδ, hsign⟩ := exists_pos_forall_sign_of_simple_root p hpx hpd
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - δ < x by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + δ by linarith)
  have habs : ∀ y : ℝ, (a : ℝ) ≤ y → y ≤ (b : ℝ) → |y - x| < δ := fun y h1 h2 => by
    rw [abs_lt]
    constructor <;> linarith
  rcases lt_or_gt_of_ne hpd with h | h
  · refine ⟨-P₀, a, b, ha2, hb1, fun y h1 h2 => ?_⟩
    have := hsign y (habs y h1 h2)
    rw [sign_neg h] at this
    rw [map_neg, Left.sign_neg, ← eval_map_algebraMap, ← hpdef, this]
    simp
  · refine ⟨P₀, a, b, ha2, hb1, fun y h1 h2 => ?_⟩
    have := hsign y (habs y h1 h2)
    rw [sign_pos h] at this
    rw [← eval_map_algebraMap, ← hpdef, this]
    simp

end UnitaryApprox

namespace Complex

/-- The complex conjugate of an algebraic number is algebraic. -/
theorem isAlgebraic_conj_of_isAlgebraic {z : ℂ} (hz : IsAlgebraic ℤ z) :
    IsAlgebraic ℤ ((starRingEnd ℂ) z) :=
  hz.algHom (starRingEnd ℂ).toIntAlgHom

/-- The real part of an algebraic complex number is an algebraic real number. -/
theorem isAlgebraic_re_of_isAlgebraic {z : ℂ} (hz : IsAlgebraic ℤ z) : IsAlgebraic ℤ z.re := by
  refine (isAlgebraic_algebraMap_iff (A := ℂ) RCLike.ofReal_injective).mp ?_
  have e : (algebraMap ℝ ℂ) z.re = (z + (starRingEnd ℂ) z) * (2 : ℂ)⁻¹ := by
    rw [Complex.coe_algebraMap, Complex.re_eq_add_conj, div_eq_mul_inv]
  rw [e]
  exact (hz.add (isAlgebraic_conj_of_isAlgebraic hz)).mul
    (isAlgebraic_algebraMap (2 : ℤ)).inv

/-- The imaginary part of an algebraic complex number is an algebraic real number. -/
theorem isAlgebraic_im_of_isAlgebraic {z : ℂ} (hz : IsAlgebraic ℤ z) : IsAlgebraic ℤ z.im := by
  refine (isAlgebraic_algebraMap_iff (A := ℂ) RCLike.ofReal_injective).mp ?_
  have e : (algebraMap ℝ ℂ) z.im = (z - (starRingEnd ℂ) z) * ((2 : ℂ) * Complex.I)⁻¹ := by
    rw [Complex.coe_algebraMap, Complex.im_eq_sub_conj, div_eq_mul_inv]
  rw [e]
  exact (hz.sub (isAlgebraic_conj_of_isAlgebraic hz)).mul
    (((isAlgebraic_algebraMap (2 : ℤ)).mul Complex.isIntegral_int_I.isAlgebraic).inv)

end Complex

namespace Real

/-- The square root of an algebraic real number is algebraic. -/
theorem isAlgebraic_sqrt {x : ℝ} (hx : IsAlgebraic ℤ x) : IsAlgebraic ℤ (Real.sqrt x) := by
  rcases le_or_gt 0 x with h | h
  · refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rwa [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero_of_nonpos h.le]
    exact isAlgebraic_zero

end Real

namespace JonesRep

open Matrix

variable {r n ℓ : ℕ}

/-! ### Finite order -/

/-- The number `A = i e^{-πi/(2r)}` is a root of unity: `A ^ (4 r) = 1`. -/
theorem kauffmanA_pow_four_mul (r : ℕ) : kauffmanA r ^ (4 * r) = 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    unfold kauffmanA
    rw [mul_pow, ← Complex.exp_nat_mul, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    have e : ((4 * r : ℕ) : ℂ) * (-((Real.pi / (2 * r) : ℝ) : ℂ) * Complex.I) =
        -(2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
      ring
    rw [e, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

section Algebra

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The powers of `A E + B` when `A B = 1` and `E² = d E` with `d = -A² - B²`: up to the factor
`1 + A⁴` they are combinations of `1` and `E` with the eigenvalues `B` and `-A³`. -/
theorem pow_of_temperleyLieb {E : R} {A B d : ℂ} (hAB : A * B = 1) (hd : d = -(A ^ 2 + B ^ 2))
    (hE : E * E = d • E) (m : ℕ) :
    (1 + A ^ 4) • (A • E + B • (1 : R)) ^ m =
      ((1 + A ^ 4) * B ^ m) • (1 : R) + (A ^ 2 * (B ^ m - (-A ^ 3) ^ m)) • E := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (A • E + B • (1 : R)) m, ← smul_mul_assoc, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_add,
      smul_smul, hE, hd]
    match_scalars
    · linear_combination (-(A * B ^ m * (1 + A * B)) + A ^ 2 * B * (-A ^ 3) ^ m) * hAB
    · ring

/-- If `A ^ N = 1`, `(-A³) ^ N = 1` and `A⁴ ≠ -1`, then `A E + A⁻¹` has order dividing `N`. -/
theorem pow_eq_one_of_temperleyLieb {E : R} {A d : ℂ} (hA : A ≠ 0)
    (hd : A ^ 2 + A⁻¹ ^ 2 = -d) (hE : E * E = d • E) {N : ℕ} (h1 : A ^ N = 1)
    (h2 : (-A ^ 3) ^ N = 1) (h4 : 1 + A ^ 4 ≠ 0) :
    (A • E + A⁻¹ • (1 : R)) ^ N = 1 := by
  have h := pow_of_temperleyLieb (mul_inv_cancel₀ hA) (by rw [hd, neg_neg]) hE N
  rw [inv_pow, h1, h2, inv_one, sub_self, mul_zero, zero_smul, add_zero, mul_one] at h
  have := congrArg (fun x => (1 + A ^ 4)⁻¹ • x) h
  simpa [smul_smul, inv_mul_cancel₀ h4] using this

end Algebra

/-- A walk with at least one step needs at least the vertices `1` and `2`: so `3 ≤ r`. -/
theorem three_le_of_path (p : Path r n ℓ) (hn : 1 ≤ n) : 3 ≤ r := by
  have h0 := p.val_ne_zero ⟨0, by omega⟩
  have h1 := p.val_ne_zero ⟨0 + 1, by omega⟩
  have l0 := p.val_lt ⟨0, by omega⟩
  have l1 := p.val_lt ⟨0 + 1, by omega⟩
  have hs := p.step (k := 0) (by omega)
  omega

/-- For `3 ≤ r` the number `A⁴` is not `-1`. -/
theorem one_add_kauffmanA_pow_four_ne_zero (hr : 3 ≤ r) : 1 + kauffmanA r ^ 4 ≠ 0 := by
  have hA := kauffmanA_ne_zero r
  have hcos : 0 < Real.cos (Real.pi / r) := by
    apply Real.cos_pos_of_mem_Ioo
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have hpi := Real.pi_pos
    constructor
    · have : 0 < Real.pi / r := by positivity
      linarith
    · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
  have e : 1 + kauffmanA r ^ 4 = kauffmanA r ^ 2 * (kauffmanA r ^ 2 + (kauffmanA r)⁻¹ ^ 2) := by
    field_simp
    ring
  rw [e, kauffmanA_sq_add_inv_sq]
  refine mul_ne_zero (pow_ne_zero 2 hA) (neg_ne_zero.mpr ?_)
  exact_mod_cast (mul_pos two_pos hcos).ne'

/-- The braid matrices of the path model have finite order: their power `4 r` is the identity. -/
theorem braidMatrix_pow_four_mul (i : Fin (n - 1)) : braidMatrix r n ℓ i ^ (4 * r) = 1 := by
  rcases isEmpty_or_nonempty (Path r n ℓ) with hP | ⟨⟨p⟩⟩
  · exact Subsingleton.elim _ _
  · have hn : 1 ≤ n := by
      have := i.isLt
      omega
    have hr : 3 ≤ r := three_le_of_path p hn
    have hA := kauffmanA_pow_four_mul r
    have h3 : (-kauffmanA r ^ 3) ^ (4 * r) = (kauffmanA r ^ (4 * r)) ^ 3 * ((-1) ^ 4) ^ r := by
      rw [neg_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 3 (4 * r), mul_comm]
    refine pow_eq_one_of_temperleyLieb (kauffmanA_ne_zero r) (kauffmanA_sq_add_inv_sq r)
      (tl_map_mul_self i) hA ?_ (one_add_kauffmanA_pow_four_ne_zero hr)
    rw [h3, hA]
    norm_num

/-! ### Algebraic entries -/

/-- The number `A` is algebraic. -/
theorem isAlgebraic_kauffmanA (r : ℕ) : IsAlgebraic ℤ (kauffmanA r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : kauffmanA 0 = Complex.I := by simp [kauffmanA]
    rw [this]
    exact Complex.isIntegral_int_I.isAlgebraic
  · refine IsAlgebraic.of_pow (n := 4 * r) (by omega) ?_
    rw [kauffmanA_pow_four_mul]
    exact isAlgebraic_one

/-- The weights `sin(π j / r)` of the path model are algebraic. -/
theorem isAlgebraic_weight (r j : ℕ) : IsAlgebraic ℤ (weight r j) := by
  have e : weight r j = Real.sin (((j : ℚ) / (r : ℚ) : ℚ) * Real.pi) := by
    unfold weight
    congr 1
    push_cast
    ring
  rw [e]
  exact Real.isAlgebraic_sin_rat_mul_pi _

/-- The entries of the Temperley–Lieb matrices of the path model are algebraic. -/
theorem isAlgebraic_tl (i : Fin (n - 1)) (p q : Path r n ℓ) :
    IsAlgebraic ℤ (tl r n ℓ i p q) := by
  unfold tl
  split_ifs
  · rw [div_eq_mul_inv]
    exact (Real.isAlgebraic_sqrt ((isAlgebraic_weight _ _).mul (isAlgebraic_weight _ _))).mul
      (isAlgebraic_weight _ _).inv
  · exact isAlgebraic_zero

/-- The entries of the braid matrices of the path model are algebraic numbers. -/
theorem isAlgebraic_braidMatrix (i : Fin (n - 1)) (p q : Path r n ℓ) :
    IsAlgebraic ℤ (braidMatrix r n ℓ i p q) := by
  have hre : IsAlgebraic ℤ ((tl r n ℓ i p q : ℝ) : ℂ) :=
    (isAlgebraic_algebraMap_iff (A := ℂ) RCLike.ofReal_injective).mpr (isAlgebraic_tl i p q)
  have hone : IsAlgebraic ℤ ((1 : Matrix (Path r n ℓ) (Path r n ℓ) ℂ) p q) := by
    rw [Matrix.one_apply]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  unfold braidMatrix
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    smul_eq_mul]
  exact ((isAlgebraic_kauffmanA r).mul hre).add ((isAlgebraic_kauffmanA r).inv.mul hone)

/-- The real parts of the entries of the braid matrices are algebraic. -/
theorem isAlgebraic_braidMatrix_re (i : Fin (n - 1)) (p q : Path r n ℓ) :
    IsAlgebraic ℤ (braidMatrix r n ℓ i p q).re :=
  Complex.isAlgebraic_re_of_isAlgebraic (isAlgebraic_braidMatrix i p q)

/-- The imaginary parts of the entries of the braid matrices are algebraic. -/
theorem isAlgebraic_braidMatrix_im (i : Fin (n - 1)) (p q : Path r n ℓ) :
    IsAlgebraic ℤ (braidMatrix r n ℓ i p q).im :=
  Complex.isAlgebraic_im_of_isAlgebraic (isAlgebraic_braidMatrix i p q)

/-- The entries of the inverses of the braid matrices, which are the conjugate transposes, are
algebraic numbers. -/
theorem isAlgebraic_star_braidMatrix (i : Fin (n - 1)) (p q : Path r n ℓ) :
    IsAlgebraic ℤ (star (braidMatrix r n ℓ i) p q) := by
  rw [Matrix.star_apply]
  exact Complex.isAlgebraic_conj_of_isAlgebraic (isAlgebraic_braidMatrix i q p)

/-- The real parts of the entries of the inverse braid matrices are algebraic. -/
theorem isAlgebraic_star_braidMatrix_re (i : Fin (n - 1)) (p q : Path r n ℓ) :
    IsAlgebraic ℤ (star (braidMatrix r n ℓ i) p q).re :=
  Complex.isAlgebraic_re_of_isAlgebraic (isAlgebraic_star_braidMatrix i p q)

/-- The imaginary parts of the entries of the inverse braid matrices are algebraic. -/
theorem isAlgebraic_star_braidMatrix_im (i : Fin (n - 1)) (p q : Path r n ℓ) :
    IsAlgebraic ℤ (star (braidMatrix r n ℓ i) p q).im :=
  Complex.isAlgebraic_im_of_isAlgebraic (isAlgebraic_star_braidMatrix i p q)

end JonesRep
