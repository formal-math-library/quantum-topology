import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Grading
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination

/-!
# Raising strings for the algebra on divided powers

To push the divided powers of one raising generator to the right through products of divided powers
of lowering generators one keeps, for every weight `μ` of the coroot and every exponent `q` that is
left, the lowering element in front. A lowering divided power `y n` of the same colour acts on
these strings by the commutation rule of `sl₂`, any other one by multiplication and a shift of `μ`.

## Main definitions

* `Canon.DividedPresentation.stringOp`, `shiftOp`: the two kinds of operators on strings.
* `Canon.DividedPresentation.stringHom`: the action of the algebra on the strings of one colour.

## Main statements

* `Canon.DividedPresentation.stringOp_mul_stringOp`: the product rule.
* `Canon.DividedPresentation.higherSerre_stringOp_shiftOp`,
  `higherSerre_shiftOp_stringOp`: the higher Serre relations hold for the operators.
-/

noncomputable section

open Finset

namespace Canon

namespace DividedPresentation

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

variable (R) in
/-- A lowering divided power of the colour that is raised, on strings. -/
def stringOp (y : ℕ → A) (n : ℕ) : Module.End R (ℤ × ℕ →₀ A) :=
  Finsupp.lsum R fun p => ∑ t ∈ range (n + 1),
    Ring.choose (p.1 + p.2 + t - n) t •
      (Finsupp.lsingle (p.1 - 2 * n, p.2 + t)).comp (LinearMap.mulLeft R (y (n - t)))

variable (R) in
/-- A lowering element of another colour, which moves the weight by `e`, on strings. -/
def shiftOp (e : ℤ) (a : A) : Module.End R (ℤ × ℕ →₀ A) :=
  Finsupp.lsum R fun p => (Finsupp.lsingle (p.1 + e, p.2)).comp (LinearMap.mulLeft R a)

lemma stringOp_single (y : ℕ → A) (n : ℕ) (μ : ℤ) (q : ℕ) (d : A) :
    stringOp R y n (Finsupp.single (μ, q) d) = ∑ t ∈ range (n + 1),
      Finsupp.single (μ - 2 * n, q + t) (Ring.choose (μ + q + t - n) t • (y (n - t) * d)) := by
  simp [stringOp]

lemma shiftOp_single (e μ : ℤ) (q : ℕ) (a d : A) :
    shiftOp R e a (Finsupp.single (μ, q) d) = Finsupp.single (μ + e, q) (a * d) := by
  simp [shiftOp]

lemma stringOp_zero {y : ℕ → A} (h : y 0 = 1) : stringOp R y 0 = 1 :=
  Finsupp.lhom_ext fun p d => by
    obtain ⟨μ, q⟩ := p
    simp [stringOp_single, h]

/-- The coefficient of a product of two lowering powers on a string, by the exponent `r` that
passes. -/
private def productCoeff (a b : ℕ) (μ : ℤ) (q r : ℕ) : ℤ :=
  ∑ p ∈ (range (b + 1) ×ˢ range (a + 1)).filter (fun p => p.1 + p.2 = r),
    Ring.choose (μ + q + p.1 - b) p.1 *
      Ring.choose (μ - 2 * b + (q + p.1 : ℕ) + p.2 - a) p.2 *
      ((a - p.2 + (b - p.1)).choose (a - p.2) : ℕ)

private lemma stringOp_stringOp_single {y : ℕ → A}
    (hy : ∀ a b, y a * y b = (a + b).choose a • y (a + b)) (a b : ℕ) (μ : ℤ) (q : ℕ) (d : A) :
    stringOp R y a (stringOp R y b (Finsupp.single (μ, q) d)) = ∑ r ∈ range (a + b + 1),
      Finsupp.single (μ - 2 * (a + b : ℕ), q + r)
        (productCoeff a b μ q r • (y (a + b - r) * d)) := by
  rw [stringOp_single, map_sum]
  simp_rw [stringOp_single]
  rw [← sum_product', ← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
    (t := range (a + b + 1)) fun p hp => by
      simp only [mem_product, mem_range] at hp
      simp only [mem_range]
      omega]
  refine sum_congr rfl fun r _ => ?_
  rw [productCoeff, sum_smul, Finsupp.single_finsetSum]
  refine sum_congr rfl fun p hp => ?_
  simp only [mem_filter, mem_product, mem_range] at hp
  have hd : a - p.2 + (b - p.1) = a + b - r := by omega
  rw [show μ - 2 * (b : ℤ) - 2 * (a : ℤ) = μ - 2 * ((a + b : ℕ) : ℤ) by push_cast; ring,
    show q + p.1 + p.2 = q + r by omega, mul_smul_comm, smul_smul, ← mul_assoc, hy, hd,
    smul_mul_assoc, ← natCast_zsmul, smul_smul]
  congr 2
  ring

private lemma succ_mul_choose (M : ℤ) (r : ℕ) :
    ((r + 1 : ℕ) : ℤ) * Ring.choose M (r + 1) = Ring.choose M r * (M - r) := by
  refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (Nat.factorial_ne_zero r)) ?_
  have h := Ring.descPochhammer_eq_factorial_smul_choose M (r + 1)
  have h' := Ring.descPochhammer_eq_factorial_smul_choose M r
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, npow_one, Polynomial.smeval_natCast, npow_zero, h', Nat.factorial_succ,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  push_cast at h ⊢
  linear_combination -h

private lemma productCoeff_one (b : ℕ) (μ : ℤ) (q r : ℕ) (hr : r ≤ 1 + b) :
    productCoeff 1 b μ q r = (b + 1 : ℕ) * Ring.choose (μ + q + r - (1 + b : ℕ)) r := by
  rw [productCoeff, sum_filter, sum_product]
  rw [sum_congr rfl fun t _ => sum_range_succ _ 1]
  simp only [sum_range_one, add_zero]
  rw [sum_add_distrib, sum_ite_eq']
  cases r with
  | zero =>
    rw [sum_eq_zero fun t _ => if_neg (Nat.succ_ne_zero t)]
    simp [add_comm]
  | succ r =>
    simp only [Nat.add_right_cancel_iff]
    rw [sum_ite_eq', if_pos (mem_range.2 (show r < b + 1 by omega))]
    set M : ℤ := μ + q + r - b with hM
    rw [show μ + (q : ℤ) + ((r + 1 : ℕ) : ℤ) - ((1 + b : ℕ) : ℤ) = M by rw [hM]; push_cast; ring]
    rw [show μ - 2 * (b : ℤ) + ((q + r : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = M - b by
      rw [hM]; push_cast; ring, Ring.choose_one_right,
      show (1 - 1 + (b - r)).choose (1 - 1) = 1 by simp]
    by_cases hb : r + 1 < b + 1
    · rw [if_pos (mem_range.2 hb), Nat.sub_zero, Ring.choose_zero_right, Nat.choose_one_right,
        show μ + (q : ℤ) + ((r + 1 : ℕ) : ℤ) - (b : ℤ) = M + 1 by rw [hM]; push_cast; ring,
        Ring.choose_succ_succ]
      have := succ_mul_choose M r
      have hc : ((1 + (b - (r + 1)) : ℕ) : ℤ) = b - r := by omega
      rw [hc]
      push_cast at this ⊢
      linear_combination -this
    · rw [if_neg (by simpa using hb)]
      obtain rfl : r = b := by omega
      have := succ_mul_choose M r
      push_cast at this ⊢
      linear_combination -this

/-- The product rule over `ℚ`, where `stringOp` is a power of the first operator. -/
private lemma stringOp_mul_stringOp_rat {y : ℕ → ℚ}
    (hy : ∀ a b, y a * y b = (a + b).choose a • y (a + b)) (hy0 : y 0 = 1) (a b : ℕ) :
    stringOp ℚ y a * stringOp ℚ y b = (a + b).choose a • stringOp ℚ y (a + b) := by
  have one : ∀ c, stringOp ℚ y 1 * stringOp ℚ y c = (c + 1) • stringOp ℚ y (1 + c) := fun c =>
    Finsupp.lhom_ext fun p d => by
      obtain ⟨μ, q⟩ := p
      rw [Module.End.mul_apply, LinearMap.smul_apply, stringOp_stringOp_single hy, stringOp_single,
        smul_sum]
      refine sum_congr rfl fun r hr => ?_
      rw [productCoeff_one c μ q r (Nat.lt_succ_iff.1 (mem_range.1 hr)), Finsupp.smul_single,
        ← natCast_zsmul, smul_smul]
  induction a with
  | zero => simp [stringOp_zero hy0]
  | succ a ih =>
    have h : (stringOp ℚ y 1 * stringOp ℚ y a) * stringOp ℚ y b =
        (a + b).choose a • (stringOp ℚ y 1 * stringOp ℚ y (a + b)) := by
      rw [mul_assoc, ih, mul_smul_comm]
    rw [one, one, smul_mul_assoc, smul_smul] at h
    rw [show (a + b).choose a * (a + b + 1) = (a + 1) * (a + 1 + b).choose (a + 1) by
      rw [show a + 1 + b = a + b + 1 by omega, mul_comm (a + 1), mul_comm ((a + b).choose a)]
      exact Nat.add_one_mul_choose_eq (a + b) a, show 1 + a = a + 1 by omega,
      show 1 + (a + b) = a + 1 + b by omega, ← smul_smul] at h
    refine smul_right_injective _ (Nat.succ_ne_zero a : a + 1 ≠ 0) ?_
    exact h

private lemma productCoeff_eq (a b : ℕ) (μ : ℤ) (q r : ℕ) (hr : r ≤ a + b) :
    productCoeff a b μ q r =
      ((a + b).choose a : ℕ) * Ring.choose (μ + q + r - (a + b : ℕ)) r := by
  let y : ℕ → ℚ := fun n => (n.factorial : ℚ)⁻¹
  have hy : ∀ a b, y a * y b = (a + b).choose a • y (a + b) := fun a b => by
    simp only [y, nsmul_eq_mul]
    have := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_choose_mul_factorial_mul_factorial a b)
    rw [← Nat.choose_symm_add] at this
    push_cast at this
    field_simp
    linear_combination -this
  have h := congrArg (fun v : ℤ × ℕ →₀ ℚ => v (μ - 2 * (a + b : ℕ), q + r))
    (LinearMap.congr_fun (stringOp_mul_stringOp_rat hy (by simp [y]) a b)
      (Finsupp.single (μ, q) 1))
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
  rw [stringOp_stringOp_single hy, stringOp_single] at h
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply] at h
  rw [sum_eq_single r (fun t _ ht => Finsupp.single_eq_of_ne (by simp [Ne.symm ht]))
      (fun hn => absurd (mem_range.2 (by omega)) hn),
    sum_eq_single r (fun t _ ht => Finsupp.single_eq_of_ne (by simp [Ne.symm ht]))
      (fun hn => absurd (mem_range.2 (by omega)) hn),
    Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one] at h
  simp only [zsmul_eq_mul, nsmul_eq_mul, y] at h
  have h0 : (((a + b - r).factorial : ℚ))⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  rw [← mul_assoc] at h
  exact_mod_cast mul_right_cancel₀ h0 h

/-- The product rule of the lowering powers on strings. -/
theorem stringOp_mul_stringOp {y : ℕ → A}
    (hy : ∀ a b, y a * y b = (a + b).choose a • y (a + b)) (a b : ℕ) :
    stringOp R y a * stringOp R y b = (a + b).choose a • stringOp R y (a + b) :=
  Finsupp.lhom_ext fun p d => by
    obtain ⟨μ, q⟩ := p
    rw [Module.End.mul_apply, LinearMap.smul_apply, stringOp_stringOp_single hy, stringOp_single,
      smul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [productCoeff_eq a b μ q r (Nat.lt_succ_iff.1 (mem_range.1 hr)), Finsupp.smul_single,
      ← natCast_zsmul, smul_smul]

/-- Regroup the exponents that pass two outer powers by their sum. -/
private lemma sum_antidiagonal_range {M : Type*} [AddCommMonoid M] (m : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ p ∈ antidiagonal m, ∑ u ∈ range (p.1 + 1), ∑ t ∈ range (p.2 + 1),
        F u t (p.1 - u) (p.2 - t) =
      ∑ k ∈ range (m + 1), ∑ v ∈ antidiagonal (m - k), ∑ w ∈ antidiagonal k,
        F w.1 w.2 v.1 v.2 := by
  simp_rw [sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2.1 + x.2.2,
      ⟨(x.1.1 - x.2.1, x.1.2 - x.2.2), (x.2.1, x.2.2)⟩⟩)
    (fun y => ⟨(y.2.1.1 + y.2.2.1, y.2.1.2 + y.2.2.2), ⟨y.2.2.1, y.2.2.2⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p, p'⟩, u, t⟩ h
    simp only [mem_sigma, mem_antidiagonal, mem_range, and_true] at h ⊢
    omega
  · rintro ⟨k, ⟨v, v'⟩, w, w'⟩ h
    simp only [mem_sigma, mem_antidiagonal, mem_range] at h ⊢
    omega
  · rintro ⟨⟨p, p'⟩, u, t⟩ h
    simp only [mem_sigma, mem_antidiagonal, mem_range] at h
    simp only [Nat.sub_add_cancel (show u ≤ p by omega), Nat.sub_add_cancel (show t ≤ p' by omega)]
  · rintro ⟨k, ⟨v, v'⟩, w, w'⟩ h
    simp only [mem_sigma, mem_antidiagonal, mem_range] at h
    obtain ⟨-, -, rfl⟩ := h
    simp
  · exact fun _ _ => rfl

private lemma sum_negOnePow_choose_mul_choose (A B : ℤ) (k : ℕ) :
    ∑ w ∈ antidiagonal k, (-1 : ℤ) ^ w.1 * (Ring.choose (A + w.1) w.1 * Ring.choose B w.2) =
      Ring.choose (B - A - 1) k := by
  rw [show B - A - 1 = -(A + 1) + B by ring, Ring.add_choose_eq k (Commute.all _ _)]
  refine sum_congr rfl fun w _ => ?_
  rw [Ring.choose_neg, show A + 1 + (w.1 : ℤ) - 1 = A + w.1 by ring, Units.smul_def, smul_eq_mul,
    Int.negOnePow_def]
  simp [mul_assoc]

/-- The higher Serre relation with the raised colour outside holds for the operators. -/
theorem higherSerre_stringOp_shiftOp {y : ℕ → A} {z : A} {e m : ℕ} (hm : e < m)
    (hs : ∀ m', e < m' → ∑ p ∈ antidiagonal m', (-1 : ℤ) ^ p.1 • (y p.1 * z * y p.2) = 0) :
    ∑ p ∈ antidiagonal m,
      (-1 : ℤ) ^ p.1 • (stringOp R y p.1 * shiftOp R (e : ℤ) z * stringOp R y p.2) = 0 :=
  Finsupp.lhom_ext fun q d => by
    obtain ⟨μ, q⟩ := q
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, stringOp_single,
      map_sum, shiftOp_single, LinearMap.zero_apply, smul_sum, Finsupp.smul_single,
      mul_smul_comm, smul_smul]
    let F : ℕ → ℕ → ℕ → ℕ → (ℤ × ℕ →₀ A) := fun u t r r' =>
      Finsupp.single (μ + e - 2 * m, q + t + u)
        (((-1 : ℤ) ^ (r + u) * (Ring.choose
          (μ - 2 * (r' + t : ℕ) + e + (q + t : ℕ) + u - (r + u : ℕ)) u *
          Ring.choose (μ + q + t - (r' + t : ℕ)) t)) • (y r * (z * (y r' * d))))
    calc _ = ∑ p ∈ antidiagonal m, ∑ u ∈ range (p.1 + 1), ∑ t ∈ range (p.2 + 1),
          F u t (p.1 - u) (p.2 - t) := by
          refine sum_congr rfl fun p hp => ?_
          rw [sum_comm]
          refine sum_congr rfl fun u hu => sum_congr rfl fun t ht => ?_
          have hu' : u ≤ p.1 := Nat.lt_succ_iff.1 (mem_range.1 hu)
          have ht' : t ≤ p.2 := Nat.lt_succ_iff.1 (mem_range.1 ht)
          have hp' : p.1 + p.2 = m := mem_antidiagonal.1 hp
          simp only [F, Nat.sub_add_cancel hu', Nat.sub_add_cancel ht']
          congr 2
          rw [← hp']
          push_cast
          ring_nf
      _ = 0 := by
          rw [sum_antidiagonal_range]
          refine sum_eq_zero fun k hk => ?_
          have hk' : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
          have hc : ∀ v ∈ antidiagonal (m - k), ∑ w ∈ antidiagonal k, F w.1 w.2 v.1 v.2 =
              Finsupp.single (μ + e - 2 * m, q + k)
                ((Ring.choose ((m - 1 - e : ℕ) : ℤ) k * (-1 : ℤ) ^ v.1) •
                  (y v.1 * z * y v.2 * d)) := by
            intro v hv
            have hv' : (v.1 : ℤ) + v.2 + k = m := by
              have := mem_antidiagonal.1 hv
              omega
            rw [show ((m - 1 - e : ℕ) : ℤ) = (μ + q - v.2) -
                (μ + e + q - k - 2 * v.2 - v.1) - 1 by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; omega,
              ← sum_negOnePow_choose_mul_choose, sum_mul, sum_smul, Finsupp.single_finsetSum]
            refine sum_congr rfl fun w hw => ?_
            have hw' : (w.1 : ℤ) + w.2 = k := by exact_mod_cast mem_antidiagonal.1 hw
            simp only [F, mul_assoc]
            rw [show q + w.2 + w.1 = q + k by have := mem_antidiagonal.1 hw; omega,
              show μ - 2 * ((v.2 + w.2 : ℕ) : ℤ) + e + ((q + w.2 : ℕ) : ℤ) + w.1 -
                ((v.1 + w.1 : ℕ) : ℤ) = μ + e + q - k - 2 * v.2 - v.1 + w.1 by push_cast; omega,
              show μ + q + w.2 - ((v.2 + w.2 : ℕ) : ℤ) = μ + q - v.2 by push_cast; omega,
              pow_add]
            congr 2
            ring
          rw [sum_congr rfl hc, ← Finsupp.single_finsetSum, Finsupp.single_eq_zero]
          by_cases hek : m - k ≤ e
          · rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
            simp
          · rw [show ∑ v ∈ antidiagonal (m - k), (Ring.choose ((m - 1 - e : ℕ) : ℤ) k *
                (-1 : ℤ) ^ v.1) • (y v.1 * z * y v.2 * d) =
              Ring.choose ((m - 1 - e : ℕ) : ℤ) k •
                ((∑ v ∈ antidiagonal (m - k), (-1 : ℤ) ^ v.1 • (y v.1 * z * y v.2)) * d) by
              simp only [sum_mul, smul_sum, mul_smul, smul_mul_assoc],
              hs _ (by omega), zero_mul, smul_zero]

open fwdDiff in
private lemma fwdDiff_iter_choose_linear (e u : ℕ) (A : ℤ) (v : ℕ) (hv : v ≠ 0)
    (h : u < v ∨ e = 0) : Δ_[1]^[v] (fun s : ℕ => Ring.choose (A + s * e) u) = 0 := by
  induction v generalizing u A with
  | zero => exact absurd rfl hv
  | succ v ih =>
    rw [Function.iterate_succ_apply]
    cases u with
    | zero =>
      simp only [Ring.choose_zero_right, fwdDiff_const]
      exact Function.iterate_fixed (fwdDiff_const (1 : ℕ) (0 : ℤ)) v
    | succ u =>
      have hd : Δ_[1] (fun s : ℕ => Ring.choose (A + s * e) (u + 1)) =
          ∑ c ∈ range e, fun s : ℕ => Ring.choose (A + c + s * e) u := by
        funext s
        rw [Finset.sum_apply, fwdDiff, sum_congr rfl fun (c : ℕ) (_ : c ∈ range e) =>
          show Ring.choose (A + c + s * e) u = Ring.choose (A + s * e + ((c + 1 : ℕ) : ℤ)) (u + 1) -
            Ring.choose (A + s * e + (c : ℤ)) (u + 1) by
          rw [show A + s * e + ((c + 1 : ℕ) : ℤ) = A + c + s * e + 1 by push_cast; ring,
            Ring.choose_succ_succ]
          ring_nf, sum_range_sub (fun c : ℕ => Ring.choose (A + s * e + (c : ℤ)) (u + 1))]
        push_cast
        ring_nf
      rw [hd, fwdDiff_iter_finsetSum]
      refine sum_eq_zero fun c hc => ih u _ ?_ ?_
      · have := mem_range.1 hc; omega
      · exact h.imp_left fun h => by omega

open fwdDiff in
private lemma sum_weighted {w : ℕ → A} (hw : ∀ a b, w a * w b = (a + b).choose a • w (a + b))
    (z : A) (f : ℕ → ℤ) (m : ℕ) :
    ∑ p ∈ antidiagonal m, ((-1 : ℤ) ^ p.1 * f p.2) • (w p.1 * z * w p.2) =
      ∑ v ∈ range (m + 1), Δ_[1]^[v] f 0 •
        ((∑ p ∈ antidiagonal (m - v), (-1 : ℤ) ^ p.1 • (w p.1 * z * w p.2)) * w v) := by
  calc _ = ∑ p ∈ antidiagonal m, ∑ v ∈ range (p.2 + 1),
        Δ_[1]^[v] f 0 • ((-1 : ℤ) ^ p.1 • (w p.1 * z * w (p.2 - v)) * w v) := by
        refine sum_congr rfl fun p _ => ?_
        have hf := shift_eq_sum_fwdDiff_iter 1 f p.2 0
        rw [zero_add, smul_eq_mul, mul_one] at hf
        rw [hf, mul_sum, sum_smul]
        refine sum_congr rfl fun v hv => ?_
        have hv' : v ≤ p.2 := Nat.lt_succ_iff.1 (mem_range.1 hv)
        rw [smul_mul_assoc, mul_assoc (w p.1 * z), hw, Nat.sub_add_cancel hv',
          Nat.choose_symm hv', mul_smul_comm (p.2.choose v) (w p.1 * z)]
        simp only [← natCast_zsmul, smul_smul]
        congr 1
        ring
    _ = _ := by
        simp_rw [sum_mul, smul_sum, sum_sigma']
        refine sum_nbij' (fun x => ⟨x.2, (x.1.1, x.1.2 - x.2)⟩)
          (fun y => ⟨(y.2.1, y.2.2 + y.1), y.1⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨⟨p, p'⟩, v⟩ h
          simp only [mem_sigma, mem_antidiagonal, mem_range] at h ⊢
          omega
        · rintro ⟨v, p, p'⟩ h
          simp only [mem_sigma, mem_antidiagonal, mem_range] at h ⊢
          omega
        · rintro ⟨⟨p, p'⟩, v⟩ h
          simp only [mem_sigma, mem_antidiagonal, mem_range] at h
          simp only [Nat.sub_add_cancel (show v ≤ p' by omega)]
        · rintro ⟨v, p, p'⟩ _
          simp
        · exact fun _ _ => rfl

/-- The higher Serre relation with the raised colour in the middle holds for the operators. -/
theorem higherSerre_shiftOp_stringOp {w y : ℕ → A}
    (hw : ∀ a b, w a * w b = (a + b).choose a • w (a + b)) {e e' n m : ℕ} (hm : n * e' < m)
    (he : e' = 0 → e = 0)
    (hs : ∀ n' m', n' ≤ n → n' * e' < m' →
      ∑ p ∈ antidiagonal m', (-1 : ℤ) ^ p.1 • (w p.1 * y n' * w p.2) = 0) :
    ∑ p ∈ antidiagonal m, (-1 : ℤ) ^ p.1 • (shiftOp R ((p.1 * e : ℕ) : ℤ) (w p.1) *
      stringOp R y n * shiftOp R ((p.2 * e : ℕ) : ℤ) (w p.2)) = 0 :=
  Finsupp.lhom_ext fun q d => by
    obtain ⟨μ, q⟩ := q
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, stringOp_single,
      map_sum, shiftOp_single, LinearMap.zero_apply, smul_sum, Finsupp.smul_single,
      mul_smul_comm, smul_smul]
    rw [sum_comm]
    refine sum_eq_zero fun u hu => ?_
    have hu' : u ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hu)
    set f : ℕ → ℤ := fun s => Ring.choose (μ + q + u - n + s * e) u with hf
    have hterm : ∀ p ∈ antidiagonal m,
        Finsupp.single (μ + ((p.2 * e : ℕ) : ℤ) - 2 * n + ((p.1 * e : ℕ) : ℤ), q + u)
          (((-1 : ℤ) ^ p.1 * Ring.choose (μ + ((p.2 * e : ℕ) : ℤ) + q + u - n) u) •
            (w p.1 * (y (n - u) * (w p.2 * d)))) =
        Finsupp.single (μ + (m * e : ℕ) - 2 * n, q + u)
          (((-1 : ℤ) ^ p.1 * f p.2) • (w p.1 * y (n - u) * w p.2 * d)) := fun p hp => by
      rw [← mem_antidiagonal.1 hp, hf]
      simp only [mul_assoc]
      congr 1
      · congr 1
        push_cast
        ring
      · congr 3
        push_cast
        ring
    rw [sum_congr rfl hterm, ← Finsupp.single_finsetSum, Finsupp.single_eq_zero]
    rw [sum_congr rfl fun p (_ : p ∈ antidiagonal m) => (smul_mul_assoc _ _ d).symm, ← sum_mul,
      sum_weighted hw, sum_eq_zero fun v hv => ?_, zero_mul]
    have hv' : v ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hv)
    by_cases hv0 : v ≠ 0 ∧ (u < v ∨ e = 0)
    · rw [hf, fwdDiff_iter_choose_linear e u _ v hv0.1 hv0.2, Pi.zero_apply, zero_smul]
    · rw [hs _ _ (Nat.sub_le _ _) ?_, zero_mul, smul_zero]
      rcases eq_or_ne v 0 with rfl | hne
      · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hm
      · have he0 : e ≠ 0 := fun h => hv0 ⟨hne, .inr h⟩
        have he1 : 1 ≤ e' := Nat.one_le_iff_ne_zero.2 fun h => he0 (he h)
        have hvu : v ≤ u := not_lt.1 fun h => hv0 ⟨hne, .inl h⟩
        have := Nat.mul_le_mul_left u he1
        have := Nat.mul_le_mul_right e' hu'
        rw [Nat.sub_mul]
        omega

end DividedPresentation

end Canon

end
