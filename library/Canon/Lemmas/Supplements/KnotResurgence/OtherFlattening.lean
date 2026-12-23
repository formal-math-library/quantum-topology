/-
Neumann–Zagier data with another flattening.
-/
import Canon.KnotResurgence.GaloisFamily
import Canon.Lemmas.KnotResurgence.ConjugateSeries
import Canon.Lemmas.KnotResurgence.QuadraticForm
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The flattening of a Neumann–Zagier datum

The combinatorial flattening of a Neumann–Zagier datum is an auxiliary choice.  Another flattening
moves the leading exponents by a multiple of `π² / 2`, changes the one-loop invariant by a sign and
multiplies the perturbative series by `exp (n ħ / 24)`.  The multiple, the sign and `n` depend on
the two flattenings alone, so they are the same at all solutions of the gluing equations.

## Main results

* `Supplements.NeumannZagierDatum.isLeadingValue_withFlattening_iff`
* `Supplements.NeumannZagierDatum.oneLoop_withFlattening`
* `Supplements.NeumannZagierDatum.normalisedSeries_withFlattening`
-/

noncomputable section

open Complex Finset

open scoped Real Nat

namespace Supplements.NeumannZagierDatum

open PowerSeries in
/-- The exponential takes sums to products. -/
theorem exp_subst_add {S : Type*} [CommRing S] [Algebra ℚ S] [IsAddTorsionFree S]
    {a b : PowerSeries S} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    (exp ℚ).subst (a + b) = ((exp ℚ).subst a * (exp ℚ).subst b : PowerSeries S) := by
  have h0 {c : PowerSeries S} (hc : constantCoeff c = 0) :
      constantCoeff ((exp ℚ).subst c : PowerSeries S) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,
      NeumannZagierDatum.ConjugateSeries.coeff_exp_subst _ hc]
    simp
  have hd {c : PowerSeries S} (hc : constantCoeff c = 0) :
      d⁄dX S ((exp ℚ).subst c) = (exp ℚ).subst c * d⁄dX S c := by
    have : ((exp ℚ).subst c : PowerSeries S) = (exp S).subst c := by
      ext n
      rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hc),
        coeff_subst' (HasSubst.of_constantCoeff_zero' hc)]
      exact finsum_congr fun d => by rw [coeff_exp, coeff_exp, algebraMap_smul, algebraMap_smul]
    rw [this, derivative_subst (HasSubst.of_constantCoeff_zero' hc), derivative_exp]
  have hab : constantCoeff (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
  set f := (exp ℚ).subst (a + b) - ((exp ℚ).subst a * (exp ℚ).subst b : PowerSeries S) with hf
  have hf' : d⁄dX S f = f * (d⁄dX S a + d⁄dX S b) := by
    rw [hf, map_sub, hd hab, Derivation.leibniz, hd ha, hd hb, map_add, smul_eq_mul, smul_eq_mul]
    ring
  refine sub_eq_zero.1 (PowerSeries.ext fun n => ?_)
  rw [← hf, map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [coeff_zero_eq_constantCoeff_apply, hf, map_sub, map_mul, h0 hab, h0 ha, h0 hb, one_mul,
        sub_self]
    · have h := congrArg (coeff n) hf'
      rw [coeff_derivative, coeff_mul, Finset.sum_eq_zero fun p hp => by
        rw [ih p.1 (by have := mem_antidiagonal.1 hp; omega), zero_mul], ← Nat.cast_succ, mul_comm,
        ← nsmul_eq_mul] at h
      exact (nsmul_eq_zero_iff_right (Nat.succ_ne_zero n)).1 h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι) {f f'' : ι → ℤ}
  (h : D.A.mulVec f + D.B.mulVec f'' = D.ν)

/-- The datum with **another flattening**: the same triangulation, quad types and shapes. -/
def withFlattening : NeumannZagierDatum ι :=
  { D with f := f, f'' := f'', flattening := h }

include h in
/-- The difference of two flattenings solves the homogeneous equations. -/
theorem sum_flattening_sub (i : ι) : ∑ j, ((D.A i j : ℂ) * ((f j : ℂ) - D.f j) +
    (D.B i j : ℂ) * ((f'' j : ℂ) - D.f'' j)) = 0 := by
  have e := congrArg (Int.cast : ℤ → ℂ) (congrFun (h.trans D.flattening.symm) i)
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Int.cast_add, Int.cast_sum,
    Int.cast_mul, ← sum_add_distrib] at e
  rw [← sub_eq_zero.2 e, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

include h in
/-- Logarithms of the shapes pair with the difference of two flattenings to a multiple of `π i`. -/
theorem sum_log_mul_flattening_sub {Z Z'' : ι → ℂ}
    (hZ : ∀ i, ∑ j, ((D.A i j : ℂ) * Z j + (D.B i j : ℂ) * Z'' j) = π * I * D.ν i) :
    ∑ j, (Z j * ((f'' j : ℂ) - D.f'' j) - Z'' j * ((f j : ℂ) - D.f j)) =
      π * I * ((∑ j, (D.f j * f'' j - D.f'' j * f j) : ℤ) : ℂ) := by
  have hs := D.sum_symplectic_eq_zero (x := fun j => Z j - π * I * D.f j)
    (y := fun j => Z'' j - π * I * D.f'' j) (fun i => ?_) (sum_flattening_sub D h)
  · rw [← sub_eq_zero, ← hs, Int.cast_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  · have hν := congrArg (Int.cast : ℤ → ℂ) (congrFun D.flattening i)
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Int.cast_add, Int.cast_sum,
      Int.cast_mul] at hν
    rw [← sub_eq_zero.2 (hZ i), ← hν, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring

/-- **The leading exponents** change by one multiple of `π² / 2`. -/
theorem isLeadingValue_withFlattening_iff {m : ℤ} {V : ℂ} :
    (withFlattening D h).IsLeadingValue m V ↔
      D.IsLeadingValue (m - 3 * ∑ j, (f j - D.f j) * (D.f'' j + f'' j)) V := by
  refine exists₂_congr fun Z Z'' => and_congr_right fun _ => and_congr_right fun hZ => ?_
  have hs := sum_log_mul_flattening_sub D h hZ
  refine Eq.congr_right ?_
  have e : ∑ j, ((Z j - π * I * f j) * (Z'' j + π * I * f'' j) / 2 -
      (Z j - π * I * D.f j) * (Z'' j + π * I * D.f'' j) / 2) =
      (π ^ 2 / 2 : ℂ) * ((∑ j, (f j - D.f j) * (D.f'' j + f'' j) : ℤ) : ℂ) := by
    rw [← sub_eq_zero, ← mul_zero (π * I / 2 : ℂ), ← sub_eq_zero.2 hs, Int.cast_sum, Int.cast_sum,
      mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    linear_combination (-(π : ℂ) ^ 2 / 2) * ((f j : ℂ) - D.f j) * ((D.f'' j : ℂ) + f'' j) * I_sq
  rw [sum_sub_distrib] at e
  simp only [sum_sub_distrib, withFlattening]
  push_cast at e ⊢
  linear_combination -e

/-- **The one-loop invariant** changes by one sign at all critical points. -/
theorem oneLoop_withFlattening {m : ℤ} {V : ℂ} (hV : D.IsLeadingValue m V) :
    (withFlattening D h).oneLoop =
      (((∑ j, (D.f j * f'' j - D.f'' j * f j)).negOnePow : ℤ) : ℂ) * D.oneLoop := by
  obtain ⟨Z, Z'', hexp, hZ, -⟩ := hV
  have hs := congrArg exp (sum_log_mul_flattening_sub D h hZ)
  have hn (n : ℤ) : (-1 : ℂ) ^ n = ((n.negOnePow : ℤ) : ℂ) := by
    rcases Int.even_or_odd n with hn | hn
    · simp [hn.neg_one_zpow, Int.negOnePow_even n hn]
    · simp [hn.neg_one_zpow, Int.negOnePow_odd n hn]
  rw [exp_sum, mul_comm (π * I : ℂ), exp_int_mul, exp_pi_mul_I, hn] at hs
  have e : ∏ j, (D.z j ^ f'' j * (1 - 1 / D.z j) ^ (-f j)) =
      (((∑ j, (D.f j * f'' j - D.f'' j * f j)).negOnePow : ℤ) : ℂ) *
        ∏ j, (D.z j ^ D.f'' j * (1 - 1 / D.z j) ^ (-D.f j)) := by
    rw [← hs, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [← (hexp j).2, ← (hexp j).1]
    simp only [← exp_int_mul, ← exp_add]
    congr 1
    push_cast
    ring
  simp only [NeumannZagierDatum.oneLoop, withFlattening, e]
  ring

include h in
/-- For `det B ≠ 0` the quadratic form `B⁻¹ A` has values at two flattenings that differ by an
integer. -/
theorem quadraticMatrix_flattening (hB : D.B.det ≠ 0) :
    ∑ i, ∑ j, (f i : ℂ) * D.quadraticMatrix i j * (f j : ℂ) =
      ∑ i, ∑ j, (D.f i : ℂ) * D.quadraticMatrix i j * (D.f j : ℂ) -
        ((∑ j, (f j + D.f j) * (f'' j - D.f'' j) : ℤ) : ℂ) := by
  have hu := isUnit_iff_ne_zero.2 (ConjectureProofs.Resurgence.det_map_cast_ne_zero hB)
  have hQ := ConjectureProofs.Resurgence.quadraticMatrix_transpose D hB
  set Q := D.quadraticMatrix with hQ'
  have hd : Q.mulVec (fun j => (f j : ℂ) - D.f j) = fun j => -((f'' j : ℂ) - D.f'' j) := by
    have h0 : (D.A.map (Int.cast : ℤ → ℂ)).mulVec (fun j => (f j : ℂ) - D.f j) =
        (D.B.map (Int.cast : ℤ → ℂ)).mulVec fun j => -((f'' j : ℂ) - D.f'' j) := by
      funext i
      have := sum_flattening_sub D h i
      rw [sum_add_distrib] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_neg, sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left this
    rw [hQ', NeumannZagierDatum.quadraticMatrix, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have hq (u v : ι → ℂ) : ∑ i, ∑ j, u i * Q i j * v j = u ⬝ᵥ Q.mulVec v := by
    simp [dotProduct, Matrix.mulVec, mul_sum, mul_assoc]
  have hs (u v : ι → ℂ) : u ⬝ᵥ Q.mulVec v = v ⬝ᵥ Q.mulVec u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ, dotProduct_comm]
  have hv : ((∑ j, (f j + D.f j) * (f'' j - D.f'' j) : ℤ) : ℂ) =
      -((fun j => (f j : ℂ)) + fun j => (D.f j : ℂ)) ⬝ᵥ Q.mulVec fun j => (f j : ℂ) - D.f j := by
    rw [hd, neg_dotProduct, dotProduct, Int.cast_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast [Pi.add_apply]
    ring
  rw [hv, hq (fun i => (f i : ℂ)) fun i => (f i : ℂ),
    hq (fun i => (D.f i : ℂ)) fun i => (D.f i : ℂ)]
  have : (fun j => (f j : ℂ) - D.f j) = (fun j => (f j : ℂ)) - fun j => (D.f j : ℂ) := rfl
  rw [this, Matrix.mulVec_sub, neg_dotProduct, dotProduct_sub, add_dotProduct, add_dotProduct,
    hs (fun j => (D.f j : ℂ)) fun j => (f j : ℂ)]
  ring

/-- A constant in degree `2` of the exponent multiplies the formal Gaussian integral by an
exponential. -/
theorem mk_gaussianAverage_exp_add (P : Matrix ι ι ℂ) {E : PowerSeries (MvPolynomial ι ℂ)}
    (hE : PowerSeries.constantCoeff E = 0) (c : ℂ) :
    PowerSeries.mk (fun n => MvPolynomial.gaussianAverage P (PowerSeries.coeff (2 * n)
        ((PowerSeries.exp ℚ).subst (E + PowerSeries.C (MvPolynomial.C c) * PowerSeries.X ^ 2)))) =
      PowerSeries.rescale c (PowerSeries.exp ℂ) * PowerSeries.mk fun n =>
        MvPolynomial.gaussianAverage P
          (PowerSeries.coeff (2 * n) ((PowerSeries.exp ℚ).subst E)) := by
  set K : PowerSeries (MvPolynomial ι ℂ) := PowerSeries.C (MvPolynomial.C c) * PowerSeries.X ^ 2
    with hK
  have hK0 : PowerSeries.constantCoeff K = 0 := by simp [hK]
  have hc (m : ℕ) : PowerSeries.coeff m ((PowerSeries.exp ℚ).subst K) =
      ∑ j ∈ range (m + 1), if m = 2 * j then MvPolynomial.C (c ^ j / (j ! : ℂ)) else 0 := by
    rw [NeumannZagierDatum.ConjugateSeries.coeff_exp_subst _ hK0]
    refine sum_congr rfl fun j _ => ?_
    rw [hK, mul_pow, ← pow_mul, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs
    · rw [← map_pow, mul_one, Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ ℂ,
        MvPolynomial.algebraMap_eq, ← map_mul]
      simp [div_eq_inv_mul]
    · simp
  have hsum (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → MvPolynomial ι ℂ) :
      MvPolynomial.gaussianAverage P (∑ p ∈ s, g p) =
        ∑ p ∈ s, MvPolynomial.gaussianAverage P (g p) :=
    map_sum (AddMonoidHom.mk' (MvPolynomial.gaussianAverage P)
      (NeumannZagierDatum.ConjugateSeries.gaussianAverage_add P)) g s
  ext n
  rw [PowerSeries.coeff_mk, exp_subst_add hE hK0, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    hsum]
  refine (sum_of_injOn (fun p => (2 * p.2, 2 * p.1)) (fun p _ q _ hpq => ?_) (fun p hp => ?_)
    (fun p hp hp' => ?_) fun p _ => ?_).symm
  · simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) (by omega)
  · have := mem_antidiagonal.1 (mem_coe.1 hp)
    exact mem_coe.2 (mem_antidiagonal.2 (by simp only; omega))
  · have h2 := mem_antidiagonal.1 hp
    rw [hc, sum_eq_zero fun j _ => if_neg fun hj => hp' ⟨(j, n - j), ?_, ?_⟩]
    · simpa using hsum ∅ 0
    · exact mem_coe.2 (mem_antidiagonal.2 (by simp only; omega))
    · exact Prod.ext (by simp only; omega) hj.symm
  · rw [hc, sum_eq_single p.1 (fun j _ hj => if_neg (by omega)) (fun h => by simp at h; omega),
      if_pos rfl, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, mul_comm (PowerSeries.coeff _ _),
      NeumannZagierDatum.ConjugateSeries.gaussianAverage_C_mul]
    simp [div_eq_mul_inv]

/-- **The perturbative series** changes by one factor `exp (n ħ / 24)`. -/
theorem normalisedSeries_withFlattening (hB : D.B.det ≠ 0) (n : ℤ) :
    (withFlattening D h).normalisedSeries n =
      D.normalisedSeries (n - 3 * ∑ j, (f j + D.f j) * (f'' j - D.f'' j)) := by
  set k : ℤ := ∑ j, (f j + D.f j) * (f'' j - D.f'' j) with hk
  have hE : (withFlattening D h).exponentSeries = D.exponentSeries +
      PowerSeries.C (MvPolynomial.C (((-3 * k : ℤ) : ℂ) / 24)) * PowerSeries.X ^ 2 := by
    ext1 m
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rcases eq_or_ne m 2 with rfl | hm
    · have hq : MvPolynomial.C ((∑ i, ∑ j, (f i : ℂ) * D.quadraticMatrix i j * (f j : ℂ)) / 8) =
          MvPolynomial.C ((∑ i, ∑ j, (D.f i : ℂ) * D.quadraticMatrix i j * (D.f j : ℂ)) / 8) +
            (MvPolynomial.C (((-3 * k : ℤ) : ℂ) / 24) : MvPolynomial ι ℂ) := by
        rw [quadraticMatrix_flattening D h hB, ← hk, ← map_add]
        congr 1
        push_cast
        ring
      simp only [NeumannZagierDatum.exponentSeries, PowerSeries.coeff_mk, if_neg two_ne_zero,
        if_true, mul_one, add_assoc, ← hq]
      rfl
    · simp only [NeumannZagierDatum.exponentSeries, PowerSeries.coeff_mk, if_neg hm, mul_zero,
        add_zero]
      rfl
  have hP : (withFlattening D h).perturbativeSeries =
      PowerSeries.rescale (((-3 * k : ℤ) : ℂ) / 24) (PowerSeries.exp ℂ) * D.perturbativeSeries := by
    rw [NeumannZagierDatum.perturbativeSeries, hE]
    exact mk_gaussianAverage_exp_add _
      (NeumannZagierDatum.ConjugateSeries.constantCoeff_exponentSeries D) _
  rw [NeumannZagierDatum.normalisedSeries, NeumannZagierDatum.normalisedSeries, hP, ← mul_assoc,
    PowerSeries.exp_mul_exp_eq_exp_add]
  congr 3
  push_cast
  ring

end Supplements.NeumannZagierDatum

end
