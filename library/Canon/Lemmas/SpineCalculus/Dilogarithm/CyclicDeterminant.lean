/-
Determinants of circulant matrices of cyclic quantum dilogarithms.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Fourier

/-!
# Determinants of circulants of cyclic dilogarithms

On the curve `u ^ N + v ^ N = 1` the circulant matrices `ω (i - j)` and
`ω (i - j) ζ ^ ((i - j) ^ 2 / 2)` reduce column by column to Vandermonde determinants of roots of
unity, the second to the Fourier determinant, whose exact value is found here.  This evaluates
the constants of the pentagon identity and of the Gaussian Fourier transform.

## Main results

* `SpineCalculus.Dilogarithm.exists_det_circulant`: the determinant of `ω (i - j)`.
* `SpineCalculus.Dilogarithm.det_fourier`: the exact Fourier determinant.
* `SpineCalculus.Dilogarithm.det_circulant_gauss`: that of the twisted circulant.
* `SpineCalculus.Dilogarithm.gaussFourier_constant`: the constant of the Fourier transform.
-/

noncomputable section

open Finset QuantumHyperbolic

namespace SpineCalculus.Dilogarithm

variable {N : ℕ} [NeZero N] {u v : ℂ}

/-- The product over the triangle `d < m < n` gathers the value at `d + 1` with its
multiplicity. -/
theorem prod_range_triangle {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ m ∈ range n, ∏ d ∈ range m, f (d + 1) = ∏ k ∈ range n, f (n - k) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, prod_range_succ' (fun k => f (n + 1 - k) ^ k), pow_zero, mul_one,
      ← prod_range_reflect (fun d => f (d + 1)) n, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show n - 1 - k + 1 = n - k by omega, show n + 1 - (k + 1) = n - k by omega, pow_succ]

/-- A product over the representatives is the product over the residues. -/
theorem prod_range_eq_prod_zmod (f : ℕ → ℂ) :
    ∏ i ∈ range N, f i = ∏ n : ZMod N, f n.val := by
  rw [← (residueEquiv N).prod_comp, ← Fin.prod_univ_eq_prod_range f]
  exact prod_congr rfl fun i _ => congrArg f (ZMod.val_cast_of_lt i.2).symm

/-- The powers `f ^ a` over the representatives `a` multiply to `f ^ (p N)`. -/
theorem prod_pow_val (hN : Odd N) (f : ℂ) : ∏ a : ZMod N, f ^ a.val = f ^ (N / 2 * N) := by
  rw [prod_pow_eq_pow_sum, sum_val hN]

/-- The Newton products at distinct points have the Vandermonde determinant. -/
theorem det_newton (a : ℕ → ℂ) (x : ZMod N → ℂ) :
    (Matrix.of fun i j : ZMod N => ∏ l ∈ range j.val, (x i - a l)).det =
      (Matrix.vandermonde fun i : Fin N => x (i : ℕ)).det := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _
      (fun j => ∏ l ∈ range (j : ℕ), (Polynomial.X - Polynomial.C (a l)))
      (fun j => by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
        simp)
      (fun j => Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _),
    ← Matrix.det_submatrix_equiv_self (residueEquiv N)]
  congr 1
  ext i j
  simp [Polynomial.eval_prod, residueEquiv, ZMod.val_cast_of_lt j.2]

/-- The determinant of the circulant of `ω`, up to a non-zero number which depends on `N`
alone. -/
theorem exists_det_circulant (hN : Odd N) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ {u v : ℂ}, u ^ N + v ^ N = 1 → u ≠ 0 → v ≠ 0 →
      (Matrix.of fun i j => omega N u v 1 (i - j)).det * v ^ (N / 2 * N) =
        (∏ n, omega N u v 1 n) * (-u) ^ (N / 2 * N) * κ := by
  refine ⟨(∏ j : ZMod N, ∏ l ∈ range j.val, chi N (-(l : ℕ))) *
    (Matrix.vandermonde fun i : Fin N => chi N (i : ℕ)).det, ?_, ?_⟩
  · refine mul_ne_zero (prod_ne_zero_iff.2 fun j _ => prod_ne_zero_iff.2 fun l _ => chi_ne_zero _)
      (Matrix.det_vandermonde_ne_zero_iff.2 ?_)
    exact (ZMod.injective_stdAddChar (N := N)).comp fun i j h => (residueEquiv N).injective h
  intro u v hc hu hv
  rw [← prod_pow_val hN v, mul_comm, ← Matrix.det_mul_row]
  have e : ∀ i j : ZMod N, v ^ j.val * omega N u v 1 (i - j) =
      omega N u v 1 i * ((∏ l ∈ range j.val, (-u * chi N (-(l : ℕ)))) *
        ∏ l ∈ range j.val, (chi N i - chi N (l : ℕ) / u)) := fun i j => by
    have h := omega_sub_natCast hc hv i j.val
    rw [ZMod.natCast_zmod_val] at h
    refine mul_right_cancel₀ (chi_ne_zero (-(i * j))) ?_
    rw [mul_comm (v ^ j.val), h, mul_assoc, ← prod_mul_distrib,
      show chi N (-(i * j)) = ∏ _l ∈ range j.val, chi N (-i) by
        rw [prod_const, card_range, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
          ZMod.natCast_zmod_val, mul_neg, mul_comm],
      ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun l _ => ?_)
    have hl : chi N (-(l : ℕ) : ZMod N) * chi N (l : ℕ) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    have hi : chi N i * chi N (-i) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    field_simp
    linear_combination u * chi N (-(l : ℕ) : ZMod N) * hi - chi N (-i) * hl
  simp only [Matrix.of_apply, e]
  refine (Matrix.det_mul_column (fun i => omega N u v 1 i) (Matrix.of fun i j : ZMod N =>
      (∏ l ∈ range j.val, (-u * chi N (-(l : ℕ)))) *
        ∏ l ∈ range j.val, (chi N i - chi N (l : ℕ) / u))).trans ?_
  erw [Matrix.det_mul_row (fun j : ZMod N => ∏ l ∈ range j.val, (-u * chi N (-(l : ℕ))))
      (Matrix.of fun i j : ZMod N => ∏ l ∈ range j.val, (chi N i - chi N (l : ℕ) / u))]
  rw [det_newton (fun l => chi N (l : ℕ) / u)]
  simp only [prod_mul_distrib, prod_const, card_range, prod_pow_val hN]
  ring

/-- The exact value of the Fourier determinant. -/
theorem det_fourier (hN : Odd N) :
    (fourier N).det = (-1) ^ (N / 2) * chi N (-2 * squareSum N) * weightedProd N 1 := by
  have hV : (fourier N).det =
      (Matrix.vandermonde fun i : Fin N => chi N (-((i : ℕ) : ZMod N))).det := by
    rw [← Matrix.det_submatrix_equiv_self (residueEquiv N) (fourier N)]
    congr 1
    ext i j
    simp only [Matrix.vandermonde_apply, Matrix.submatrix_apply, fourier, Matrix.of_apply,
      residueEquiv, Equiv.coe_fn_mk, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    ring_nf
  have inner : ∀ j : Fin N,
      ∏ i ∈ Iio j, (chi N (-((j : ℕ) : ZMod N)) - chi N (-((i : ℕ) : ZMod N))) =
      chi N (-((j : ℕ) : ZMod N)) ^ (j : ℕ) *
        ∏ d ∈ range (j : ℕ), (1 - chi N ((d + 1 : ℕ) : ZMod N)) := by
    intro j
    refine (prod_map (Iio j) Fin.valEmbedding
      (fun i : ℕ => chi N (-((j : ℕ) : ZMod N)) - chi N (-(i : ZMod N)))).symm.trans ?_
    rw [Fin.map_valEmbedding_Iio, Nat.Iio_eq_range,
      ← prod_range_reflect (fun d => (1 - chi N ((d + 1 : ℕ) : ZMod N))) (j : ℕ)]
    conv_rhs =>
      arg 1
      rw [show chi N (-((j : ℕ) : ZMod N)) ^ (j : ℕ) =
        ∏ _i ∈ range (j : ℕ), chi N (-((j : ℕ) : ZMod N)) by simp]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show (j : ℕ) - 1 - i + 1 = (j : ℕ) - i by omega, Nat.cast_sub hi.le, mul_sub,
      mul_one, ← AddChar.map_add_eq_mul]
    ring_nf
  have sq : ∏ n : ZMod N, chi N (-n) ^ n.val = chi N (-1 * squareSum N) := by
    rw [neg_one_mul, AddChar.map_neg_eq_inv, ← prod_chi_pow_val, ← Finset.prod_inv_distrib]
    exact prod_congr rfl fun n _ => by rw [AddChar.map_neg_eq_inv, inv_pow]
  have tri : ∏ m ∈ range N, ∏ d ∈ range m, (1 - chi N ((d + 1 : ℕ) : ZMod N)) =
      coweightedProd N (1 : ℂ) := by
    rw [prod_range_triangle (fun d => 1 - chi N (d : ℕ)) N, prod_range_eq_prod_zmod,
      coweightedProd]
    refine Fintype.prod_equiv (Equiv.neg _) _ _ fun a => ?_
    simp [Nat.cast_sub a.val_lt.le]
  have refl1 : coweightedProd N (1 : ℂ) =
      (-1) ^ (N / 2) * chi N (-1 * squareSum N) * weightedProd N 1 := by
    have h := weightedProd_inv hN (x := 1) one_ne_zero
    simp only [inv_one, one_pow, mul_one] at h
    have e : chi N (-1 * squareSum N) * chi N (squareSum N) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_one_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    have e2 : ((-1 : ℂ) ^ (N / 2)) * (-1) ^ (N / 2) = 1 := by
      rw [← mul_pow]; norm_num
    rw [h]
    linear_combination (-coweightedProd N (1 : ℂ) * (-1) ^ (N / 2) * (-1) ^ (N / 2)) * e -
      coweightedProd N (1 : ℂ) * e2
  rw [hV, Matrix.det_vandermonde, prod_comm' (t' := univ) (s' := fun j => Iio j) (by simp),
    prod_congr rfl fun j _ => inner j,
    Fin.prod_univ_eq_prod_range (fun j => chi N (-(j : ZMod N)) ^ j *
      ∏ d ∈ range j, (1 - chi N ((d + 1 : ℕ) : ZMod N))),
    prod_mul_distrib, tri, prod_range_eq_prod_zmod]
  simp only [ZMod.natCast_zmod_val]
  rw [sq, refl1, show (-2 : ZMod N) * squareSum N = -1 * squareSum N + -1 * squareSum N by ring,
    AddChar.map_add_eq_mul]
  ring

/-- The determinant of the circulant of `ω` twisted by a Gaussian. -/
theorem det_circulant_gauss (hN : Odd N) (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) :
    (Matrix.of fun i j => omega N u v 1 (i - j) * chi N (half N * (i - j) ^ 2)).det *
        v ^ (N / 2 * N) =
      (∏ n, omega N u v 1 n) * ((-1) ^ (N / 2) * chi N (-squareSum N) * weightedProd N 1) := by
  have sum : ∏ n : ZMod N, chi N (half N * n ^ 2) = chi N (half N * squareSum N) := by
    rw [squareSum, mul_sum]
    induction (univ : Finset (ZMod N)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [prod_cons, sum_cons, AddChar.map_add_eq_mul, ih]
  have e : (Matrix.of fun i j => omega N u v 1 (i - j) * chi N (half N * (i - j) ^ 2)) =
      Matrix.of fun i j : ZMod N => chi N (half N * i ^ 2) * (chi N (half N * j ^ 2) *
        (omega N u v 1 (i - j) * chi N (-(i * j)))) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [show half N * (i - j) ^ 2 = half N * i ^ 2 + (half N * j ^ 2 + -(i * j)) by
      linear_combination (-(i * j)) * half_mul_two hN, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul]
    ring
  rw [e]
  erw [Matrix.det_mul_column, Matrix.det_mul_row]
  have h := det_omega_fourier hN hc hv
  rw [det_fourier hN] at h
  rw [sum, show Matrix.det (fun i j : ZMod N => omega N u v 1 (i - j) * chi N (-(i * j))) =
    (Matrix.of fun i j : ZMod N => omega N u v 1 (i - j) * chi N (-(i * j))).det from rfl]
  have e2 : chi N (half N * squareSum N) * chi N (half N * squareSum N) *
      chi N (-2 * squareSum N) = chi N (-squareSum N) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    exact congrArg _ (by linear_combination squareSum N * half_mul_two hN)
  linear_combination (chi N (half N * squareSum N) * chi N (half N * squareSum N)) * h +
    ((∏ n, omega N u v 1 n) * (-1) ^ (N / 2) * weightedProd N 1) * e2

open Matrix in
/-- The constant of the transform, up to an `N`-th root of unity: with `t = -u / v` and
`w = 1 / v` it is determined by the identity `(-w) ^ p g (1) h (1 / u) h (1 / t) C = N [t]`. -/
theorem gaussFourier_constant (hN : Odd N) (hc : u ^ N + v ^ N = 1) (hu : u ≠ 0) (hv : v ≠ 0) :
    RootEq N ((-1) ^ (N / 2) * (v⁻¹ ^ (N / 2) * (dilogG N 1 / N) * dilogH N u⁻¹ *
        dilogH N (-u / v)⁻¹ *
      (gaussFourier N u v 0 * omega N (-u / v * chi N (-1)) v⁻¹ 1 (half N))))
      (geomMean N (-u / v)) := by
  set C := gaussFourier N u v 0 * omega N (-u / v * chi N (-1)) v⁻¹ 1 (half N) with hC
  set t := -u / v with ht
  set w := v⁻¹ with hw
  have hc' : t ^ N + w ^ N = 1 := curve_dual hN hc hv
  have hw0 : w ≠ 0 := inv_ne_zero hv
  have ht0 : t ≠ 0 := div_ne_zero (neg_ne_zero.2 hu) hv
  have hcs : (t * chi N (-1)) ^ N + w ^ N = 1 := curve_shift hc'
  set Pu := coweightedProd N u
  set Pt := coweightedProd N t
  set Ps := coweightedProd N (t * chi N (-1))
  set G := ∑ k ∈ range N, t ^ k with hG
  set S := squareSum N
  set D := (fourier N).det with hD
  have hgeo : G * (1 - t) = w ^ N := by
    linear_combination mul_neg_geom_sum t N - hc'
  have hPu : Pu ≠ 0 := fun h => by
    have := prod_omega_mul_coweightedProd hN hc hv
    rw [show coweightedProd N u = 0 from h, mul_zero] at this
    exact pow_ne_zero _ hv this.symm
  have hPs : Ps ≠ 0 := fun h => by
    have := prod_omega_mul_coweightedProd hN hcs hw0
    rw [show coweightedProd N (t * chi N (-1)) = 0 from h, mul_zero] at this
    exact pow_ne_zero _ hw0 this.symm
  have hprod : C ^ N * (Pu * Ps) = chi N (half N * S) * chi N S * D * w ^ (N / 2 * N) := by
    have e : C ^ N = ∏ k : ZMod N, gaussFourier N u v k * chi N (half N * k ^ 2) *
        omega N (t * chi N (-1)) w 1 (half N - k) := by
      rw [prod_congr rfl fun k _ => gaussFourier_mul_omega hN hc hv k, prod_const, card_univ,
        ZMod.card]
    have e1 : ∏ k : ZMod N, chi N (half N * k ^ 2) = chi N (half N * S) := by
      rw [show S = ∑ a : ZMod N, a ^ 2 from rfl, mul_sum]
      induction (univ : Finset (ZMod N)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [prod_cons, sum_cons, AddChar.map_add_eq_mul, ih]
    have e2 : ∏ k : ZMod N, omega N (t * chi N (-1)) w 1 (half N - k) =
        ∏ k : ZMod N, omega N (t * chi N (-1)) w 1 k :=
      Fintype.prod_equiv (Equiv.subLeft (half N)) _ _ fun k => rfl
    have e3 : (∏ k : ZMod N, gaussFourier N u v k) =
        chi N (half N * S) * chi N (half N * S) *
          (of fun i j : ZMod N => omega N u v 1 (i - j) * chi N (-(i * j))).det := by
      have hcirc : circulant (fun n => omega N u v 1 n * chi N (half N * n ^ 2)) =
          of fun i j : ZMod N => chi N (half N * i ^ 2) * (chi N (half N * j ^ 2) *
            (omega N u v 1 (i - j) * chi N (-(i * j)))) := by
        ext i j
        simp only [circulant_apply, of_apply]
        rw [show half N * (i - j) ^ 2 = half N * i ^ 2 + (half N * j ^ 2 + -(i * j)) by
          linear_combination (-(i * j)) * half_mul_two hN, AddChar.map_add_eq_mul,
          AddChar.map_add_eq_mul]
        ring
      have hd := det_circulant_eq_prod hN fun n => omega N u v 1 n * chi N (half N * n ^ 2)
      rw [hcirc] at hd
      erw [det_mul_column, det_mul_row] at hd
      rw [e1] at hd
      rw [mul_assoc]
      refine Eq.trans ?_ hd.symm
      refine prod_congr rfl fun k _ => sum_congr rfl fun n _ => ?_
      rw [AddChar.map_add_eq_mul, mul_comm k n]
      ring
    have e4 := det_omega_fourier hN hc hv
    have e5 := prod_omega_mul_coweightedProd hN hc hv
    have e6 := prod_omega_mul_coweightedProd hN hcs hw0
    have e7 : chi N (half N * S) * chi N (half N * S) = chi N S := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      linear_combination S * half_mul_two hN
    rw [e, prod_mul_distrib, prod_mul_distrib, e1, e2, e3, e7]
    have hvv : v ^ (N / 2 * N) ≠ 0 := pow_ne_zero _ hv
    refine mul_right_cancel₀ hvv ?_
    linear_combination chi N S * chi N (half N * S) *
      (∏ k : ZMod N, omega N (t * chi N (-1)) w 1 k) * (Pu * Ps) * e4 +
      chi N S * chi N (half N * S) * (∏ k : ZMod N, omega N (t * chi N (-1)) w 1 k) * Ps * D * e5 +
      chi N S * chi N (half N * S) * D * v ^ (N / 2 * N) * e6
  have hH : ∀ x : ℂ, x ≠ 0 → dilogH N x⁻¹ ^ N * weightedProd N 1 =
      (-1) ^ (N / 2) * chi N S * coweightedProd N x := fun x hx => by
    have hg : weightedProd N (1 : ℂ) ≠ 0 := by
      rw [← dilogG_pow]; exact pow_ne_zero _ dilogG_one_ne_zero
    rw [dilogH_pow, div_mul_cancel₀ _ hg, weightedProd_inv hN hx, inv_inv]
    have hxx : x ^ (N / 2 * N) * x⁻¹ ^ (N / 2 * N) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    linear_combination ((-1) ^ (N / 2) * chi N S * coweightedProd N x) * hxx
  have h12 : ((-1 : ℂ) ^ (N / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hshift : Ps * G = Pt * (1 - t) ^ (N - 1) := coweightedProd_shift t
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hG0 : G ≠ 0 := fun h => by
    rw [h, zero_mul] at hgeo
    exact pow_ne_zero _ hw0 hgeo.symm
  refine rootEq_of_pow_eq (div_ne_zero hG0 hN0) ?_
  have hX : (w ^ (N / 2) * (dilogG N 1 / N) * dilogH N u⁻¹ * dilogH N t⁻¹ * C) ^ N *
      ((N : ℂ) ^ N * weightedProd N 1 * Ps) =
      chi N (half N * S) * chi N S ^ 3 * Pt * (w ^ (N / 2 * N)) ^ 2 * D := by
    have a := hH u hu
    have b := hH t ht0
    have d := div_mul_cancel₀ (weightedProd N (1 : ℂ)) (pow_ne_zero N hN0)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, div_pow, dilogG_pow, ← pow_mul]
    refine Eq.trans (b := w ^ (N / 2 * N) * weightedProd N 1 ^ 2 * dilogH N u⁻¹ ^ N *
      dilogH N t⁻¹ ^ N * C ^ N * Ps) ?_ ?_
    · linear_combination (w ^ (N / 2 * N) * dilogH N u⁻¹ ^ N * dilogH N t⁻¹ ^ N * C ^ N *
        weightedProd N 1 * Ps) * d
    refine mul_right_cancel₀ hPu ?_
    linear_combination (w ^ (N / 2 * N) * dilogH N t⁻¹ ^ N * weightedProd N 1 *
        C ^ N * Ps * Pu) * a +
      (w ^ (N / 2 * N) * ((-1) ^ (N / 2) * chi N S * Pu) * C ^ N * Ps * Pu) * b +
      (w ^ (N / 2 * N) * ((-1) ^ (N / 2)) ^ 2 * chi N S ^ 2 * Pu * Pt) * hprod +
      (w ^ (N / 2 * N) * w ^ (N / 2 * N) * chi N (half N * S) * chi N S ^ 3 * D * Pu * Pt) * h12
  have hg : weightedProd N (1 : ℂ) ≠ 0 := by
    rw [← dilogG_pow]; exact pow_ne_zero _ dilogG_one_ne_zero
  have hD' : chi N (half N * S) * chi N S ^ 3 * D = (-1) ^ (N / 2) * weightedProd N 1 := by
    rw [show D = (-1) ^ (N / 2) * chi N (-2 * S) * weightedProd N 1 from det_fourier hN]
    have e : chi N (half N * S) * chi N S ^ 3 * chi N (-2 * S) = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
        nsmul_eq_mul, Nat.cast_ofNat,
        show half N * S + 3 * S + -2 * S = half N * (3 * S) by
          linear_combination (-S) * half_mul_two hN,
        three_mul_squareSum hN, mul_zero, AddChar.map_zero_eq_one]
    linear_combination ((-1) ^ (N / 2) * weightedProd N 1) * e
  have hexp : (w ^ (N / 2 * N)) ^ 2 * Pt = G ^ N * Ps := by
    have e : (w ^ (N / 2 * N)) ^ 2 = (w ^ N) ^ (N - 1) := by
      obtain ⟨p, hp⟩ := hN
      rw [← pow_mul, ← pow_mul, show N / 2 = p by omega, show N - 1 = 2 * p by omega]
      ring_nf
    have e' : G ^ N = G ^ (N - 1) * G := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))]
    rw [e, ← hgeo, mul_pow, e']
    linear_combination -G ^ (N - 1) * hshift
  have hpow : ((-1 : ℂ) ^ (N / 2)) ^ N = (-1) ^ (N / 2) := by
    rw [← pow_mul, mul_comm, pow_mul, hN.neg_one_pow]
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero N hN0) hg) hPs) ?_
  rw [mul_pow, hpow, mul_assoc, hX, geomMean, div_pow, ← hG]
  have d := div_mul_cancel₀ (G ^ N) (pow_ne_zero N hN0)
  linear_combination ((-1) ^ (N / 2) * Pt * (w ^ (N / 2 * N)) ^ 2) * hD' +
    (((-1) ^ (N / 2)) ^ 2 * weightedProd N 1) * hexp + (G ^ N * Ps * weightedProd N 1) * h12 -
    (weightedProd N 1 * Ps) * d

end SpineCalculus.Dilogarithm

end
