import Canon.Other.Proofs.KnotPolynomial.KashaevInvariant
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.RootSums
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Rationality.Gauge

/-!
# Kashaev's R-matrix is conjugate to that of the coloured Jones polynomial

At `A = exp (π i / 2N)` and `Z = A ^ N` the crossing matrix of the `N`-dimensional module becomes,
after a discrete Fourier transform on each strand and a diagonal twist of the right one, Kashaev's
R-matrix up to the factor `-s`.

## Main results

* `Canon.Kashaev.rMatrix_mul_pairBase`
* `Canon.Kashaev.colourMatrix_mul_colourMatrix`
* `Canon.Kashaev.ite_rMatrix_mul_pairBase`
-/

noncomputable section

open Finset Matrix

namespace Canon.Kashaev

open MelvinMorton

variable (N : ℕ)

/-- The variable `A = exp (π i / 2N)`, a square root of `s`. -/
def quarterRoot : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * N : ℂ))) (Complex.exp_ne_zero _)

/-- The root of unity `q = s²`. -/
def squareRoot : ℂ := root N ^ 2

/-- The crossing weights in a variable colour at `A = exp (π i / 2N)` and `Z = A ^ N`. -/
def colourMatrix (pos : Bool) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  of fun s t =>
    if pos then colourWeight (quarterRoot N) (quarterRoot N ^ (N : ℤ)) pos s.2 s.1 t.1 t.2
    else colourWeight (quarterRoot N) (quarterRoot N ^ (N : ℤ)) pos s.1 s.2 t.2 t.1

/-- The diagonal normalisation of the transform. -/
def gaugeFactor (y : ℕ) : ℂ :=
  (-1) ^ y * (quarterRoot N : ℂ) ^ (2 * (y : ℤ) ^ 2 + y) / qPochhammer (squareRoot N) y

/-- The diagonal twist of the right strand. -/
def twistFactor (y : ℕ) : ℂ := (-1) ^ y * (quarterRoot N : ℂ) ^ (-2 * (y : ℤ))

/-- The discrete Fourier transform on one strand, with its normalisation. -/
def fourier : Matrix (Fin N) (Fin N) ℂ :=
  of fun t y => squareRoot N ^ ((t : ℤ) * ((y : ℕ) + 1)) * gaugeFactor N y

/-- The change of basis on two strands. -/
def pairBase : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  of fun s t => fourier N s.1 t.1 * fourier N s.2 t.2 * twistFactor N t.2

variable {N}

/-- The square of `A` is `s`. -/
theorem quarterRoot_sq : (quarterRoot N : ℂ) ^ (2 : ℤ) = root N := by
  rw [quarterRoot, Units.val_mk0, zpow_ofNat, ← Complex.exp_nat_mul, root]
  congr 1
  push_cast
  ring

/-- The fourth power of `A` is `q`. -/
theorem squareRoot_eq_zpow : squareRoot N = (quarterRoot N : ℂ) ^ (4 : ℤ) := by
  rw [squareRoot, ← quarterRoot_sq, ← zpow_natCast, ← zpow_mul]
  norm_num

variable [NeZero N]

/-- The `2N`-th power of `A` is `-1`. -/
theorem quarterRoot_zpow_two_mul : (quarterRoot N : ℂ) ^ (2 * (N : ℤ)) = -1 := by
  rw [zpow_mul, quarterRoot_sq, root, zpow_natCast, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N)), Complex.exp_pi_mul_I]

/-- The number `q` is a primitive `N`-th root of unity. -/
theorem isPrimitiveRoot_squareRoot : IsPrimitiveRoot (squareRoot N) N := by
  convert Complex.isPrimitiveRoot_exp N (NeZero.ne N) using 1
  rw [squareRoot, root, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

omit [NeZero N] in
/-- The residue is characterised by being small and congruent. -/
theorem residue_eq {x : ℤ} {r : ℕ} (hr : r < N) (h : (N : ℤ) ∣ x - r) : residue N x = r := by
  have : x % N = (r : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h),
      Int.emod_eq_of_lt (by omega) (by omega)]
  rw [residue, this, Int.toNat_natCast]

/-- The transform of a row of Kashaev's matrix at fixed inputs of the other side. -/
theorem sum_rMatrix_mul_zpow (c d i j : Fin N) :
    ∑ a : Fin N, ∑ b : Fin N, rMatrix N (c, d) (a, b) *
        squareRoot N ^ ((a : ℤ) * ((i : ℕ) + 1) + (b : ℤ) * ((j : ℕ) + 1)) =
      squareRoot N ^ ((c : ℤ) * ((i : ℕ) + 1) + (d : ℤ) * ((j : ℕ) + 1)) *
        rootSum (squareRoot N) N i j (residue N ((c : ℕ) - (d : ℕ))) := by
  have hq := isPrimitiveRoot_squareRoot (N := N)
  have hq0 := root_ne_zero hq
  set y := residue N ((c : ℕ) - (d : ℕ)) with hy
  have hyN : y < N := by
    have h1 := Int.emod_lt_of_pos ((c : ℕ) - (d : ℕ) : ℤ) (by have := NeZero.pos N; omega :
      (0 : ℤ) < N)
    have h2 := Int.emod_nonneg ((c : ℕ) - (d : ℕ) : ℤ) (by have := NeZero.ne N; omega :
      (N : ℤ) ≠ 0)
    rw [hy, residue]
    omega
  obtain ⟨g, hg⟩ : ∃ g : ℤ, (c : ℤ) - (d : ℕ) = y + N * g := by
    refine ⟨((c : ℕ) - (d : ℕ) : ℤ) / N, ?_⟩
    rw [hy, residue, Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := NeZero.ne N; omega)),
      Int.emod_add_mul_ediv]
  rw [rootSum, mul_sum]
  simp only [mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine (Fintype.sum_equiv (Equiv.addLeft c) _ _ fun u => ?_).symm
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (Equiv.subLeft d) _ _ fun v => ?_
  set a := Equiv.addLeft c u
  set b := Equiv.subLeft d v
  obtain ⟨e, he⟩ : ∃ e : ℤ, (a : ℤ) = c + u + N * e := ⟨-((((c : ℕ) + u) / N : ℕ) : ℤ), by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.mod_add_div ((c : ℕ) + u) N)
    simp only [Nat.cast_add, Nat.cast_mul] at h
    simp only [a, Equiv.coe_addLeft, Fin.val_add]
    linear_combination h⟩
  obtain ⟨f, hf⟩ : ∃ f : ℤ, (b : ℤ) = d - v + N * f :=
      ⟨1 - (((N - (v : ℕ) + d) / N : ℕ) : ℤ), by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.mod_add_div (N - (v : ℕ) + d) N)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub v.isLt.le] at h
    simp only [b, Equiv.subLeft_apply, Fin.val_sub]
    linear_combination h⟩
  have hu := u.isLt
  have hv := v.isLt
  have r2 : residue N ((a : ℤ) - (c : ℕ)) = u := residue_eq hu ⟨e, by rw [he]; ring⟩
  have r3 : residue N ((c : ℤ) - (d : ℕ)) = y := residue_eq hyN ⟨g, by rw [hg]; ring⟩
  have r4 : residue N ((d : ℤ) - (b : ℕ)) = v := residue_eq hv ⟨-f, by rw [hf]; ring⟩
  rw [rMatrix, Matrix.of_apply]
  simp only [r2, r3, r4]
  by_cases h : y + u + v < N
  · have r1 : residue N ((b : ℤ) - (a : ℕ) - 1) = N - 1 - y - u - v := by
      refine residue_eq (by omega) ⟨f - e - g - 1, ?_⟩
      rw [he, hf, show ((N - 1 - y - u - v : ℕ) : ℤ) = (N : ℤ) - 1 - y - u - v by omega]
      linear_combination -hg
    rw [r1, if_pos h, if_pos ⟨by omega, by omega⟩]
    have key : squareRoot N ^ ((1 : ℤ) + (c : ℕ) - (b : ℕ) +
          ((a : ℤ) - (d : ℕ)) * ((c : ℤ) - (b : ℕ))) *
        squareRoot N ^ ((a : ℤ) * ((i : ℕ) + 1) + (b : ℤ) * ((j : ℕ) + 1)) =
      squareRoot N ^ ((c : ℤ) * ((i : ℕ) + 1) + (d : ℤ) * ((j : ℕ) + 1)) *
        squareRoot N ^ ((1 : ℤ) + (y + v) + (y + u) * (y + v) + u * ((i : ℕ) + 1) -
          v * ((j : ℕ) + 1)) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
      refine zpow_eq_zpow hq ⟨(g - f) + ((g + e) * ((y : ℤ) + v) + (g - f) * ((y : ℤ) + u) +
        N * (g + e) * (g - f)) + e * ((i : ℕ) + 1) + f * ((j : ℕ) + 1), ?_⟩
      rw [he, hf, show (c : ℤ) = d + y + N * g by omega]
      ring
    rw [show (root N ^ 2) = squareRoot N from rfl]
    rw [mul_div_assoc', div_mul_eq_mul_div]
    refine congrArg₂ (· / ·) ?_ rfl
    linear_combination -(N : ℂ) * key
  · rw [if_neg h, mul_zero, if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    have r1 : residue N ((b : ℤ) - (a : ℕ) - 1) = 2 * N - 1 - y - u - v := by
      refine residue_eq (by omega) ⟨f - e - g - 2, ?_⟩
      rw [he, hf, show ((2 * N - 1 - y - u - v : ℕ) : ℤ) = 2 * (N : ℤ) - 1 - y - u - v by omega]
      linear_combination -hg
    omega

/-- A crossing weight at the root of unity, in q-Pochhammer symbols. -/
theorem colourEntry_true_eq {a b k : ℕ} (ha : a < N) (hk : k ≤ a) :
    colourEntry (quarterRoot N) (quarterRoot N ^ (N : ℤ)) true a b k =
      (-1) ^ (a + b + 1 + k) *
        (quarterRoot N : ℂ) ^ ((2 : ℤ) * (a + b + 1) + 4 * a * b + 2 * k * ((k : ℤ) - 1) -
          2 * k * ((a : ℤ) - k) - 2 * a * k) *
        (qPochhammer (squareRoot N) a ^ 2 /
          (qPochhammer (squareRoot N) k * qPochhammer (squareRoot N) (a - k) ^ 2)) := by
  have hq := isPrimitiveRoot_squareRoot (N := N)
  set A := (quarterRoot N : ℂ) with hA
  have hA0 : A ≠ 0 := (quarterRoot N).ne_zero
  have hlow : ∀ r ∈ range k, loweringFactor (quarterRoot N) (quarterRoot N ^ (N : ℤ)) true a r =
      -1 * A ^ (2 * ((r : ℤ) - a)) * (1 - squareRoot N ^ (a - r)) := fun r hr => by
    rw [loweringFactor, ← zpow_mul, ← zpow_mul, squareRoot_eq_zpow, ← zpow_natCast _ (a - r),
      ← zpow_mul, Nat.cast_sub (by have := mem_range.1 hr; omega)]
    simp only [if_true, Units.val_mul, Units.val_zpow_eq_zpow_val, ← hA]
    have h2 := quarterRoot_zpow_two_mul (N := N)
    have h2' : A ^ ((N : ℤ) * -2) = -1 := by
      rw [show (N : ℤ) * -2 = -(2 * N) by ring, zpow_neg, h2]; norm_num
    rw [show (N : ℤ) * 2 = 2 * N by ring, h2, h2',
      show A ^ (-(2 * ((r : ℤ) - a))) = A ^ (2 * ((r : ℤ) - a)) * A ^ ((4 : ℤ) * ((a : ℤ) - r)) by
        rw [← zpow_add₀ hA0]; congr 1; ring]
    ring
  have hsplit := qPochhammer_add (squareRoot N) (a - k) k
  rw [Nat.sub_add_cancel hk] at hsplit
  have hrefl : ∏ r ∈ range k, (1 - squareRoot N ^ (a - r)) =
      ∏ r ∈ range k, (1 - squareRoot N ^ (a - k + r + 1)) := by
    rw [← prod_range_reflect (fun r => 1 - squareRoot N ^ (a - k + r + 1))]
    refine prod_congr rfl fun r hr => ?_
    have := mem_range.1 hr
    congr 2
    omega
  have hexp : ∀ n : ℕ, ∑ r ∈ range n, (2 * ((r : ℤ) - a)) = n * ((n : ℤ) - 1) - 2 * a * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hprod : ∏ r ∈ range k, A ^ (2 * ((r : ℤ) - a)) = A ^ ((k : ℤ) * (k - 1) - 2 * a * k) := by
    rw [← hexp k]
    simp only [hA, ← Units.val_zpow_eq_zpow_val]
    exact prod_val_zpow _ _ _
  rw [colourEntry, leadingUnit, prod_congr rfl hlow, prod_mul_distrib, prod_mul_distrib,
    prod_const, card_range, hrefl, hprod, qBinom_sq_eq_gaussian, entryShift]
  simp only [if_true, Units.val_mul, Units.val_zpow_eq_zpow_val, ← hA]
  have hg := gaussian_mul_qPochhammer (squareRoot N) a k hk
  have hk0 := qPochhammer_ne_zero hq (show k < N by omega)
  have hj0 := qPochhammer_ne_zero hq (show a - k < N by omega)
  have hlead : ((A ^ (N : ℤ)) ^ (-2 : ℤ)) ^ ((a : ℤ) + b + 1) = (-1) ^ (a + b + 1) := by
    rw [show (A ^ (N : ℤ)) ^ (-2 : ℤ) = -1 by
      rw [← zpow_mul, show (N : ℤ) * -2 = -(2 * N) by ring, zpow_neg, quarterRoot_zpow_two_mul,
        inv_neg_one], show ((a : ℤ) + b + 1) = ((a + b + 1 : ℕ) : ℤ) by push_cast; rfl,
            zpow_natCast]
  have hA2 : A ^ ((2 : ℤ) * (a + b + 1) + 4 * a * b + k * ((k : ℤ) - 1)) *
      A ^ (-2 * (k : ℤ) * ((a : ℤ) - k)) * A ^ ((k : ℤ) * (k - 1) - 2 * a * k) =
      A ^ ((2 : ℤ) * (a + b + 1) + 4 * a * b + 2 * k * ((k : ℤ) - 1) -
          2 * k * ((a : ℤ) - k) - 2 * a * k) := by
    rw [← zpow_add₀ hA0, ← zpow_add₀ hA0]
    congr 1
    ring
  have h4 : A ^ 4 = squareRoot N := by rw [squareRoot_eq_zpow, ← zpow_natCast]; rfl
  have hgP : gaussian (squareRoot N) a k * qPochhammer (squareRoot N) k =
      ∏ r ∈ range k, (1 - squareRoot N ^ (a - k + r + 1)) :=
    mul_right_cancel₀ hj0 (by linear_combination hg + hsplit)
  rw [hlead, ← hA2, pow_add _ _ k, hsplit]
  simp only [zpow_ofNat, h4]
  generalize ∏ r ∈ range k, (1 - squareRoot N ^ (a - k + r + 1)) = P at hgP ⊢
  field_simp
  linear_combination P * hgP

/-- Kashaev's matrix is conjugate to the crossing matrix in the variable colour. -/
theorem rMatrix_mul_pairBase :
    rMatrix N * pairBase N = (-root N) • (pairBase N * colourMatrix N true) := by
  ext ⟨c, d⟩ ⟨i, j⟩
  have hq := isPrimitiveRoot_squareRoot (N := N)
  have hq0 := root_ne_zero hq
  have hA0 : (quarterRoot N : ℂ) ≠ 0 := (quarterRoot N).ne_zero
  set y := residue N ((c : ℕ) - (d : ℕ)) with hy
  have hyN : y < N := by
    have h1 := Int.emod_lt_of_pos ((c : ℕ) - (d : ℕ) : ℤ) (by have := NeZero.pos N; omega :
      (0 : ℤ) < N)
    have h2 := Int.emod_nonneg ((c : ℕ) - (d : ℕ) : ℤ) (by have := NeZero.ne N; omega :
      (N : ℤ) ≠ 0)
    rw [hy, residue]
    omega
  calc (rMatrix N * pairBase N) (c, d) (i, j)
      = gaugeFactor N i * gaugeFactor N j * twistFactor N j *
          ∑ a : Fin N, ∑ b : Fin N, rMatrix N (c, d) (a, b) *
            squareRoot N ^ ((a : ℤ) * ((i : ℕ) + 1) + (b : ℤ) * ((j : ℕ) + 1)) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [mul_sum, pairBase, fourier, Matrix.of_apply, zpow_add₀ hq0]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ = gaugeFactor N i * gaugeFactor N j * twistFactor N j *
          (squareRoot N ^ ((c : ℤ) * ((i : ℕ) + 1) + (d : ℤ) * ((j : ℕ) + 1)) *
            ∑ k ∈ range N, rootCoeff (squareRoot N) N i j k *
              squareRoot N ^ ((((j : ℕ) : ℤ) - (i : ℕ) + k) * y)) := by
        rw [sum_rMatrix_mul_zpow, rootSum_eq hq i.isLt j.isLt hyN]
    _ = _ := ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, mul_sum, mul_sum, mul_sum,
    ← sum_filter_of_ne (s := range N) (p := fun k => k ≤ (i : ℕ) ∧ (j : ℕ) + k < N) (fun k _ h => by
      by_contra hc
      exact h (by rw [rootCoeff, if_neg hc, zero_mul, mul_zero, mul_zero])),
    ← sum_filter_of_ne (s := (univ : Finset (Fin N × Fin N)))
      (p := fun x => (j : ℕ) ≤ x.1 ∧ (j : ℕ) + i = x.1 + x.2) (fun x _ h => by
      by_contra hc
      exact h (by simp only [colourMatrix, colourWeight, Matrix.of_apply,
          if_true]; rw [if_neg hc]; simp))]
  refine sum_bij'
    (fun k hk => (⟨(j : ℕ) + k, (mem_filter.1 hk).2.2⟩,
      ⟨(i : ℕ) - k, by omega⟩))
    (fun x _ => (x.1 : ℕ) - j) (fun k hk => ?_) (fun x hx => ?_) (fun k _ => by simp)
    (fun x hx => ?_) fun k hk => ?_
  · simp only [mem_filter, mem_univ, true_and] at hk ⊢
    omega
  · simp only [mem_filter, mem_univ, true_and, mem_range] at hx ⊢
    omega
  · simp only [mem_filter, mem_univ, true_and] at hx
    exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
  simp only [mem_filter, mem_range] at hk
  obtain ⟨-, hki, hjk⟩ := hk
  have hi := i.isLt
  simp only [colourMatrix, pairBase, fourier, Matrix.of_apply, if_true]
  rw [colourWeight, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
    colourEntry_true_eq hjk (by omega), Nat.add_sub_cancel, rootCoeff, if_pos ⟨hki, hjk⟩]
  have hphase : squareRoot N ^ ((c : ℤ) * ((i : ℕ) + 1) + (d : ℤ) * ((j : ℕ) + 1)) *
      squareRoot N ^ ((((j : ℕ) : ℤ) - (i : ℕ) + k) * y) =
      squareRoot N ^ ((c : ℤ) * (((j : ℕ) + k : ℕ) + 1)) *
        squareRoot N ^ ((d : ℤ) * (((i : ℕ) - k : ℕ) + 1)) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
    refine zpow_eq_zpow hq ?_
    obtain ⟨g, hg⟩ : (N : ℤ) ∣ (c : ℤ) - (d : ℕ) - y := by
      rw [hy, residue, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      exact Int.dvd_self_sub_emod
    exact ⟨-g * (((j : ℕ) : ℤ) - (i : ℕ) + k), by
      push_cast [Nat.cast_sub hki]
      linear_combination (((i : ℕ) : ℤ) - (j : ℕ) - k) * hg⟩
  have hsign : (-1 : ℂ) ^ (i : ℕ) * (-1) ^ (j : ℕ) * (-1) ^ (j : ℕ) =
      (-1) ^ ((j : ℕ) + k) * (-1) ^ ((i : ℕ) - k) * (-1) ^ ((i : ℕ) - k) *
        (-1) ^ ((j : ℕ) + k + ((i : ℕ) - k) + 1 + k) * -1 := by
    have key : ∀ m n : ℕ, m % 2 = n % 2 → (-1 : ℂ) ^ m = (-1) ^ n := fun m n h => by
      rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]
    simp only [← pow_add]
    rw [← pow_succ]
    exact key _ _ (by omega)
  have hexp : (quarterRoot N : ℂ) ^ (2 * ((i : ℕ) : ℤ) ^ 2 + (i : ℕ)) *
      (quarterRoot N : ℂ) ^ (2 * ((j : ℕ) : ℤ) ^ 2 + (j : ℕ)) *
      (quarterRoot N : ℂ) ^ (-2 * ((j : ℕ) : ℤ)) *
      squareRoot N ^ ((1 : ℤ) + (i : ℕ) * (j : ℕ) + (j : ℕ) - (j : ℕ) * k) =
      root N * ((quarterRoot N : ℂ) ^ (2 * (((j : ℕ) + k : ℕ) : ℤ) ^ 2 + ((j : ℕ) + k : ℕ)) *
      (quarterRoot N : ℂ) ^ (2 * (((i : ℕ) - k : ℕ) : ℤ) ^ 2 + ((i : ℕ) - k : ℕ)) *
      (quarterRoot N : ℂ) ^ (-2 * (((i : ℕ) - k : ℕ) : ℤ)) *
      (quarterRoot N : ℂ) ^ ((2 : ℤ) * (((j : ℕ) + k : ℕ) + ((i : ℕ) - k : ℕ) + 1) +
        4 * ((j : ℕ) + k : ℕ) * ((i : ℕ) - k : ℕ) + 2 * k * ((k : ℤ) - 1) -
        2 * k * ((((j : ℕ) + k : ℕ) : ℤ) - k) - 2 * ((j : ℕ) + k : ℕ) * k)) := by
    rw [← quarterRoot_sq, squareRoot_eq_zpow, ← zpow_mul]
    simp only [← zpow_add₀ hA0]
    congr 1
    push_cast [Nat.cast_sub hki]
    ring
  have h1 := qPochhammer_ne_zero hq hi
  have h2 := qPochhammer_ne_zero hq j.isLt
  have h3 := qPochhammer_ne_zero hq (show k < N by omega)
  have h4 := qPochhammer_ne_zero hq hjk
  have h5 := qPochhammer_ne_zero hq (show (i : ℕ) - k < N by omega)
  simp only [gaugeFactor, twistFactor]
  calc _ = ((-1 : ℂ) ^ (i : ℕ) * (-1) ^ (j : ℕ) * (-1) ^ (j : ℕ)) *
        ((quarterRoot N : ℂ) ^ (2 * ((i : ℕ) : ℤ) ^ 2 + (i : ℕ)) *
          (quarterRoot N : ℂ) ^ (2 * ((j : ℕ) : ℤ) ^ 2 + (j : ℕ)) *
          (quarterRoot N : ℂ) ^ (-2 * ((j : ℕ) : ℤ)) *
          squareRoot N ^ ((1 : ℤ) + (i : ℕ) * (j : ℕ) + (j : ℕ) - (j : ℕ) * k)) *
        (squareRoot N ^ ((c : ℤ) * ((i : ℕ) + 1) + (d : ℤ) * ((j : ℕ) + 1)) *
          squareRoot N ^ ((((j : ℕ) : ℤ) - (i : ℕ) + k) * y)) *
        (qPochhammer (squareRoot N) ((j : ℕ) + k) /
          (qPochhammer (squareRoot N) j ^ 2 * qPochhammer (squareRoot N) k *
            qPochhammer (squareRoot N) ((i : ℕ) - k))) := by
        field_simp
    _ = _ := by
        rw [hsign, hexp, hphase]
        field_simp

/-- The matrices of a crossing and of its mirror are inverse at the root of unity. -/
theorem colourMatrix_mul_colourMatrix :
    colourMatrix N true * colourMatrix N false = 1 := by
  have hq := isPrimitiveRoot_squareRoot (N := N)
  have hA0 : (quarterRoot N : ℂ) ≠ 0 := (quarterRoot N).ne_zero
  ext ⟨a, b⟩ ⟨p, r⟩
  rw [Matrix.mul_apply]
  by_cases htot : (p : ℕ) ≤ a ∧ (a : ℕ) + b = p + r
  swap
  · rw [Matrix.one_apply_ne fun h => htot (by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h; exact ⟨le_rfl, rfl⟩)]
    refine sum_eq_zero fun x _ => ?_
    simp only [colourMatrix, colourWeight, Matrix.of_apply, if_true, Bool.false_eq_true, if_false]
    by_cases h1 : (x.2 : ℕ) ≤ a ∧ (x.2 : ℕ) + x.1 = a + b
    · rw [if_neg (show ¬((p : ℕ) ≤ x.2 ∧ (p : ℕ) + r = x.2 + x.1) from fun h2 =>
        htot ⟨h2.1.trans h1.1, by omega⟩), mul_zero]
    · rw [if_neg h1, zero_mul]
  obtain ⟨hpa, hsum⟩ := htot
  set m := (a : ℕ) - p with hm
  have ha := a.isLt
  have hr := r.isLt
  rw [← sum_filter_of_ne (s := (univ : Finset (Fin N × Fin N)))
      (p := fun x => (p : ℕ) ≤ x.2 ∧ (x.2 : ℕ) ≤ a ∧ (x.2 : ℕ) + x.1 = a + b) (fun x _ h => by
      by_contra hc
      refine h ?_
      simp only [colourMatrix, colourWeight, Matrix.of_apply, if_true, Bool.false_eq_true, if_false]
      by_cases h1 : (x.2 : ℕ) ≤ a ∧ (x.2 : ℕ) + x.1 = a + b
      · rw [if_neg (show ¬((p : ℕ) ≤ x.2 ∧ (p : ℕ) + r = x.2 + x.1) from fun h2 =>
          hc ⟨h2.1, h1.1, h1.2⟩), mul_zero]
      · rw [if_neg h1, zero_mul])]
  rw [show ∑ x ∈ univ.filter (fun x : Fin N × Fin N =>
        (p : ℕ) ≤ x.2 ∧ (x.2 : ℕ) ≤ a ∧ (x.2 : ℕ) + x.1 = a + b),
      colourMatrix N true (a, b) x * colourMatrix N false x (p, r) =
      ∑ k ∈ range (m + 1), colourEntry (quarterRoot N) (quarterRoot N ^ (N : ℤ)) true a b k *
        colourEntry (quarterRoot N) (quarterRoot N ^ (N : ℤ)) false ((a : ℕ) - k) ((b : ℕ) + k)
          (m - k) from ?_]
  · have hterm : ∀ k ∈ range (m + 1),
        colourEntry (quarterRoot N) (quarterRoot N ^ (N : ℤ)) true a b k *
          colourEntry (quarterRoot N) (quarterRoot N ^ (N : ℤ)) false ((a : ℕ) - k) ((b : ℕ) + k)
            (m - k) =
        (quarterRoot N : ℂ) ^ ((m : ℤ) + m ^ 2 - 2 * m * (a : ℕ) + 4 * (a : ℕ) * (b : ℕ) -
            4 * (((a : ℕ) : ℤ) - m) * ((b : ℕ) + m)) * gaussian (squareRoot N) a m *
          (∏ i ∈ range m, loweringFactor (quarterRoot N) (quarterRoot N ^ (N : ℤ)) true a i) *
          (-1) ^ m * (gaussian (squareRoot N) m k * squareRoot N ^ k.choose 2 * (-1) ^ k) := by
      intro k hk
      have hkm : k ≤ m := by simp only [mem_range] at hk; omega
      have hfalse : ∀ i ∈ range (m - k), loweringFactor (quarterRoot N) (quarterRoot N ^ (N : ℤ))
          false ((a : ℕ) - k) i =
          -1 * loweringFactor (quarterRoot N) (quarterRoot N ^ (N : ℤ)) true a (k + i) := fun i _ =>
              by
        simp only [loweringFactor, if_true, Bool.false_eq_true, if_false, one_mul]
        push_cast [Nat.cast_sub (show k ≤ (a : ℕ) by omega)]
        rw [show (i : ℤ) - (((a : ℕ) : ℤ) - k) = (k : ℤ) + i - (a : ℕ) by ring]
      have hF := prod_range_add (fun i =>
        loweringFactor (quarterRoot N) (quarterRoot N ^ (N : ℤ)) true (a : ℕ) i) k (m - k)
      rw [Nat.add_sub_cancel' hkm] at hF
      have hsign : (-1 : ℂ) ^ (m - k) = (-1) ^ m * (-1) ^ k := by
        rw [← pow_add, show m + k = m - k + 2 * k by omega, pow_add, pow_mul, neg_one_sq, one_pow,
          mul_one]
      have hgauss : gaussian (squareRoot N) a k * gaussian (squareRoot N) ((a : ℕ) - k) (m - k) =
          gaussian (squareRoot N) a m * gaussian (squareRoot N) m k := by
        have h1 := gaussian_mul_qPochhammer (squareRoot N) a k (by omega)
        have h2 := gaussian_mul_qPochhammer (squareRoot N) ((a : ℕ) - k) (m - k) (by omega)
        have h3 := gaussian_mul_qPochhammer (squareRoot N) a m (by omega)
        have h4 := gaussian_mul_qPochhammer (squareRoot N) m k hkm
        rw [show (a : ℕ) - k - (m - k) = (a : ℕ) - m by omega] at h2
        have := qPochhammer_ne_zero hq (show k < N by omega)
        have := qPochhammer_ne_zero hq (show m - k < N by omega)
        have := qPochhammer_ne_zero hq (show (a : ℕ) - m < N by omega)
        refine mul_right_cancel₀ (b := qPochhammer (squareRoot N) k *
          qPochhammer (squareRoot N) (m - k) * qPochhammer (squareRoot N) ((a : ℕ) - m))
          (mul_ne_zero (mul_ne_zero ‹qPochhammer (squareRoot N) k ≠ 0›
            ‹qPochhammer (squareRoot N) (m - k) ≠ 0›)
            ‹qPochhammer (squareRoot N) ((a : ℕ) - m) ≠ 0›) ?_
        linear_combination (gaussian (squareRoot N) a k * qPochhammer (squareRoot N) k) * h2 + h1 -
          h3 - (gaussian (squareRoot N) a m * qPochhammer (squareRoot N) ((a : ℕ) - m)) * h4
      have hchoose : ((k.choose 2 : ℕ) : ℤ) * 2 = k * ((k : ℤ) - 1) := by
        clear * - k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.choose_succ_succ', Nat.choose_one_right]
          push_cast
          linear_combination ih
      have hlead : (leadingUnit (quarterRoot N ^ (N : ℤ)) true ^
            (((a : ℕ) : ℤ) + (b : ℕ) + 1)) *
          (leadingUnit (quarterRoot N ^ (N : ℤ)) false ^
            ((((a : ℕ) - k : ℕ) : ℤ) + ((b : ℕ) + k : ℕ) + 1)) = 1 := by
        simp only [leadingUnit, if_true, Bool.false_eq_true, if_false]
        generalize quarterRoot N ^ (N : ℤ) = W
        rw [← zpow_mul, ← zpow_mul, ← zpow_add,
          show (-2 : ℤ) * (((a : ℕ) : ℤ) + (b : ℕ) + 1) +
            2 * ((((a : ℕ) - k : ℕ) : ℤ) + ((b : ℕ) + k : ℕ) + 1) = 0 by
            push_cast [Nat.cast_sub (show k ≤ (a : ℕ) by omega)]; ring, zpow_zero]
      have hA : (quarterRoot N : ℂ) ^ entryShift true a b k *
            (quarterRoot N : ℂ) ^ entryShift false ((a : ℕ) - k) ((b : ℕ) + k) (m - k) *
            (quarterRoot N : ℂ) ^ (-2 * (k : ℤ) * (((a : ℕ) : ℤ) - k)) *
            (quarterRoot N : ℂ) ^ (-2 * ((m - k : ℕ) : ℤ) *
              ((((a : ℕ) - k : ℕ) : ℤ) - (m - k : ℕ))) =
          (quarterRoot N : ℂ) ^ ((m : ℤ) + m ^ 2 - 2 * m * (a : ℕ) + 4 * (a : ℕ) * (b : ℕ) -
            4 * (((a : ℕ) : ℤ) - m) * ((b : ℕ) + m)) * squareRoot N ^ k.choose 2 := by
        rw [squareRoot_eq_zpow, ← zpow_natCast _ (k.choose 2), ← zpow_mul]
        simp only [← zpow_add₀ hA0, entryShift, if_true, Bool.false_eq_true, if_false]
        congr 1
        push_cast [Nat.cast_sub (show k ≤ (a : ℕ) by omega), Nat.cast_sub hkm]
        linear_combination -2 * hchoose
      simp only [colourEntry]
      rw [prod_congr rfl hfalse, prod_mul_distrib, prod_const, card_range, hF,
        qBinom_sq_eq_gaussian, qBinom_sq_eq_gaussian]
      simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
      rw [show (quarterRoot N : ℂ) ^ (4 : ℤ) = squareRoot N from squareRoot_eq_zpow.symm, hsign]
      have hlead' := congrArg (Units.val : ℂˣ → ℂ) hlead
      simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_one] at hlead'
      set X := ∏ i ∈ range k, loweringFactor (quarterRoot N) (quarterRoot N ^ (N : ℤ)) true (a : ℕ)
          i
      set Y := ∏ i ∈ range (m - k),
        loweringFactor (quarterRoot N) (quarterRoot N ^ (N : ℤ)) true (a : ℕ) (k + i)
      linear_combination (X * Y * (-1) ^ m * (-1) ^ k *
          (gaussian (squareRoot N) a k * gaussian (squareRoot N) ((a : ℕ) - k) (m - k)) *
          ((quarterRoot N : ℂ) ^ entryShift true a b k *
            (quarterRoot N : ℂ) ^ entryShift false ((a : ℕ) - k) ((b : ℕ) + k) (m - k) *
            (quarterRoot N : ℂ) ^ (-2 * (k : ℤ) * (((a : ℕ) : ℤ) - k)) *
            (quarterRoot N : ℂ) ^ (-2 * ((m - k : ℕ) : ℤ) *
              ((((a : ℕ) - k : ℕ) : ℤ) - (m - k : ℕ))))) * hlead' +
        (X * Y * (-1) ^ m * (-1) ^ k *
          (gaussian (squareRoot N) a k * gaussian (squareRoot N) ((a : ℕ) - k) (m - k))) * hA +
        (X * Y * (-1) ^ m * (-1) ^ k * squareRoot N ^ k.choose 2 *
          (quarterRoot N : ℂ) ^ ((m : ℤ) + m ^ 2 - 2 * m * (a : ℕ) + 4 * (a : ℕ) * (b : ℕ) -
            4 * (((a : ℕ) : ℤ) - m) * ((b : ℕ) + m))) * hgauss
    rw [sum_congr rfl hterm, ← mul_sum, sum_gaussian_mul_pow]
    by_cases hm0 : m = 0
    · have hpa' : p = a := Fin.ext (by omega)
      have hrb : r = b := Fin.ext (by omega)
      subst hpa' hrb
      simp [hm0, gaussian_zero_right]
    · have h0 : ∏ r ∈ range m, (1 + -1 * squareRoot N ^ r) = 0 :=
        prod_eq_zero (i := 0) (mem_range.2 (by omega)) (by simp)
      rw [Matrix.one_apply_ne fun h => hm0 (by
        have h' : (a : ℕ) = p := congrArg (fun z : Fin N × Fin N => (z.1 : ℕ)) h
        omega), h0, mul_zero]
  · refine (sum_bij' (s := range (m + 1))
      (fun k hk => ((⟨(b : ℕ) + k, by simp only [mem_range] at hk; omega⟩ : Fin N),
        (⟨(a : ℕ) - k, by omega⟩ : Fin N))) (fun x _ => (a : ℕ) - x.2) (fun k hk => ?_)
      (fun x hx => ?_)
      (fun k hk => ?_) (fun x hx => ?_) fun k hk => ?_).symm
    · simp only [mem_filter, mem_univ, true_and, mem_range] at hk ⊢
      omega
    · simp only [mem_filter, mem_univ, true_and, mem_range] at hx ⊢
      omega
    · simp only [mem_range] at hk
      simp only
      omega
    · simp only [mem_filter, mem_univ, true_and] at hx
      exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
    · simp only [mem_range] at hk
      simp only [colourMatrix, colourWeight, Matrix.of_apply, if_true, Bool.false_eq_true,
        if_false]
      rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
      congr 2 <;> omega

variable (N) in
/-- The inverse of the transform on one strand. -/
def fourierInv : Matrix (Fin N) (Fin N) ℂ :=
  of fun y t => squareRoot N ^ (-((t : ℤ) * ((y : ℕ) + 1))) / ((N : ℂ) * gaugeFactor N y)

/-- The transform on one strand is invertible. -/
theorem fourierInv_mul_fourier : fourierInv N * fourier N = 1 := by
  have hq := isPrimitiveRoot_squareRoot (N := N)
  have hq0 := root_ne_zero hq
  ext y y'
  rw [Matrix.mul_apply]
  have hg : ∀ z : Fin N, gaugeFactor N z ≠ 0 := fun z =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (zpow_ne_zero _ (quarterRoot N).ne_zero)) (qPochhammer_ne_zero hq z.isLt)
  calc ∑ t, fourierInv N y t * fourier N t y' =
      (gaugeFactor N y' / ((N : ℂ) * gaugeFactor N y)) *
        ∑ t ∈ range N, (squareRoot N ^ (((y' : ℕ) : ℤ) - (y : ℕ))) ^ t := by
        rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun t _ => ?_
        simp only [fourierInv, fourier, Matrix.of_apply]
        rw [← zpow_natCast (squareRoot N ^ _), ← zpow_mul,
          show (((y' : ℕ) : ℤ) - (y : ℕ)) * (t : ℕ) =
            -((t : ℤ) * ((y : ℕ) + 1)) + (t : ℤ) * ((y' : ℕ) + 1) by ring, zpow_add₀ hq0]
        ring
    _ = (1 : Matrix (Fin N) (Fin N) ℂ) y y' := by
        rcases eq_or_ne y y' with rfl | h
        · have := hg y
          have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
          simp only [sub_self, zpow_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
            Matrix.one_apply_eq]
          field_simp
        · rw [Matrix.one_apply_ne h, sum_range_pow_eq_zero, mul_zero]
          · rw [← zpow_natCast (_ ^ _), ← zpow_mul, hq.zpow_eq_one_iff_dvd]
            exact dvd_mul_left _ _
          · rw [ne_eq, hq.zpow_eq_one_iff_dvd]
            intro hd
            have := y.isLt
            have := y'.isLt
            have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
            exact h (Fin.ext (by omega))

/-- Either power of Kashaev's matrix is conjugate to the crossing of its sign. -/
theorem ite_rMatrix_mul_pairBase (pos : Bool) :
    (if pos then rMatrix N else (rMatrix N)⁻¹) * pairBase N =
      ((-root N) ^ (if pos then 1 else -1 : ℤ)) • (pairBase N * colourMatrix N pos) := by
  cases pos
  swap
  · simpa using rMatrix_mul_pairBase (N := N)
  have hroot : -root N ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  set Y : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
    of fun t s => fourierInv N t.1 s.1 * fourierInv N t.2 s.2 * (twistFactor N t.2)⁻¹ with hY
  have hYX : Y * pairBase N = 1 := by
    ext t t'
    have h1 := congrFun (congrFun (fourierInv_mul_fourier (N := N)) t.1) t'.1
    have h2 := congrFun (congrFun (fourierInv_mul_fourier (N := N)) t.2) t'.2
    rw [Matrix.mul_apply] at h1 h2
    calc (Y * pairBase N) t t' = (twistFactor N t.2)⁻¹ * twistFactor N t'.2 *
          ((∑ a, fourierInv N t.1 a * fourier N a t'.1) *
            ∑ b, fourierInv N t.2 b * fourier N b t'.2) := by
          rw [Matrix.mul_apply, sum_mul_sum, mul_sum, Fintype.sum_prod_type]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun b _ => ?_
          simp only [hY, pairBase, Matrix.of_apply]
          ring
      _ = _ := by
          rw [h1, h2]
          have htw : ∀ z : ℕ, twistFactor N z ≠ 0 := fun z =>
            mul_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (quarterRoot N).ne_zero)
          by_cases e1 : t.1 = t'.1 <;> by_cases e2 : t.2 = t'.2 <;>
            simp [Matrix.one_apply, Prod.ext_iff, e1, e2, inv_mul_cancel₀ (htw _)]
  have hXY : pairBase N * Y = 1 := mul_eq_one_comm.1 hYX
  have hinv : (rMatrix N)⁻¹ = (-root N)⁻¹ • (pairBase N * colourMatrix N false * Y) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, ← mul_assoc, ← mul_assoc, rMatrix_mul_pairBase, Matrix.smul_mul,
      Matrix.smul_mul, mul_assoc (pairBase N), colourMatrix_mul_colourMatrix, mul_one, hXY,
      smul_smul, inv_mul_cancel₀ hroot, one_smul]
  simp only [Bool.false_eq_true, if_false, _root_.zpow_neg_one]
  rw [hinv, Matrix.smul_mul, mul_assoc (pairBase N * colourMatrix N false), hYX, mul_one]

end Canon.Kashaev

end
