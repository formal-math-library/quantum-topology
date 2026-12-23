import Canon.Algebra.QuadraticForm.GaussSum
import Canon.Lemmas.JonesCounting.GaussFour
import Canon.QuantumInvariant.MOO

/-!
# The Gauss sums behind the counting algorithms

The values of the Jones polynomial at a sixth and at a fourth root of unity are computed from two
Gauss sums: `JonesCounting.quadGaussSum`, of a quadratic form over the integers modulo `3`, and
`JonesCounting.gaussSumFour`, of a form on vectors of bits with values modulo `4`. The first one is
the Gauss sum of Murakami, Ohtsuki and Okada for `N = 3`. The second one is the Gauss sum of a
quadratic function with values in `ℚ / ℤ`, as in Brown's invariant.

## Main results

* `Published3.Links.CountingGauss.quadGaussSum_intCast`: at a complex cube root of unity, the sum of
  an integer matrix modulo `3` is the Gauss sum `MurakamiOhtsukiOkada.gaussSum 3` of the matrix.
* `Published3.Links.CountingGauss.quadGaussSum_eq_gaussSum`: the same for any matrix over the
  integers modulo `3`.
* `Published3.Links.CountingGauss.gaussBrown_quarterForm`: the sum of a symmetric table of residues
  modulo `4` is the Gauss sum of the quadratic function `x ↦ xᵀ N x / 4` on the vectors modulo `2`.
-/

namespace Published3.Links.CountingGauss

open JonesCounting Matrix

variable {n : ℕ}

/-! ### Forms over the integers modulo three -/

/-- **Gauss sums modulo three.** At a complex cube root of unity the Gauss sum of an integer matrix
read modulo `3` is its Gauss sum in the sense of Murakami, Ohtsuki and Okada. -/
theorem quadGaussSum_intCast {ω : ℂ} (hω : ω ^ 3 = 1) (A : Matrix (Fin n) (Fin n) ℤ) :
    quadGaussSum ω (A.map (Int.cast : ℤ → ZMod 3)) = MurakamiOhtsukiOkada.gaussSum 3 ω A := by
  have h0 : ω ≠ 0 := fun h => by simp [h] at hω
  have key : ∀ a : ℤ, cubeChar ω (a : ZMod 3) = ω ^ a := fun a => by
    have h1 : ((a : ZMod 3).val : ℤ) = a % 3 := ZMod.val_intCast a
    have h3 : ω ^ (3 : ℤ) = 1 := by exact_mod_cast hω
    rw [cubeChar, ← zpow_natCast, h1]
    conv_rhs => rw [← Int.emod_add_mul_ediv a 3, zpow_add₀ h0, zpow_mul, h3, one_zpow, mul_one]
  rw [quadGaussSum, MurakamiOhtsukiOkada.gaussSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← key]
  congr 1
  simp only [dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-- **Gauss sums modulo three**, for an arbitrary matrix over the integers modulo `3`: any integer
matrix that it comes from has the same Gauss sum, for instance that with entries `0`, `1`, `2`. -/
theorem quadGaussSum_eq_gaussSum {ω : ℂ} (hω : ω ^ 3 = 1) (M : Matrix (Fin n) (Fin n) (ZMod 3)) :
    quadGaussSum ω M = MurakamiOhtsukiOkada.gaussSum 3 ω (M.map fun a => (a.val : ℤ)) := by
  rw [← quadGaussSum_intCast hω]
  congr 1
  ext i j
  simp

/-! ### Forms on vectors of bits with values modulo four -/

/-- Integers that agree modulo `4` have the same quarter in `ℚ / ℤ`. -/
private theorem coe_div_four_eq {a b : ℤ} (h : (4 : ℤ) ∣ a - b) :
    ((a / 4 : ℚ) : AddCircle (1 : ℚ)) = ((b / 4 : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨c, hc⟩ := h
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨c, ?_⟩
  have h1 : (a : ℚ) - b = 4 * c := by exact_mod_cast hc
  rw [zsmul_eq_mul, mul_one]
  linarith

/-- The value `uᵀ N u` of the form of a table `N` of residues modulo `4`, read as numbers from `0`
to `3`, at a vector `u` of integers. -/
def intQuadFour (N : Fin n → Fin n → Fin 4) (u : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, u i * (N i j).val * u j

/-- For a symmetric table the value of the form modulo `4` depends only on the vector modulo `2`. -/
theorem four_dvd_intQuadFour_sub {N : Fin n → Fin n → Fin 4} (hN : ∀ i j, N i j = N j i)
    {u v : Fin n → ℤ} (h : ∀ i, (2 : ℤ) ∣ u i - v i) :
    (4 : ℤ) ∣ intQuadFour N u - intQuadFour N v := by
  choose w hw using h
  have hu : ∀ i, u i = v i + 2 * w i := fun i => by linarith [hw i]
  have hswap : ∑ i, ∑ j, w i * (N i j).val * v j = ∑ i, ∑ j, v i * (N i j).val * w j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hN]; ring
  refine ⟨∑ i, ∑ j, v i * (N i j).val * w j + intQuadFour N w, ?_⟩
  have h1 : intQuadFour N u = intQuadFour N v + 2 * ∑ i, ∑ j, v i * (N i j).val * w j +
      2 * ∑ i, ∑ j, w i * (N i j).val * v j + 4 * intQuadFour N w := by
    simp only [intQuadFour, hu, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hswap]
  ring

/-- The quadratic function `x ↦ xᵀ N x / 4` on the vectors modulo `2`, with values in `ℚ / ℤ`, of a
symmetric table `N` of residues modulo `4`. -/
noncomputable def quarterForm (N : Fin n → Fin n → Fin 4) (hN : ∀ i j, N i j = N j i) :
    QuadraticFunction (Fin n → ZMod 2) (AddCircle (1 : ℚ)) where
  toFun x := ((intQuadFour N fun i => (x i).val : ℤ) / 4 : ℚ)
  polar_add_left x y z := by
    have key : ∀ (x : Fin n → ZMod 2) (u : Fin n → ℤ), (∀ i, (u i : ZMod 2) = x i) →
        (((intQuadFour N fun i => (x i).val : ℤ) / 4 : ℚ) : AddCircle (1 : ℚ)) =
          ((intQuadFour N u / 4 : ℚ) : AddCircle (1 : ℚ)) := fun x u hu =>
      coe_div_four_eq (four_dvd_intQuadFour_sub hN fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by
          push_cast
          rw [hu, ZMod.natCast_zmod_val, sub_self]))
    rw [key (x + y + z) (fun i => (x i).val + (y i).val + (z i).val) fun i => by
        push_cast; simp only [ZMod.natCast_zmod_val, Pi.add_apply],
      key (x + y) (fun i => (x i).val + (y i).val) fun i => by
        push_cast; simp only [ZMod.natCast_zmod_val, Pi.add_apply],
      key (x + z) (fun i => (x i).val + (z i).val) fun i => by
        push_cast; simp only [ZMod.natCast_zmod_val, Pi.add_apply],
      key (y + z) (fun i => (y i).val + (z i).val) fun i => by
        push_cast; simp only [ZMod.natCast_zmod_val, Pi.add_apply]]
    simp only [← AddCircle.coe_sub, ← AddCircle.coe_add]
    congr 1
    simp only [intQuadFour]
    push_cast
    simp only [← sub_div, ← add_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The form with values modulo `4` at a vector of residues is the integral form modulo `4`. -/
theorem four_dvd_val_quadFour_sub (N : Fin n → Fin n → Fin 4) (v : Fin n → Fin 4) :
    (4 : ℤ) ∣ (quadFour N v).val - intQuadFour N fun i => (v i).val := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 ?_
  have h : ∀ a : Fin 4, ((a.val : ℕ) : ZMod 4) = a := fun a => ZMod.natCast_zmod_val (n := 4) a
  rw [intQuadFour]
  push_cast
  simp only [h]
  exact sub_self _

/-- The values of the quadratic function of a symmetric table: at a vector of bits it is a quarter
of the value of the form. -/
theorem quarterForm_apply (N : Fin n → Fin n → Fin 4) (hN : ∀ i j, N i j = N j i)
    (x : Fin n → Bool) :
    quarterForm N hN (fun i => if x i then 1 else 0) =
      ((quadFour N fun i => boolFour (x i)).val / 4 : ℚ) := by
  have h := coe_div_four_eq (four_dvd_val_quadFour_sub N fun i => boolFour (x i))
  rw [Int.cast_natCast] at h
  rw [h]
  change (((intQuadFour N fun i => _ : ℤ) / 4 : ℚ) : AddCircle (1 : ℚ)) = _
  congr 5
  funext i
  cases hi : x i <;> simp only [hi, boolFour] <;> rfl

/-- **Gauss sums modulo four.** The Gauss sum of a symmetric table of residues modulo `4` is the
Gauss sum of its quadratic function on the vectors modulo `2`. -/
theorem gaussBrown_quarterForm (N : Fin n → Fin n → Fin 4) (hN : ∀ i j, N i j = N j i) :
    (quarterForm N hN).gaussBrown = (gaussSumFour N : ℂ) := by
  rw [QuadraticFunction.gaussBrown, finsum_eq_sum_of_fintype, gaussSumFour, map_sum]
  let e : Bool ≃ ZMod 2 := ⟨fun b => if b then 1 else 0, fun a => a = 1, by decide, by decide⟩
  refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin n => e) _ _ fun x => ?_).symm
  have h1 : ∀ a : Fin 4, (chiFour a : ℂ) = Complex.exp (2 * Real.pi * (a.val / 4) * Complex.I) := by
    intro a
    rw [chiFour, map_pow, GaussianInt.toComplex_def']
    simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add]
    conv_lhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_nat_mul]
    congr 1
    ring
  have h2 : quarterForm N hN (Equiv.piCongrRight (fun _ => e) x) = _ := quarterForm_apply N hN x
  rw [h2, QuotientAddGroup.map_mk, h1]
  have hr : ∀ r : ℚ, (Rat.castHom ℝ).toAddMonoidHom r = (r : ℝ) := fun _ => rfl
  rw [hr, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  push_cast
  rw [div_one]

end Published3.Links.CountingGauss
