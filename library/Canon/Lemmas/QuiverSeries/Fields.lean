/-
The fields of coefficients of quiver series and of coloured HOMFLY-PT series.
-/
import Canon.Homfly.TwoVariableField
import Canon.KnotsQuivers.DonaldsonThomas
import Canon.Lemmas.KnotsQuivers.NormalForm
import Canon.Lemmas.QuiverSeries.Plethystic

/-!
# Operations on `ℚ(q)` and `ℚ(a, q)`

The endomorphisms `q ↦ q ^ s` compose multiplicatively and commute with the inclusion of `ℚ(q)`
in `ℚ(a, q)`; the monomials `a ^ i q ^ j` are linearly independent over `ℚ`; the motivic series
satisfies the functional equations of `QuiverSeries.IsMotivic`.
-/

noncomputable section

namespace QuiverSeries

open KnotsQuivers Homfly

/-- Ring homomorphisms on `ℚ(q)` are determined by the value at the indeterminate. -/
theorem ratFunc_ringHom_ext {S : Type*} [Semiring S] {f g : RatFunc ℚ →+* S}
    (h : f RatFunc.X = g RatFunc.X) : f = g :=
  IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ))
    (Polynomial.ringHom_ext' (RingHom.ext_rat _ _) (by simpa [RatFunc.algebraMap_X] using h))

/-- `q ↦ q ^ s` on the indeterminate of `ℚ(q)`. -/
theorem qAdams_X {s : ℕ} (hs : s ≠ 0) : qAdams s RatFunc.X = RatFunc.X ^ s :=
  qAdams_ratFuncX hs

/-- `q ↦ q` is the identity. -/
theorem qAdams_one (x : RatFunc ℚ) : qAdams 1 x = x :=
  DFunLike.congr_fun (ratFunc_ringHom_ext (g := RingHom.id _) (by simp [qAdams_X])) x

/-- The operations `q ↦ q ^ s` compose multiplicatively. -/
theorem qAdams_qAdams (s t : ℕ) (x : RatFunc ℚ) (hs : s ≠ 0) (ht : t ≠ 0) :
    qAdams s (qAdams t x) = qAdams (s * t) x :=
  DFunLike.congr_fun (ratFunc_ringHom_ext (f := (qAdams s).comp (qAdams t))
    (by simp [qAdams_X, hs, ht, ← pow_mul])) x

/-- The inclusion of `ℚ(q)` sends the indeterminate to `q`. -/
theorem ofQ_X : AQField.ofQ RatFunc.X = (AQField.q : AQField) := by
  rw [AQField.ofQ, ← RatFunc.algebraMap_X]
  refine (RatFunc.liftRingHom_algebraMap _ _ _).trans ?_
  simp

/-- The operation `a ↦ a ^ s`, `q ↦ q ^ s` on the variables. -/
theorem adams_var {s : ℕ} (hs : s ≠ 0) (i : Fin 2) :
    AQField.adams s (AQField.var i : AQField) = (AQField.var i : AQField) ^ s := by
  rw [AQField.adams, dif_pos (Nat.pos_of_ne_zero hs)]
  simp [AQField.powVars, AQField.var, IsFractionRing.map, IsLocalization.map_eq]

/-- The operation at `s = 1` is the identity. -/
theorem adams_one (x : AQField) : AQField.adams 1 x = x := by
  refine DFunLike.congr_fun (g := RingHom.id AQField)
    (IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
      (MvPolynomial.ringHom_ext (fun r => DFunLike.congr_fun (RingHom.ext_rat
        (((AQField.adams 1).comp (algebraMap _ _)).comp MvPolynomial.C)
        (((RingHom.id AQField).comp (algebraMap _ _)).comp MvPolynomial.C)) r) fun i => ?_)) x
  simpa [AQField.var] using adams_var one_ne_zero i

/-- The inclusion of `ℚ(q)` commutes with the operations. -/
theorem adams_ofQ (s : ℕ) (x : RatFunc ℚ) (hs : s ≠ 0) :
    AQField.adams s (AQField.ofQ x) = AQField.ofQ (qAdams s x) :=
  DFunLike.congr_fun (ratFunc_ringHom_ext (f := (AQField.adams s).comp AQField.ofQ)
    (g := AQField.ofQ.comp (qAdams s))
    (by simp [qAdams_X hs, ofQ_X, AQField.q, adams_var hs])) x

/-- The operations on Laurent monomials in `a` and `q`. -/
theorem adams_monomial {s : ℕ} (hs : s ≠ 0) (i j : ℤ) :
    AQField.adams s ((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField) =
      ((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField) ^ s := by
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
    AQField.a, AQField.q, adams_var hs, ← zpow_natCast, mul_zpow, ← zpow_mul, mul_comm (s : ℤ)]

/-- The inclusion of integer Laurent polynomials in `ℚ(q)` is evaluation at the indeterminate. -/
theorem laurentToRatFunc_eq : laurentToRatFunc = evalAt ratFuncX :=
  ringHom_ext_T (by simp [laurentToRatFunc, ratFuncX, evalAt_T])

/-- An integer Laurent polynomial in `ℚ(a, q)`. -/
theorem ofQ_laurentToRatFunc (Ω : LaurentPolynomial ℤ) :
    AQField.ofQ (laurentToRatFunc Ω) =
      LaurentPolynomial.eval₂ (Int.castRingHom AQField) AQField.q Ω :=
  DFunLike.congr_fun (ringHom_ext_T (f := AQField.ofQ.comp laurentToRatFunc)
    (by simp [laurentToRatFunc, ofQ_X])) Ω

/-- Evaluation of a Laurent polynomial as the sum over its coefficients. -/
theorem eval₂_eq_sum {S : Type*} [CommRing S] (x : Sˣ) (p : LaurentPolynomial ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom S) x p =
      p.coeff.sum fun j z => (z : S) * ((x ^ j : Sˣ) : S) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    exact (Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring).symm
  | C_mul_T n z =>
    rw [LaurentPolynomial.eval₂_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    exact (Finsupp.sum_single_index
      (h := fun (j : ℤ) (c : ℤ) => (c : S) * ((x ^ j : Sˣ) : S)) (by simp)).symm

/-- A product of powers with integer exponents of one element. -/
theorem prod_zpow_pow {G ι : Type*} [CommGroup G] (a : G) (s : Finset ι) (e : ι → ℤ)
    (d : ι → ℕ) : ∏ i ∈ s, (a ^ e i) ^ d i = a ^ ∑ i ∈ s, e i * d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add, zpow_mul, zpow_natCast]

/-- The action of a rational integer on `ℚ(a, q)` is multiplication. -/
theorem intCast_smul (z : ℤ) (x : AQField) : (z : ℚ) • x = (z : AQField) * x :=
  ((algebra_compatible_smul (A := MvPolynomial (Fin 2) ℚ) (M := AQField) (z : ℚ) x).trans
    (Algebra.smul_def (R := MvPolynomial (Fin 2) ℚ) (A := AQField) _ _)).trans
    (by rw [map_intCast, map_intCast])

/-- The monomials `a ^ i q ^ j` are linearly independent over `ℚ`. -/
theorem linearIndependent_monomial : LinearIndependent ℚ fun ij : ℤ × ℤ =>
    ((AQField.a ^ ij.1 * AQField.q ^ ij.2 : AQFieldˣ) : AQField) := by
  classical
  rw [linearIndependent_iff']
  intro t g hg p hp
  let M : ℕ := ∑ ij ∈ t, (ij.1.natAbs + ij.2.natAbs)
  have hM : ∀ ij ∈ t, 0 ≤ ij.1 + M ∧ 0 ≤ ij.2 + M := fun ij hij => by
    have h : ij.1.natAbs + ij.2.natAbs ≤ M :=
      Finset.single_le_sum (f := fun ij : ℤ × ℤ => ij.1.natAbs + ij.2.natAbs)
        (fun _ _ => Nat.zero_le _) hij
    omega
  let e : ℤ × ℤ → (Fin 2 →₀ ℕ) := fun ij =>
    Finsupp.equivFunOnFinite.symm ![(ij.1 + M).toNat, (ij.2 + M).toNat]
  have hP : algebraMap (MvPolynomial (Fin 2) ℚ) AQField
      (∑ ij ∈ t, g ij • MvPolynomial.monomial (e ij) 1) = 0 := by
    rw [← mul_zero ((AQField.a ^ (M : ℤ) * AQField.q ^ (M : ℤ) : AQFieldˣ) : AQField), ← hg,
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [mul_smul_comm, ← Units.val_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add,
      ← Int.toNat_of_nonneg (show 0 ≤ (M : ℤ) + ij.1 by linarith [(hM ij hij).1]),
      ← Int.toNat_of_nonneg (show 0 ≤ (M : ℤ) + ij.2 by linarith [(hM ij hij).2]),
      MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [e, AQField.a, AQField.q, AQField.var, Algebra.smul_def, add_comm (M : ℤ),
      ← zpow_natCast, Int.toNat_of_nonneg (hM ij hij).1, Int.toNat_of_nonneg (hM ij hij).2]
    exact ((algebra_compatible_smul (A := MvPolynomial (Fin 2) ℚ) (M := AQField) (g ij) _).trans
      (Algebra.smul_def (R := MvPolynomial (Fin 2) ℚ) (A := AQField) _ _)).symm
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)] at hP
  have hc := congrArg (MvPolynomial.coeff (e p)) hP
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single p] at hc
  · simpa using hc
  · intro ij hij hne
    have : e ij ≠ e p := fun h => hne (Prod.ext
      (by have := DFunLike.congr_fun h 0; simp [e] at this; have := hM ij hij; have := hM p hp; omega)
      (by have := DFunLike.congr_fun h 1; simp [e] at this; have := hM ij hij; have := hM p hp; omega))
    simp [MvPolynomial.coeff_monomial, this]
  · exact fun h => absurd hp h

/-- Divided by `q` in every variable, the motivic series has `(-q) ^ (d · C · d)` over
`q`-Pochhammer symbols as coefficients. -/
theorem coeff_rescale_motivicSeries {σ : Type*} [Fintype σ] (C : Matrix σ σ ℤ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d
        (MvPowerSeries.rescale (fun _ => (RatFunc.X : RatFunc ℚ)⁻¹) (motivicSeries C)) =
      (-RatFunc.X : RatFunc ℚ) ^ quadraticForm C d /
        ∏ i, qPochhammerSelf ((RatFunc.X : RatFunc ℚ) ^ 2) (d i) := by
  rw [MvPowerSeries.coeff_rescale, coeff_motivicSeries, Finsupp.prod_fintype _ _ (by simp),
    Finset.prod_pow_eq_pow_sum, inv_pow, mul_left_comm, inv_mul_cancel₀
      (pow_ne_zero _ RatFunc.X_ne_zero), mul_one]

/-- Divided by `q` in every variable, the motivic series of a symmetric matrix satisfies the
functional equations. -/
theorem isMotivic_motivicSeries {σ : Type*} [Fintype σ] [DecidableEq σ] {C : Matrix σ σ ℤ}
    (hC : C.IsSymm) : IsMotivic ratFuncX (fun i j => C i j)
      (MvPowerSeries.rescale (fun _ => (RatFunc.X : RatFunc ℚ)⁻¹) (motivicSeries C)) := by
  refine isMotivic_of_coeff _ (fun n hn => pow_ne_one_of_injective evalAt_ratFuncX_injective hn)
    (fun i j => hC.apply j i) fun d => ?_
  rw [coeff_rescale_motivicSeries, Units.val_zpow_eq_zpow_val, Units.val_neg]
  congr 1
  · congr 1
    simp only [quadraticForm, quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [qFactorial, qPochhammerSelf, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.prod_Ico_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_mul, add_comm 1 k]
    rfl

end QuiverSeries
