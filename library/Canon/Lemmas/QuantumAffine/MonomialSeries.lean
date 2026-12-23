import Canon.Lemmas.QuantumAffine.SeriesUnique
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Int.Even
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Eigenvalue series of monomials

For an exponent vector of the variables `Y (j, a)` this gives the expansions at zero and at
infinity of the associated rational function of each node `j`: the expansion at infinity is the
expansion at zero for `q⁻¹` and `a⁻¹`. It also computes the series of the monomials `A (i, c)`.
-/

open PowerSeries

namespace QuantumAffine

variable {K I : Type*} [Field K]

/-- The unit power series `1 - a X`. -/
noncomputable def linearUnit (a : Kˣ) : (PowerSeries K)ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simp : IsUnit (constantCoeff (1 - C (a : K) * X)))).unit

/-- The value of `linearUnit`. -/
@[simp]
theorem coe_linearUnit (a : Kˣ) : (linearUnit a : PowerSeries K) = 1 - C (a : K) * X :=
  IsUnit.unit_spec _

/-- The constant unit series. -/
noncomputable def constUnit (a : Kˣ) : (PowerSeries K)ˣ := Units.map (C : K →+* _).toMonoidHom a

/-- The value of `constUnit`. -/
@[simp]
theorem coe_constUnit (a : Kˣ) : (constUnit a : PowerSeries K) = C (a : K) := rfl

/-- Constant unit series multiply. -/
theorem constUnit_mul (a b : Kˣ) : constUnit (a * b) = constUnit a * constUnit b := map_mul _ a b

/-- The constant series one. -/
theorem constUnit_one : constUnit (1 : Kˣ) = 1 := map_one (Units.map _)

/-- The inverse of a constant unit series. -/
theorem constUnit_inv (a : Kˣ) : constUnit a⁻¹ = (constUnit a)⁻¹ := map_inv (Units.map _) a

/-- The series `r (1 - a r⁻¹ X) / (1 - a r X)` of the variable `Y (a)` at a node with `q`-power
`r`. -/
noncomputable def variableSeries (r a : Kˣ) : (PowerSeries K)ˣ :=
  constUnit r * linearUnit (a * r⁻¹) * (linearUnit (a * r))⁻¹

/-- The series `t (1 - c t⁻¹ X) / (1 - c t X)` by which a current of degree `t` at the point `c`
changes an eigenvalue series. -/
noncomputable def shiftSeries (t c : Kˣ) : (PowerSeries K)ˣ :=
  constUnit t * linearUnit (c * t⁻¹) * (linearUnit (c * t))⁻¹

/-- Inverting the degree inverts the shift series. -/
theorem shiftSeries_inv (t c : Kˣ) : shiftSeries t⁻¹ c = (shiftSeries t c)⁻¹ := by
  have h : constUnit t⁻¹ = (constUnit t)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← constUnit_mul, inv_mul_cancel, constUnit_one])
  rw [shiftSeries, shiftSeries, inv_inv, h, mul_inv, mul_inv, inv_inv, mul_assoc, mul_assoc,
    mul_comm (linearUnit (c * t))]

/-- A string of variables `a r ^ (2 k + 1 - s)`, `k < s`, has the shift series of degree
`r ^ s` at `a`. -/
theorem prod_variableSeries_string (r a : Kˣ) (s : ℕ) :
    ∏ k ∈ Finset.range s, variableSeries r (a * r ^ (2 * (k : ℤ) + 1 - s)) =
      shiftSeries (r ^ s) a := by
  have hconst : ∀ s : ℕ, (constUnit r) ^ s = constUnit (r ^ s) := fun s => (map_pow _ r s).symm
  let f : ℕ → (PowerSeries K)ˣ := fun k => linearUnit (a * r ^ (2 * (k : ℤ) - s))
  have hf : ∀ k : ℕ, variableSeries r (a * r ^ (2 * (k : ℤ) + 1 - s)) =
      constUnit r * (f k / f (k + 1)) := by
    intro k
    rw [variableSeries, div_eq_mul_inv, mul_assoc]
    simp only [f]
    congr 3
    · rw [mul_assoc, ← zpow_neg_one, ← zpow_add]; congr 2; ring
    · rw [mul_assoc, ← zpow_add_one]; congr 3; push_cast; ring
  rw [Finset.prod_congr rfl fun k _ => hf k, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, Finset.prod_range_div', hconst, shiftSeries, div_eq_mul_inv, mul_assoc]
  simp only [f, Nat.cast_zero, mul_zero, zero_sub]
  rw [zpow_neg, zpow_natCast, show 2 * (s : ℤ) - s = (s : ℤ) by ring, zpow_natCast]

/-- The series at node `j`, expanded at zero, of an exponent vector, as an additive map. -/
noncomputable def monomialSeries (r : I → Kˣ) (j : I) :
    (I × Kˣ →₀ ℤ) →+ Additive (PowerSeries K)ˣ := by
  classical
  exact Finsupp.liftAddHom fun x => (zmultiplesHom _)
    (Additive.ofMul (if x.1 = j then variableSeries (r x.1) x.2 else 1))

/-- The series at node `j` of one variable. -/
theorem monomialSeries_single [DecidableEq I] (r : I → Kˣ) (j : I) (x : I × Kˣ) (n : ℤ) :
    monomialSeries r j (Finsupp.single x n) =
      n • Additive.ofMul (if x.1 = j then variableSeries (r x.1) x.2 else 1) := by
  classical
  rw [monomialSeries, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
  congr 3

/-- The exponent vector with `b` inverted in every variable: the passage from expansions at zero
to expansions at infinity. -/
noncomputable def invertPoints : (I × Kˣ →₀ ℤ) →+ (I × Kˣ →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun x => (x.1, x.2⁻¹)

/-- The series at node `j`, expanded at infinity, of an exponent vector. -/
noncomputable def monomialSeriesInfty (r : I → Kˣ) (j : I) :
    (I × Kˣ →₀ ℤ) →+ Additive (PowerSeries K)ˣ :=
  (monomialSeries (fun i => (r i)⁻¹) j).comp invertPoints

/-- The exponent vector of `A (i, c)` for a Cartan matrix `C` and symmetrisers `d`: two variables
at node `i` and, at each neighbour `j`, the inverse of a string of length `-C j i`. -/
noncomputable def rootExponent [Fintype I] [DecidableEq I] (C : I → I → ℤ) (d : I → ℕ) (q : Kˣ)
    (i : I) (c : Kˣ) : I × Kˣ →₀ ℤ :=
  Finsupp.single (i, c * (q ^ d i)⁻¹) 1 + Finsupp.single (i, c * q ^ d i) 1 -
    ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.range (-C j i).toNat,
      Finsupp.single (j, c * (q ^ d j) ^ (2 * (k : ℤ) + 1 - (-C j i).toNat)) 1

/-- The series of `A (i, c)` at node `j` is the shift series of degree `q ^ (d j * C j i)`. -/
theorem monomialSeries_rootExponent [Fintype I] [DecidableEq I] {C : I → I → ℤ}
    (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0) (d : I → ℕ) (q : Kˣ)
    (i j : I) (c : Kˣ) :
    monomialSeries (fun i => q ^ d i) j (rootExponent C d q i c) =
      Additive.ofMul (shiftSeries (q ^ ((d j : ℤ) * C j i)) c) := by
  rw [rootExponent, map_sub, map_add, map_sum]
  simp only [map_sum, monomialSeries_single, one_zsmul]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun k _ => by
        rw [if_neg (Finset.ne_of_mem_erase hl)]; rfl,
      sub_zero, if_pos rfl, if_pos rfl, ← ofMul_mul, hdiag,
      show q ^ ((d i : ℤ) * 2) = (q ^ d i) ^ 2 by rw [zpow_mul, zpow_natCast, zpow_two, pow_two],
      ← prod_variableSeries_string, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    norm_num [zpow_neg]
  · rw [if_neg hij, if_neg hij, Finset.sum_eq_single j
      (fun l _ hl => Finset.sum_eq_zero fun k _ => by rw [if_neg hl]; rfl)
      (fun h => absurd (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) h)]
    simp only [if_true, ← ofMul_prod, prod_variableSeries_string, ofMul_one, add_zero, zero_sub,
      ← ofMul_inv, ← shiftSeries_inv]
    congr 2
    rw [← pow_mul, ← zpow_natCast, ← zpow_neg, Nat.cast_mul,
      Int.toNat_of_nonneg (by linarith [hoff j i (Ne.symm hij)])]
    congr 1
    ring

/-- The series at infinity of `A (i, c)` is the shift series of inverse degree at `c⁻¹`. -/
theorem monomialSeriesInfty_rootExponent [Fintype I] [DecidableEq I] {C : I → I → ℤ}
    (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0) (d : I → ℕ) (q : Kˣ)
    (i j : I) (c : Kˣ) :
    monomialSeriesInfty (fun i => q ^ d i) j (rootExponent C d q i c) =
      Additive.ofMul (shiftSeries (q ^ (-((d j : ℤ) * C j i))) c⁻¹) := by
  rw [monomialSeriesInfty, AddMonoidHom.comp_apply,
    show invertPoints (rootExponent C d q i c) = rootExponent C d q⁻¹ i c⁻¹ by
      simp only [invertPoints, rootExponent, map_sub, map_add, map_sum,
        Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, mul_inv, inv_inv,
        inv_pow, inv_zpow],
    show (fun i => (q ^ d i)⁻¹) = fun i => q⁻¹ ^ d i from funext fun i => (inv_pow q (d i)).symm,
    monomialSeries_rootExponent hdiag hoff, inv_zpow, zpow_neg]

/-- The series at zero determine the exponent vector. -/
theorem monomialSeries_injective {r : I → Kˣ} (hr : ∀ i, ¬ IsOfFinOrder (r i))
    {m m' : I × Kˣ →₀ ℤ} (h : ∀ j, monomialSeries r j m = monomialSeries r j m') : m = m' := by
  classical
  suffices ∀ n : I × Kˣ →₀ ℤ, (∀ j, monomialSeries r j n = 0) → n = 0 from
    sub_eq_zero.mp (this (m - m') fun j => by rw [map_sub, h j, sub_self])
  intro n hn
  ext ⟨j, a⟩
  let A : Multiset Kˣ := ∑ x ∈ n.support.filter (·.1 = j), (n x).toNat • {x.2}
  let B : Multiset Kˣ := ∑ x ∈ n.support.filter (·.1 = j), (-n x).toNat • {x.2}
  let pe : (b : Kˣ → Kˣ) → Multiset Kˣ → (PowerSeries K)ˣ := fun b M =>
    (M.map fun a => linearUnit (b a)).prod
  have hsplit : monomialSeries r j n =
      Additive.ofMul (∏ x ∈ n.support.filter (·.1 = j), variableSeries (r j) x.2 ^ n x) := by
    conv_lhs => rw [← n.sum_single, map_finsuppSum]
    rw [Finsupp.sum, ofMul_prod, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [monomialSeries_single]
    split_ifs with hx
    · rw [hx, ofMul_zpow]
    · simp
  have hvar : ∀ (M : Multiset Kˣ), (M.map fun a => variableSeries (r j) a).prod =
      constUnit (r j) ^ Multiset.card M * pe (· * (r j)⁻¹) M * (pe (· * r j) M)⁻¹ := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp [pe]
    | cons b M ih =>
      simp only [pe, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_inv, pow_succ]
      rw [ih, variableSeries]
      simp only [pe, mul_comm, mul_left_comm, mul_assoc]
  have hpow : ∀ (s : Finset (I × Kˣ)) (e : I × Kˣ → ℕ),
      ((∑ x ∈ s, e x • ({x.2} : Multiset Kˣ)).map fun a => variableSeries (r j) a).prod =
        ∏ x ∈ s, variableSeries (r j) x.2 ^ e x := by
    intro s e
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.prod_insert hx, Multiset.map_add, Multiset.prod_add, ih,
        Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_singleton, Multiset.prod_singleton]
  have hAB : (A.map fun a => variableSeries (r j) a).prod =
      (B.map fun a => variableSeries (r j) a).prod := by
    rw [hpow, hpow, ← div_eq_one, ← Finset.prod_div_distrib]
    have h0 := hsplit.symm.trans (hn j)
    rw [ofMul_eq_zero] at h0
    refine (Finset.prod_congr rfl fun x _ => ?_).trans h0
    rw [← zpow_natCast, ← zpow_natCast, div_eq_mul_inv, ← zpow_sub]
    congr 1
    omega
  rw [hvar, hvar] at hAB
  have hcc : ∀ (b : Kˣ → Kˣ) (M : Multiset Kˣ), constantCoeff (pe b M : PowerSeries K) = 1 := by
    intro b M
    induction M using Multiset.induction_on with
    | empty => simp [pe]
    | cons a M ih => simp only [pe, Multiset.map_cons, Multiset.prod_cons] at ih ⊢; simp [ih]
  have hcard : Multiset.card A = Multiset.card B := by
    have h0 := congrArg (Units.map (constantCoeff : PowerSeries K →+* K).toMonoidHom) hAB
    have hpe : ∀ b M, Units.map (constantCoeff : PowerSeries K →+* K).toMonoidHom (pe b M) = 1 :=
      fun b M => Units.ext (hcc b M)
    have hcu : Units.map (constantCoeff : PowerSeries K →+* K).toMonoidHom (constUnit (r j)) =
        r j := Units.ext (constantCoeff_C _)
    simp only [map_mul, map_inv, map_pow, hpe, hcu, mul_one, inv_one] at h0
    exact injective_pow_iff_not_isOfFinOrder.mpr (hr j) h0
  rw [hcard, mul_assoc, mul_assoc, mul_right_inj, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_eq_div_iff_mul_eq_mul] at hAB
  have hS := add_eq_add_of_series_eq (hr j) (A := A) (B := B) (A' := 0) (B' := 0) (by
    have hcoe : ∀ (b : Kˣ → Kˣ) (M : Multiset Kˣ), (pe b M : PowerSeries K) =
        (((M.map fun a => 1 - Polynomial.C (b a : K) * Polynomial.X).prod : Polynomial K) :
          PowerSeries K) := by
      intro b M
      induction M using Multiset.induction_on with
      | empty => simp [pe]
      | cons a M ih =>
        simp only [pe, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
        simp [ih]
    refine Polynomial.coe_injective K ?_
    simp only [Polynomial.coe_mul, add_zero, zero_add, ← hcoe]
    rw [mul_comm ((pe (· * r j) A : PowerSeries K))]
    exact congrArg Units.val hAB)
  rw [add_zero, zero_add] at hS
  by_cases hmem : (j, a) ∈ n.support
  · have hcount : ∀ e : I × Kˣ → ℕ,
        (∑ x ∈ n.support.filter (·.1 = j), e x • ({x.2} : Multiset Kˣ)).count a = e (j, a) := by
      intro e
      rw [Multiset.count_sum', Finset.sum_eq_single (j, a)]
      · simp
      · rintro ⟨l, b⟩ hx hne
        obtain rfl : l = j := (Finset.mem_filter.mp hx).2
        have : a ≠ b := fun hab => hne (by rw [hab])
        simp [this]
      · exact fun hx => absurd (Finset.mem_filter.mpr ⟨hmem, show (j, a).1 = j from rfl⟩) hx
    have := congrArg (Multiset.count a) hS
    rw [hcount, hcount] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  · exact Finsupp.notMem_support_iff.mp hmem

end QuantumAffine
