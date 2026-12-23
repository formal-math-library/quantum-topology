/-
The coefficients of `(q - 1)ⁿ` in the coloured Jones polynomials of a knot are polynomials in the
square of the colour.
-/
import Canon.ColoredJones.OfLink
import Canon.MelvinMorton.IntegralExpansion
import Canon.Lemmas.ColoredJones.Closure
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.ColoredJones.TorusKnotLimit
import Canon.Lemmas.ColoredJones.TrefoilSum
import Canon.Lemmas.MelvinMorton.KnotExpansion
import Canon.Lemmas.MelvinMorton.IntegralExpansion
import Canon.Lemmas.MelvinMorton.RationalExpansion

/-!
# The Melvin–Morton expansion of a knot in powers of the colour and of `q - 1`

The coloured Jones polynomials `V_N(K; q)`, `N = 1, 2, …`, of a knot `K` of the 3-sphere, with
the value `1` on the unknot, are Laurent polynomials in `q`. This file shows that the coefficient
of `(q - 1)ⁿ` in `V_N(K; q)` is, as a function of the colour `N`, a polynomial in `N²` of degree
at most `n / 2` with rational coefficients, and that there is only one such polynomial.

The proof goes through the integral Melvin–Morton expansion of a braid word of the knot, a power
series in `q - 1` and `α²` that gives back `V_N(K; q)` at `α² = q ^ N + q ^ (-N) - 2`: the
coefficients of this series in powers of `q - 1` are polynomials in `N²`.

## Main results

* `MelvinMorton.isPolynomialInSq_coeff_specialize`: the coefficients of the value of a series in
  `q - 1` and `α²` at `α² = q ^ N + q ^ (-N) - 2` are polynomials in `N²`.
* `MelvinMorton.exists_isFamilyExpansion_ofLink`: the coloured Jones polynomials of a knot of the
  3-sphere are Laurent polynomials in `q` and have an integral Melvin–Morton expansion.
* `MelvinMorton.existsUnique_polynomial_coeff_expandAtOne_ofLink`: the polynomial in `N²` that
  gives the coefficients of `(q - 1)ⁿ` exists and is unique.
-/

open scoped Manifold

namespace MelvinMorton

/-! ### Sequences of integers that are polynomials in `N²` -/

/-- The integers `a N`, `N = 0, 1, …`, are the values at `N²` of one polynomial of degree at most
`d` with rational coefficients. -/
def IsPolynomialInSq (d : ℕ) (a : ℕ → ℤ) : Prop :=
  ∃ r : Polynomial ℚ, r.natDegree ≤ d ∧ ∀ N : ℕ, (a N : ℚ) = r.eval ((N : ℚ) ^ 2)

/-- A polynomial in `N²` of degree at most `d` has degree at most `d'` for every `d' ≥ d`. -/
theorem IsPolynomialInSq.mono {d d' : ℕ} {a : ℕ → ℤ} (h : IsPolynomialInSq d a) (hd : d ≤ d') :
    IsPolynomialInSq d' a := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr.trans hd, h⟩

/-- A constant sequence is a polynomial in `N²` of degree `0`. -/
theorem isPolynomialInSq_const (c : ℤ) : IsPolynomialInSq 0 fun _ => c :=
  ⟨Polynomial.C (c : ℚ), by simp, fun N => by simp⟩

/-- The sum of two polynomials in `N²` of degree at most `d` is one. -/
theorem IsPolynomialInSq.add {d : ℕ} {a b : ℕ → ℤ} (ha : IsPolynomialInSq d a)
    (hb : IsPolynomialInSq d b) : IsPolynomialInSq d fun N => a N + b N := by
  obtain ⟨r, hr, ha⟩ := ha
  obtain ⟨s, hs, hb⟩ := hb
  exact ⟨r + s, (Polynomial.natDegree_add_le _ _).trans (max_le hr hs), fun N => by
    rw [Int.cast_add, ha, hb, Polynomial.eval_add]⟩

/-- The product of polynomials in `N²` of degrees at most `d` and `e` is one of degree at most
`d + e`. -/
theorem IsPolynomialInSq.mul {d e : ℕ} {a b : ℕ → ℤ} (ha : IsPolynomialInSq d a)
    (hb : IsPolynomialInSq e b) : IsPolynomialInSq (d + e) fun N => a N * b N := by
  obtain ⟨r, hr, ha⟩ := ha
  obtain ⟨s, hs, hb⟩ := hb
  exact ⟨r * s, Polynomial.natDegree_mul_le.trans (add_le_add hr hs), fun N => by
    rw [Int.cast_mul, ha, hb, Polynomial.eval_mul]⟩

/-- A finite sum of polynomials in `N²` of degree at most `d` is one. -/
theorem IsPolynomialInSq.sum {ι : Type*} {s : Finset ι} {d : ℕ} {a : ι → ℕ → ℤ}
    (h : ∀ i ∈ s, IsPolynomialInSq d (a i)) : IsPolynomialInSq d fun N => ∑ i ∈ s, a i N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isPolynomialInSq_const 0).mono (Nat.zero_le d)
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h1

/-- An even polynomial with rational coefficients, of degree at most `d`, is a polynomial of
degree at most `d / 2` in the square of its variable. -/
theorem exists_eval_sq_eq_of_comp_neg_X {p : Polynomial ℚ}
    (hp : p.comp (-Polynomial.X) = p) {d : ℕ} (hd : p.natDegree ≤ d) :
    ∃ r : Polynomial ℚ, r.natDegree ≤ d / 2 ∧ ∀ x : ℚ, p.eval x = r.eval (x ^ 2) := by
  have hodd : ∀ n : ℕ, ¬ 2 ∣ n → p.coeff n = 0 := by
    intro n hn
    have h1 := congrArg (fun f : Polynomial ℚ => f.coeff n) hp
    have h2 : (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X := by simp
    simp only [h2, Polynomial.comp_C_mul_X_coeff] at h1
    have h3 : (-1 : ℚ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
    rw [h3] at h1
    linarith
  have he : Polynomial.expand ℚ 2 (Polynomial.contract 2 p) = p := by
    ext n
    rw [Polynomial.coeff_expand (by norm_num), Polynomial.coeff_contract (by norm_num)]
    split_ifs with h2
    · rw [Nat.div_mul_cancel h2]
    · exact (hodd n h2).symm
  refine ⟨Polynomial.contract 2 p, ?_, fun x => ?_⟩
  · have h1 := Polynomial.natDegree_expand 2 (Polynomial.contract 2 p)
    rw [he] at h1
    omega
  · conv_lhs => rw [← he]
    rw [Polynomial.expand_eval]

/-- The sum of the binomial coefficients `N` choose `k` and `-N` choose `k` is a polynomial in
`N²` of degree at most `k / 2`. -/
theorem isPolynomialInSq_choose_add_choose_neg (k : ℕ) :
    IsPolynomialInSq (k / 2) fun N => Ring.choose (N : ℤ) k + Ring.choose (-(N : ℤ)) k := by
  set D : Polynomial ℚ := (descPochhammer ℤ k).map (Int.castRingHom ℚ) with hD
  have hdeg : D.natDegree ≤ k :=
    (Polynomial.natDegree_map_le).trans (descPochhammer_natDegree ℤ k).le
  have hch : ∀ z : ℤ, ((Ring.choose z k : ℤ) : ℚ) = (k.factorial : ℚ)⁻¹ * D.eval (z : ℚ) := by
    intro z
    have h1 := Ring.map_choose (Int.castRingHom ℚ) z k
    rw [eq_intCast, eq_intCast] at h1
    rw [h1, Ring.choose_eq_smul, smul_eq_mul, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map]
    rfl
  set p : Polynomial ℚ :=
    Polynomial.C ((k.factorial : ℚ)⁻¹) * (D + D.comp (-Polynomial.X)) with hp
  have hcomp : p.comp (-Polynomial.X) = p := by
    rw [hp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp, Polynomial.comp_assoc,
      Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X, add_comm]
  have hpd : p.natDegree ≤ k := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_add_le _ _).trans (max_le hdeg ?_))
    refine Polynomial.natDegree_comp_le.trans ?_
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    exact hdeg
  obtain ⟨r, hr, hrp⟩ := exists_eval_sq_eq_of_comp_neg_X hcomp hpd
  refine ⟨r, hr, fun N => ?_⟩
  rw [← hrp, Int.cast_add, hch, hch, hp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, mul_add]
  push_cast
  rfl

/-- The coefficient of `(q - 1) ^ k` in `q ^ N + q ^ (-N) - 2` is a polynomial in `N²` of degree
at most `k / 2`. -/
theorem isPolynomialInSq_coeff_alphaSq (k : ℕ) :
    IsPolynomialInSq (k / 2) fun N => PowerSeries.coeff k (alphaSq N) := by
  have h := (isPolynomialInSq_choose_add_choose_neg k).add
    ((isPolynomialInSq_const (-PowerSeries.coeff k (2 : PowerSeries ℤ))).mono (Nat.zero_le _))
  simpa only [coeff_alphaSq, sub_eq_add_neg] using h

/-- The coefficient of `(q - 1) ^ l` in a power of `q ^ N + q ^ (-N) - 2` is a polynomial in `N²`
of degree at most `l / 2`. -/
theorem isPolynomialInSq_coeff_alphaSq_pow (j l : ℕ) :
    IsPolynomialInSq (l / 2) fun N => PowerSeries.coeff l (alphaSq N ^ j) := by
  induction j generalizing l with
  | zero =>
    simp only [pow_zero]
    exact (isPolynomialInSq_const (PowerSeries.coeff l (1 : PowerSeries ℤ))).mono (Nat.zero_le _)
  | succ j ih =>
    have h : ∀ N : ℕ, PowerSeries.coeff l (alphaSq N ^ (j + 1)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal l,
          PowerSeries.coeff p.1 (alphaSq N ^ j) * PowerSeries.coeff p.2 (alphaSq N) :=
      fun N => by rw [pow_succ, PowerSeries.coeff_mul]
    simp only [h]
    refine IsPolynomialInSq.sum fun p hp => ?_
    have hpl := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact ((ih p.1).mul (isPolynomialInSq_coeff_alphaSq p.2)).mono (by omega)

/-- The coefficient of `(q - 1) ^ l` in the value of a power series at `q ^ N + q ^ (-N) - 2` is
a polynomial in `N²` of degree at most `l / 2`. -/
theorem isPolynomialInSq_coeff_subst_alphaSq (f : PowerSeries ℤ) (l : ℕ) :
    IsPolynomialInSq (l / 2) fun N => PowerSeries.coeff l (f.subst (alphaSq N)) := by
  simp only [coeff_subst_eq_sum_range (constantCoeff_alphaSq _)]
  exact IsPolynomialInSq.sum fun j _ =>
    ((isPolynomialInSq_const (PowerSeries.coeff j f)).mul
      (isPolynomialInSq_coeff_alphaSq_pow j l)).mono (by omega)

/-- The coefficient of `(q - 1) ^ n` in the value at `α² = q ^ N + q ^ (-N) - 2` of a series in
`q - 1` and `α²` is a polynomial in `N²` of degree at most `n / 2`. -/
theorem isPolynomialInSq_coeff_specialize (F : PowerSeries (PowerSeries ℤ)) (n : ℕ) :
    IsPolynomialInSq (n / 2) fun N => PowerSeries.coeff n (specialize N F) := by
  simp only [specialize, PowerSeries.coeff_mk]
  refine IsPolynomialInSq.sum fun p hp => ?_
  have hpl := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  exact (isPolynomialInSq_coeff_subst_alphaSq _ p.2).mono (Nat.div_le_div_right (by omega))

/-- Two polynomials with rational coefficients that agree at the positive integers are equal. -/
theorem eq_of_forall_eval_natCast_eq {P Q : Polynomial ℚ}
    (h : ∀ N : ℕ, 1 ≤ N → P.eval (N : ℚ) = Q.eval (N : ℚ)) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q
    (Set.Infinite.mono (s := Set.range fun N : ℕ => ((N + 1 : ℕ) : ℚ)) ?_
      (Set.infinite_range_of_injective ?_))
  · rintro _ ⟨N, rfl⟩
    exact h (N + 1) (by omega)
  · intro a b hab
    have h0 : ((a + 1 : ℕ) : ℚ) = ((b + 1 : ℕ) : ℚ) := hab
    have h1 : a + 1 = b + 1 := by exact_mod_cast h0
    omega

/-- Two polynomials with rational coefficients that agree at the squares of the positive integers
are equal. -/
theorem eq_of_forall_eval_sq_eq {P Q : Polynomial ℚ}
    (h : ∀ N : ℕ, 1 ≤ N → P.eval ((N : ℚ) ^ 2) = Q.eval ((N : ℚ) ^ 2)) : P = Q := by
  apply Polynomial.expand_injective (R := ℚ) (n := 2) (by norm_num)
  exact eq_of_forall_eval_natCast_eq fun N hN => by
    rw [Polynomial.expand_eval, Polynomial.expand_eval, h N hN]

/-- Replacing `q` by `T⁻⁴` and then `T` by `T⁻¹` is the same as replacing `q` by `T⁴`. -/
theorem invert_mapDomain_neg_four_mul (V : LaurentPolynomial ℤ) :
    LaurentPolynomial.invert (AddMonoidAlgebra.mapDomain (fun k : ℤ => -(4 * k)) V) =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V := by
  induction V using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add, map_add,
      hp, hq]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
    rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T, map_mul,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, neg_neg]

/-! ### Knots of the 3-sphere -/

/-- Exchanging every generator of a braid word with its inverse does not change the permutation
of the strands. -/
theorem strandPerm_map_not {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    Braid.strandPerm (w.map fun x => (x.1, !x.2)) = Braid.strandPerm w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons, Braid.strandPerm_cons, Braid.strandPerm_cons, ih]

/-- **The coloured Jones polynomials of a knot of the 3-sphere have an integral Melvin–Morton
expansion.**  For a knot `K` of the 3-sphere there are Laurent polynomials `J N` in `q`, which
give the coloured Jones polynomials `ColoredJones.ofLink K N` of the colours `N ≥ 1` when `q` is
replaced by `T⁴`, and a series `F` in `q - 1` and `α²` that gives back the expansion of every
`J N` in powers of `q - 1` at `α² = q ^ N + q ^ (-N) - 2`. -/
theorem exists_isFamilyExpansion_ofLink
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (J : ℕ → LaurentPolynomial ℤ) (F : PowerSeries (PowerSeries ℤ)),
      (∀ N : ℕ, 1 ≤ N →
        AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) (J N) = ColoredJones.ofLink K N) ∧
      IsFamilyExpansion J F := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K₀
  obtain ⟨hm, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w K₀ hw
  obtain ⟨m, rfl⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
  have hcyc' : (Braid.strandPerm (w.map fun x => (x.1, !x.2))).IsCycleOn Set.univ := by
    rw [strandPerm_map_not]
    exact hcyc
  obtain ⟨P, d, dinv, -, -, -, J, hJ, hF⟩ :=
    exists_isIntegralExpansion_ratSeries hm (w.map fun x => (x.1, !x.2)) hcyc'
  refine ⟨J, _, fun N hN => ?_, hF⟩
  rw [hJ N hN, ColoredJones.normalized_mirror,
    ← ColoredJones.ofLink_eq_invert_normalized hw hK₀.symm N]

/-- **The coefficients of the coloured Jones polynomials in powers of `q - 1` are polynomials in
the square of the colour.**  For a knot `K` of the 3-sphere and every `n` there is a polynomial
`P` of degree at most `n / 2` with rational coefficients such that, for every colour `N ≥ 1`, the
coloured Jones polynomial `ColoredJones.ofLink K N` is a Laurent polynomial `V` in `q = T⁴` and
the coefficient of `(q - 1) ^ n` in `V` is `P(N²)`. -/
theorem exists_polynomial_coeff_expandAtOne_ofLink
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n / 2 ∧ ∀ N : ℕ, 1 ≤ N → ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ColoredJones.ofLink K N ∧
        ((PowerSeries.coeff n (expandAtOne V) : ℤ) : ℚ) = P.eval ((N : ℚ) ^ 2) := by
  obtain ⟨J, F, hJ, hF⟩ := exists_isFamilyExpansion_ofLink K
  obtain ⟨P, hP, hPN⟩ := isPolynomialInSq_coeff_specialize F n
  exact ⟨P, hP, fun N hN => ⟨J N, hJ N hN, by rw [← hF N hN, hPN]⟩⟩

/-- **The Melvin–Morton expansion of a knot exists and is unique.**  For a knot `K` of the
3-sphere and every `n` exactly one polynomial `P` with rational coefficients gives, for every
colour `N ≥ 1`, the coefficient of `(q - 1) ^ n` in the coloured Jones polynomial of `K`, a
Laurent polynomial `V` in `q = T⁴`, as `P(N²)`. -/
theorem existsUnique_polynomial_coeff_expandAtOne_ofLink
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) :
    ∃! P : Polynomial ℚ, ∀ N : ℕ, 1 ≤ N → ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ColoredJones.ofLink K N ∧
        ((PowerSeries.coeff n (expandAtOne V) : ℤ) : ℚ) = P.eval ((N : ℚ) ^ 2) := by
  obtain ⟨P, -, hP⟩ := exists_polynomial_coeff_expandAtOne_ofLink K n
  refine ⟨P, hP, fun Q hQ => eq_of_forall_eval_sq_eq fun N hN => ?_⟩
  obtain ⟨V, hV, hVP⟩ := hP N hN
  obtain ⟨V', hV', hVQ⟩ := hQ N hN
  have hVV : V' = V := mapDomain_four_mul_injective (hV'.trans hV.symm)
  rw [← hVQ, ← hVP, hVV]

/-! ### The unknot, the colour `1` and the trefoils -/

/-- The unknot of the 3-sphere has the coloured Jones polynomial `1` for every colour `N ≥ 1`. -/
theorem ofLink_unknot (N : ℕ) (hN : 1 ≤ N) : ColoredJones.ofLink Knot.unknot.toSphere N = 1 := by
  rw [ColoredJones.ofLink_eq_invert_normalized ColoredJones.isClosure_mk_nil_unknot
    (Knot.Link.IsotopicB.refl _) N, ColoredJones.normalized_one_nil N hN, map_one]

/-- For the colour `0`, which is not the dimension of a representation, the unknot of the
3-sphere has the polynomial `0`. -/
theorem ofLink_unknot_zero : ColoredJones.ofLink Knot.unknot.toSphere 0 = 0 := by
  rw [ColoredJones.ofLink_eq_invert_normalized ColoredJones.isClosure_mk_nil_unknot
    (Knot.Link.IsotopicB.refl _) 0]
  have h := ColoredJones.normalized_zero_succ 0 ([] : List (Fin (0 + 1 - 1) × Bool))
  rw [show ColoredJones.normalized 0 1 ([] : List (Fin (1 - 1) × Bool)) = 0 from h, map_zero]

/-- For the colour `1`, the trivial representation, every knot of the 3-sphere has the coloured
Jones polynomial `1`. -/
theorem ofLink_colour_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ColoredJones.ofLink K 1 = 1 := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K₀
  rw [ColoredJones.ofLink_eq_invert_normalized hw hK₀.symm 1, ColoredJones.normalized_colour_one,
    map_one]

/-- Isotopic knots of the 3-sphere have the same coloured Jones polynomials. -/
theorem ofLink_eq_of_isotopic
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsotopicB K') (N : ℕ) : ColoredJones.ofLink K N = ColoredJones.ofLink K' N := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K₀
  rw [ColoredJones.ofLink_eq_invert_normalized hw hK₀.symm N,
    ColoredJones.ofLink_eq_invert_normalized hw (hK₀.symm.trans h) N]

/-- The right-handed trefoil has, for the colour `2`, the polynomial `q⁻¹ + q⁻³ - q⁻⁴` in
`q = T⁴`. -/
theorem ofLink_rightTrefoil_two :
    ColoredJones.ofLink Knot.rightTrefoil.toSphere 2 =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k)
        (LaurentPolynomial.T (-1) + LaurentPolynomial.T (-3) - LaurentPolynomial.T (-4) :
          LaurentPolynomial ℤ) := by
  rw [ColoredJones.ofLink_eq_invert_normalized ColoredJones.isClosure_mk_cube_rightTrefoil
    (Knot.Link.IsotopicB.refl _) 2, ColoredJones.normalized_rightTrefoil_eq_sum]
  simp only [mapDomain_four_mul_eq_mapDomainRingHom, map_sub, map_add]
  simp only [← mapDomain_four_mul_eq_mapDomainRingHom, mapDomain_four_mul_T]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, zero_add]
  norm_num
  rw [sub_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  norm_num
  abel

/-- The left-handed trefoil has the coloured Jones polynomials of the right-handed trefoil with
`T⁻¹` in place of `T`. -/
theorem ofLink_leftTrefoil (N : ℕ) :
    ColoredJones.ofLink Knot.leftTrefoil.toSphere N =
      LaurentPolynomial.invert (ColoredJones.ofLink Knot.rightTrefoil.toSphere N) := by
  rw [ColoredJones.ofLink_eq_invert_normalized ColoredJones.isClosure_mk_inv_cube_leftTrefoil
    (Knot.Link.IsotopicB.refl _) N,
    ColoredJones.ofLink_eq_invert_normalized ColoredJones.isClosure_mk_cube_rightTrefoil
      (Knot.Link.IsotopicB.refl _) N]
  exact congrArg _ (ColoredJones.normalized_mirror N 1
    [((0 : Fin (1 + 1 - 1)), true), (0, true), (0, true)])

/-- The left-handed trefoil has, for the colour `2`, the polynomial `q + q³ - q⁴` in
`q = T⁴`. -/
theorem ofLink_leftTrefoil_two :
    ColoredJones.ofLink Knot.leftTrefoil.toSphere 2 =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k)
        (LaurentPolynomial.T 1 + LaurentPolynomial.T 3 - LaurentPolynomial.T 4 :
          LaurentPolynomial ℤ) := by
  rw [ofLink_leftTrefoil, ofLink_rightTrefoil_two]
  simp only [mapDomain_four_mul_eq_mapDomainRingHom, map_sub, map_add]
  simp only [← mapDomain_four_mul_eq_mapDomainRingHom, mapDomain_four_mul_T,
    LaurentPolynomial.invert_T]
  norm_num

/-- A polynomial that gives the coefficients of `(q - 1) ^ n` in the coloured Jones polynomials
of a knot of the 3-sphere as its values at the squares of the colours has the value `1` at `1`
for `n = 0` and the value `0` for `n ≥ 1`: the polynomial of the colour `1` is `1`. -/
theorem eval_one_of_forall
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {n : ℕ}
    {P : Polynomial ℚ}
    (h : ∀ N : ℕ, 1 ≤ N → ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ColoredJones.ofLink K N ∧
        ((PowerSeries.coeff n (expandAtOne V) : ℤ) : ℚ) = P.eval ((N : ℚ) ^ 2)) :
    P.eval 1 = if n = 0 then 1 else 0 := by
  obtain ⟨V, hV, hc⟩ := h 1 le_rfl
  rw [ofLink_colour_one, ← mapDomain_four_mul_one] at hV
  rw [mapDomain_four_mul_injective hV, map_one, PowerSeries.coeff_one, Nat.cast_one,
    one_pow] at hc
  rw [← hc]
  split_ifs <;> simp

/-- A polynomial of degree at most `1` with rational coefficients is determined by its values at
`1` and at `4`. -/
theorem eq_of_natDegree_le_one {P : Polynomial ℚ} (hP : P.natDegree ≤ 1) {a b : ℚ}
    (h1 : P.eval 1 = a) (h4 : P.eval 4 = b) :
    P = Polynomial.C ((b - a) / 3) * Polynomial.X + Polynomial.C ((4 * a - b) / 3) := by
  have h := Polynomial.eq_X_add_C_of_natDegree_le_one hP
  rw [h, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C] at h1 h4
  rw [h]
  congr 2 <;> [skip; skip] <;> congr 1 <;> linarith

/-- The Melvin–Morton polynomials of the right-handed trefoil for the orders `2` and `3` in
`q - 1`: a polynomial that gives the coefficient of `(q - 1)²` in its coloured Jones polynomials
as the value at `N²` is `1 - X`, and one that gives the coefficient of `(q - 1)³` is
`3 X - 3`. -/
theorem eq_of_forall_rightTrefoil {P : Polynomial ℚ} :
    ((∀ N : ℕ, 1 ≤ N → ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V =
          ColoredJones.ofLink Knot.rightTrefoil.toSphere N ∧
        ((PowerSeries.coeff 2 (expandAtOne V) : ℤ) : ℚ) = P.eval ((N : ℚ) ^ 2)) →
      P = Polynomial.C (-1) * Polynomial.X + Polynomial.C 1) ∧
    ((∀ N : ℕ, 1 ≤ N → ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V =
          ColoredJones.ofLink Knot.rightTrefoil.toSphere N ∧
        ((PowerSeries.coeff 3 (expandAtOne V) : ℤ) : ℚ) = P.eval ((N : ℚ) ^ 2)) →
      P = Polynomial.C 3 * Polynomial.X + Polynomial.C (-3)) := by
  have key : ∀ n : ℕ, n / 2 = 1 → (∀ N : ℕ, 1 ≤ N → ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V =
          ColoredJones.ofLink Knot.rightTrefoil.toSphere N ∧
        ((PowerSeries.coeff n (expandAtOne V) : ℤ) : ℚ) = P.eval ((N : ℚ) ^ 2)) →
      P.natDegree ≤ 1 ∧ P.eval 1 = (if n = 0 then 1 else 0) ∧
        P.eval 4 = ((PowerSeries.coeff n (expandAtOne (LaurentPolynomial.T (-1) +
          LaurentPolynomial.T (-3) - LaurentPolynomial.T (-4))) : ℤ) : ℚ) := by
    intro n hn h
    obtain ⟨Q, hQ, hQN⟩ :=
      exists_polynomial_coeff_expandAtOne_ofLink Knot.rightTrefoil.toSphere n
    have hPQ : P = Q :=
      (existsUnique_polynomial_coeff_expandAtOne_ofLink Knot.rightTrefoil.toSphere n).unique h hQN
    refine ⟨by rw [hPQ, ← hn]; exact hQ, eval_one_of_forall _ h, ?_⟩
    obtain ⟨V, hV, hc⟩ := h 2 (by norm_num)
    rw [ofLink_rightTrefoil_two] at hV
    rw [mapDomain_four_mul_injective hV] at hc
    rw [hc]
    norm_num
  have c2 : PowerSeries.coeff 2 (expandAtOne (LaurentPolynomial.T (-1) +
      LaurentPolynomial.T (-3) - LaurentPolynomial.T (-4))) = -3 := by
    simp only [map_add, map_sub, coeff_expandAtOne_T]
    decide
  have c3 : PowerSeries.coeff 3 (expandAtOne (LaurentPolynomial.T (-1) +
      LaurentPolynomial.T (-3) - LaurentPolynomial.T (-4))) = 9 := by
    simp only [map_add, map_sub, coeff_expandAtOne_T]
    decide
  constructor
  · intro h
    obtain ⟨hd, h1, h4⟩ := key 2 (by norm_num) h
    rw [c2] at h4
    rw [eq_of_natDegree_le_one hd h1 h4]
    norm_num
  · intro h
    obtain ⟨hd, h1, h4⟩ := key 3 (by norm_num) h
    rw [c3] at h4
    rw [eq_of_natDegree_le_one hd h1 h4]
    norm_num

/-- The Melvin–Morton polynomials of the left-handed trefoil for the orders `2` and `3` in
`q - 1`: a polynomial that gives the coefficient of `(q - 1)²`, or of `(q - 1)³`, in its
coloured Jones polynomials as the value at `N²` is `1 - X`. -/
theorem eq_of_forall_leftTrefoil {P : Polynomial ℚ} {n : ℕ} (hn : n = 2 ∨ n = 3)
    (h : ∀ N : ℕ, 1 ≤ N → ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V =
          ColoredJones.ofLink Knot.leftTrefoil.toSphere N ∧
        ((PowerSeries.coeff n (expandAtOne V) : ℤ) : ℚ) = P.eval ((N : ℚ) ^ 2)) :
    P = Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 := by
  obtain ⟨Q, hQ, hQN⟩ := exists_polynomial_coeff_expandAtOne_ofLink Knot.leftTrefoil.toSphere n
  have hPQ : P = Q :=
    (existsUnique_polynomial_coeff_expandAtOne_ofLink Knot.leftTrefoil.toSphere n).unique h hQN
  have hd : P.natDegree ≤ 1 := by
    rw [hPQ]
    rcases hn with rfl | rfl <;> exact hQ
  have h1 := eval_one_of_forall _ h
  obtain ⟨V, hV, hc⟩ := h 2 (by norm_num)
  rw [ofLink_leftTrefoil_two] at hV
  rw [mapDomain_four_mul_injective hV] at hc
  have c : PowerSeries.coeff n (expandAtOne (LaurentPolynomial.T 1 +
      LaurentPolynomial.T 3 - LaurentPolynomial.T 4)) = -3 := by
    simp only [map_add, map_sub, coeff_expandAtOne_T]
    rcases hn with rfl | rfl <;> decide
  rw [c] at hc
  have h4 : P.eval 4 = -3 := by
    have h2 : ((2 : ℕ) : ℚ) ^ 2 = 4 := by norm_num
    rw [h2] at hc
    rw [← hc]
    norm_num
  have hn0 : n ≠ 0 := by rcases hn with rfl | rfl <;> norm_num
  rw [if_neg hn0] at h1
  rw [eq_of_natDegree_le_one hd h1 h4]
  norm_num

end MelvinMorton
