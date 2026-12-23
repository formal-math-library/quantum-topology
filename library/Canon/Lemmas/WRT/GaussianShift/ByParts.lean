/-
Integration by parts for the moments of a Gaussian that is cancelled by its exponential.
-/
import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Canon.Lemmas.WRT.GaussianShift.Moments

/-!
# Integration by parts against the exponential of the quadratic form

The moments of `exp (ħ ∑ n_x² / (2 c_x)) R` are an integral of `R` against a measure that is
invariant under translations, so a derivative can be moved from one factor to the other.  An
operator `∑ U_i (∂)` with constant term `1` whose higher parts kill `G` can therefore be dropped
beside the factor `G`.

## Main results

* `FormalGauss.HasDegreeLE.of_C_mul`
* `FormalGauss.moments_C_mul_expQuadratic_mul_diffOperator`
* `FormalGauss.moments_mul_expQuadratic_eq_of_diffOperator`,
  `FormalGauss.moments_mul_expQuadratic_eq_of_eq_sum_diffOperator`
* `FormalGauss.moments_expQuadratic_mul_translate`
-/

noncomputable section

open Finset MvPolynomial

namespace FormalGauss

variable {σ : Type*} {K : Type*} [Field K] {k : ℤ} {g : ℕ}
  {S : PowerSeries (MvPolynomial σ K)}

/-- A polynomial of degree at most `g` adds at most `g` to the excess of the degrees. -/
theorem hasDegreeLE_C {G : MvPolynomial σ K} (hG : G.totalDegree ≤ g) :
    HasDegreeLE g (PowerSeries.C G) ∧
      ∀ d e, (PowerSeries.coeff d (PowerSeries.C G)).coeff e ≠ 0 → e.degree ≤ d + g := by
  have key : ∀ d e, (PowerSeries.coeff d (PowerSeries.C G)).coeff e ≠ 0 →
      d = 0 ∧ e.degree ≤ g := fun d e he => by
    rw [PowerSeries.coeff_C] at he
    split_ifs at he with hd
    · exact ⟨hd, (le_totalDegree (mem_support_iff.2 he)).trans hG⟩
    · exact absurd (by simp) he
  exact ⟨fun d e he => by have := key d e he; omega, fun d e he => by have := key d e he; omega⟩

/-- The product with a polynomial of degree at most `g` of a series of excess at most `-g` has
moments. -/
theorem isSummable_C_mul {G : MvPolynomial σ K} (hG : G.totalDegree ≤ g)
    (hk : k + g ≤ 0) (h : HasDegreeLE k S) (hb : IsBounded S) :
    IsSummable (PowerSeries.C G * S) := by
  refine isSummable_iff.2 ⟨fun d e he => ?_, IsBounded.mul_left (hasDegreeLE_C hG).2 h hb⟩
  have := (hasDegreeLE_C hG).1.mul h d e he
  omega

/-- Where the product with a homogeneous polynomial has bounded degrees, the factor has. -/
theorem HasDegreeLE.of_C_mul {G : MvPolynomial σ K} (hG : G.IsHomogeneous g) (h0 : G ≠ 0)
    (h : HasDegreeLE k (PowerSeries.C G * S)) (hb : IsBounded (PowerSeries.C G * S)) :
    HasDegreeLE (k - g) S ∧ IsBounded S := by
  classical
  have key : ∀ d e, (PowerSeries.coeff d S).coeff e ≠ 0 →
      ∃ e', (PowerSeries.coeff d (PowerSeries.C G * S)).coeff e' ≠ 0 ∧
        e'.degree = g + e.degree := fun d e he => by
    set p := PowerSeries.coeff d S
    have hcomp : homogeneousComponent (g + e.degree) (G * p) =
        G * homogeneousComponent e.degree p := by
      conv_lhs => rw [← sum_homogeneousComponent p, mul_sum, map_sum]
      rw [sum_eq_single e.degree]
      · rw [homogeneousComponent_of_mem (hG.mul (homogeneousComponent_isHomogeneous _ p)), if_pos rfl]
      · intro i _ hi
        rw [homogeneousComponent_of_mem (hG.mul (homogeneousComponent_isHomogeneous _ p)),
          if_neg (by omega)]
      · intro hnot
        have : p.totalDegree < e.degree := by
          simpa using hnot
        exact absurd (le_totalDegree (mem_support_iff.2 he)) (by
          change ¬e.degree ≤ p.totalDegree
          omega)
    have hne : G * homogeneousComponent e.degree p ≠ 0 := mul_ne_zero h0 fun hz => he (by
      have := congrArg (coeff e) hz
      rwa [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at this)
    rw [← hcomp] at hne
    obtain ⟨e', he'⟩ := ne_zero_iff.1 hne
    rw [coeff_homogeneousComponent] at he'
    split_ifs at he' with hd
    · exact ⟨e', by rwa [PowerSeries.coeff_C_mul], hd⟩
    · exact absurd rfl he'
  refine ⟨fun d e he => ?_, fun N => ?_⟩
  · obtain ⟨e', he', hd⟩ := key d e he
    have := h d e' he'
    omega
  · obtain ⟨D, hD⟩ := hb N
    refine ⟨D, fun d e he hde => ?_⟩
    obtain ⟨e', he', hd⟩ := key d e he
    have := hD d e' he' (by omega)
    omega

variable [Fintype σ] [CharZero K] {c : σ → K} {R A B : PowerSeries (MvPolynomial σ K)}

/-- The exponential times a derivative is the derivative of the product less a linear factor. -/
theorem expQuadratic_mul_mapCoeff_pderiv (i : σ) (R : PowerSeries (MvPolynomial σ K)) :
    expQuadratic c * mapCoeff (pderiv i).toLinearMap R =
      mapCoeff (pderiv i).toLinearMap (expQuadratic c * R) +
        PowerSeries.C (MvPolynomial.C (-(1 / c i))) *
          (PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * (expQuadratic c * R))) := by
  rw [mapCoeff_pderiv_mul, mapCoeff_pderiv_expQuadratic, map_neg, map_neg]
  ring

/-- A derivative beside the exponential lowers the excess of the degrees. -/
theorem hasDegreeLE_expQuadratic_mul_pderiv (i : σ) (h : HasDegreeLE k (expQuadratic c * R))
    (hb : IsBounded (expQuadratic c * R)) :
    HasDegreeLE (k - 1) (expQuadratic c * mapCoeff (pderiv i).toLinearMap R) ∧
      IsBounded (expQuadratic c * mapCoeff (pderiv i).toLinearMap R) := by
  classical
  set A₀ : PowerSeries (MvPolynomial σ K) :=
    PowerSeries.X * PowerSeries.C (MvPolynomial.C (-(1 / c i)) * MvPolynomial.X i)
  have key : ∀ d e, (PowerSeries.coeff d A₀).coeff e ≠ 0 → d = 1 ∧ e.degree ≤ 1 :=
    fun d e he => by
      rcases d with _ | d
      · simp [A₀] at he
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C] at he
        split_ifs at he with hd
        · exact ⟨by omega, (le_totalDegree (mem_support_iff.2 he)).trans
            ((totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X]))⟩
        · exact absurd (by simp) he
  have hA : HasDegreeLE (-1) A₀ := fun d e he => by have := key d e he; omega
  have hA' : ∀ d e, (PowerSeries.coeff d A₀).coeff e ≠ 0 → e.degree ≤ d + 0 := fun d e he => by
    have := key d e he; omega
  have hd1 := h.mapCoeff (φ := (pderiv i).toLinearMap) (j := 1) (degree_le_of_coeff_pderiv i)
  have hd2 : IsBounded (mapCoeff (pderiv i).toLinearMap (expQuadratic c * R)) :=
    hb.mapCoeff fun p e he => by
      obtain ⟨e', he', hle⟩ := degree_le_of_coeff_pderiv i p e he
      exact ⟨e', he', by omega⟩
  have hsplit : PowerSeries.C (MvPolynomial.C (-(1 / c i))) *
      (PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * (expQuadratic c * R))) =
        A₀ * (expQuadratic c * R) := by
    simp only [A₀, map_mul]
    ring
  rw [expQuadratic_mul_mapCoeff_pderiv, hsplit]
  refine ⟨?_, hd2.add (IsBounded.mul_left hA' h hb)⟩
  have h2 := hA.mul h
  rw [show -1 + k = k - 1 by ring] at h2
  have h1 : HasDegreeLE (k - 1) (mapCoeff (pderiv i).toLinearMap (expQuadratic c * R)) :=
    fun d e he => by have := hd1 d e he; push_cast at this; omega
  exact h1.add h2

/-- **The moments of the exponential times a derivative vanish.** -/
theorem moments_expQuadratic_mul_pderiv (hc : ∀ x, c x ≠ 0) (i : σ)
    (hR : IsSummable (expQuadratic c * R)) :
    moments c (expQuadratic c * mapCoeff (pderiv i).toLinearMap R) = 0 := by
  classical
  have h := isSummable_iff.1 hR
  have hd : IsSummable (mapCoeff (pderiv i).toLinearMap (expQuadratic c * R)) := by
    refine isSummable_iff.2 ⟨?_, h.2.mapCoeff fun p e he => ?_⟩
    · have := h.1.mapCoeff (φ := (pderiv i).toLinearMap) (j := 1) (degree_le_of_coeff_pderiv i)
      intro d e he
      have := this d e he
      push_cast at this
      omega
    · obtain ⟨e', he', hle⟩ := degree_le_of_coeff_pderiv i p e he
      exact ⟨e', he', by omega⟩
  have hX : IsSummable
      (PowerSeries.X * (PowerSeries.C (MvPolynomial.X i) * (expQuadratic c * R))) := by
    rw [← mul_assoc]
    refine hR.expType_mul fun d e he => ?_
    rcases d with _ | d
    · simp at he
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C] at he
      split_ifs at he with hd
      · exact (le_totalDegree (mem_support_iff.2 he)).trans (by simp [totalDegree_X])
      · exact absurd (by simp) he
  rw [expQuadratic_mul_mapCoeff_pderiv, moments_add hd (hX.C_mul _), moments_C_mul hX,
    moments_X_mul_C_X_mul, ← mul_assoc, ← map_mul,
    show -(1 / c i) * c i = -1 by rw [neg_mul, one_div_mul_cancel (hc i)]]
  simp

omit [Fintype σ] [CharZero K] in
/-- The operator of a product on the coefficients. -/
theorem mapCoeff_diffOperator_X_mul (i : σ) (q : MvPolynomial σ K)
    (A : PowerSeries (MvPolynomial σ K)) :
    mapCoeff (diffOperator (MvPolynomial.X i * q)) A =
      mapCoeff (pderiv i).toLinearMap (mapCoeff (diffOperator q) A) := by
  ext1 d
  simp

/-- A monomial operator beside the exponential keeps a bound on the excess. -/
theorem hasDegreeLE_expQuadratic_mul_diffOperator (u : σ →₀ ℕ)
    (h : HasDegreeLE k (expQuadratic c * A)) (hb : IsBounded (expQuadratic c * A)) :
    HasDegreeLE (k - u.degree) (expQuadratic c * mapCoeff (diffOperator (monomial u 1)) A) ∧
      IsBounded (expQuadratic c * mapCoeff (diffOperator (monomial u 1)) A) := by
  induction u using Finsupp.induction with
  | zero =>
    have h0 : mapCoeff (diffOperator (monomial 0 (1 : K))) A = A := by ext1 d; simp
    rw [h0]
    exact ⟨by simpa using h, hb⟩
  | single_add i j u hi hj ih =>
    clear hi hj
    induction j with
    | zero => simpa using ih
    | succ j ihj =>
      obtain ⟨h1, h2⟩ := ihj
      have hm : monomial (Finsupp.single i (j + 1) + u) (1 : K) =
          MvPolynomial.X i * monomial (Finsupp.single i j + u) 1 := by
        rw [MvPolynomial.X, monomial_mul, one_mul, ← add_assoc, ← Finsupp.single_add, add_comm 1 j]
      obtain ⟨h3, h4⟩ := hasDegreeLE_expQuadratic_mul_pderiv i h1 h2
      rw [hm, mapCoeff_diffOperator_X_mul]
      refine ⟨fun d e he => ?_, h4⟩
      have := h3 d e he
      simp only [map_add, Finsupp.degree_single] at this ⊢
      push_cast at this ⊢
      omega

/-- Moving a monomial operator to the other factor. -/
theorem moments_C_mul_expQuadratic_mul_diffOperator_monomial (hc : ∀ x, c x ≠ 0) (u : σ →₀ ℕ) :
    ∀ (G : MvPolynomial σ K) (A : PowerSeries (MvPolynomial σ K)), G.totalDegree ≤ g →
      HasDegreeLE (-g) (expQuadratic c * A) → IsBounded (expQuadratic c * A) →
        moments c (PowerSeries.C G *
            (expQuadratic c * mapCoeff (diffOperator (monomial u 1)) A)) =
          PowerSeries.C ((-1 : K) ^ u.degree) *
            moments c (PowerSeries.C (diffOperator (monomial u 1) G) * (expQuadratic c * A)) := by
  induction u using Finsupp.induction with
  | zero =>
    intro G A _ _ _
    have h0 : mapCoeff (diffOperator (monomial 0 (1 : K))) A = A := by ext1 d; simp
    rw [h0]
    simp
  | single_add i j u hi hj ih =>
    clear hi hj
    induction j with
    | zero => simpa using ih
    | succ j ihj =>
      intro G A hG hA hAb
      set v := Finsupp.single i j + u with hv
      have hm : monomial (Finsupp.single i (j + 1) + u) (1 : K) =
          MvPolynomial.X i * monomial v 1 := by
        rw [MvPolynomial.X, monomial_mul, one_mul, hv, ← add_assoc, ← Finsupp.single_add,
          add_comm 1 j]
      obtain ⟨h1, h2⟩ := hasDegreeLE_expQuadratic_mul_diffOperator v hA hAb
      set A' := mapCoeff (diffOperator (monomial v 1)) A
      have hG' : (pderiv i G).totalDegree ≤ g := by
        refine Finset.sup_le fun e he => ?_
        obtain ⟨e', he', hle⟩ := degree_le_of_coeff_pderiv i G e (mem_support_iff.1 he)
        have := (le_totalDegree (mem_support_iff.2 he')).trans hG
        change e'.degree ≤ g at this
        change e.degree ≤ g
        omega
      have hR : IsSummable (expQuadratic c * (PowerSeries.C G * A')) := by
        rw [mul_left_comm]
        exact isSummable_C_mul hG (by omega) h1 h2
      have hsum₁ : IsSummable (PowerSeries.C (pderiv i G) * (expQuadratic c * A')) :=
        isSummable_C_mul hG' (by omega) h1 h2
      obtain ⟨h3, h4⟩ := hasDegreeLE_expQuadratic_mul_pderiv i h1 h2
      have hsum₂ : IsSummable
          (PowerSeries.C G * (expQuadratic c * mapCoeff (pderiv i).toLinearMap A')) :=
        isSummable_C_mul hG (by omega) h3 h4
      have h0 := moments_expQuadratic_mul_pderiv hc i hR
      rw [mapCoeff_pderiv_mul, mapCoeff_pderiv_C, mul_add, mul_left_comm (expQuadratic c),
        mul_left_comm (expQuadratic c) (PowerSeries.C G), moments_add hsum₁ hsum₂] at h0
      rw [hm, mapCoeff_diffOperator_X_mul, mul_comm (MvPolynomial.X i) (monomial v 1),
        diffOperator_mul (monomial v 1), diffOperator_X, eq_neg_of_add_eq_zero_right h0,
        ihj (pderiv i G) A hG' hA hAb]
      have hdeg : (Finsupp.single i (j + 1) + u).degree = v.degree + 1 := by
        simp only [hv, map_add, Finsupp.degree_single]
        omega
      rw [hdeg, pow_succ, map_mul, map_neg, map_one (PowerSeries.C (R := K))]
      ring

/-- **Integration by parts**: a homogeneous operator moves to the other factor with the sign of
its degree. -/
theorem moments_C_mul_expQuadratic_mul_diffOperator (hc : ∀ x, c x ≠ 0) {G q : MvPolynomial σ K}
    {j : ℕ} (hq : q.IsHomogeneous j) (hG : G.totalDegree ≤ g)
    (hA : HasDegreeLE (-g) (expQuadratic c * A)) (hAb : IsBounded (expQuadratic c * A)) :
    IsSummable (PowerSeries.C G * (expQuadratic c * mapCoeff (diffOperator q) A)) ∧
      moments c (PowerSeries.C G * (expQuadratic c * mapCoeff (diffOperator q) A)) =
        PowerSeries.C ((-1 : K) ^ j) *
          moments c (PowerSeries.C (diffOperator q G) * (expQuadratic c * A)) := by
  classical
  set W : (σ →₀ ℕ) → PowerSeries (MvPolynomial σ K) := fun u =>
    PowerSeries.C G * (expQuadratic c * mapCoeff (diffOperator (monomial u 1)) A)
  set V : (σ →₀ ℕ) → PowerSeries (MvPolynomial σ K) := fun u =>
    PowerSeries.C (diffOperator (monomial u 1) G) * (expQuadratic c * A)
  have hW : ∀ u, IsSummable (W u) := fun u =>
    isSummable_C_mul hG (by omega) (hasDegreeLE_expQuadratic_mul_diffOperator u hA hAb).1
      (hasDegreeLE_expQuadratic_mul_diffOperator u hA hAb).2
  have hV : ∀ u, IsSummable (V u) := fun u => isSummable_C_mul (k := -g) (g := g) (by
      refine Finset.sup_le fun e he => ?_
      change e.degree ≤ g
      obtain ⟨e', he', hd⟩ := exists_coeff_ne_zero_of_diffOperator
        (isHomogeneous_monomial (σ := σ) (1 : K) rfl) (mem_support_iff.1 he)
      have := (le_totalDegree (mem_support_iff.2 he')).trans hG
      change e'.degree ≤ g at this
      omega) (by omega) hA hAb
  have hmono : ∀ u, monomial u (q.coeff u) = C (q.coeff u) * monomial u (1 : K) := fun u => by
    rw [C_mul_monomial, mul_one]
  have hsplit : PowerSeries.C G * (expQuadratic c * mapCoeff (diffOperator q) A) =
      ∑ u ∈ q.support, PowerSeries.C (C (q.coeff u)) * W u := by
    have hq' : mapCoeff (diffOperator q) A = ∑ u ∈ q.support,
        PowerSeries.C (C (q.coeff u)) * mapCoeff (diffOperator (monomial u 1)) A := by
      ext1 d
      conv_lhs => rw [coeff_mapCoeff, q.as_sum, map_sum, LinearMap.sum_apply]
      rw [map_sum]
      exact sum_congr rfl fun u _ => by
        rw [PowerSeries.coeff_C_mul, coeff_mapCoeff, hmono, diffOperator_mul, diffOperator_C]
    rw [hq', mul_sum, mul_sum]
    exact sum_congr rfl fun u _ => by simp only [W]; ring
  have hsplit' : PowerSeries.C (diffOperator q G) * (expQuadratic c * A) =
      ∑ u ∈ q.support, PowerSeries.C (C (q.coeff u)) * V u := by
    conv_lhs => rw [q.as_sum, map_sum, LinearMap.sum_apply, map_sum, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [hmono, diffOperator_mul, diffOperator_C, map_mul, mul_assoc]
  refine ⟨hsplit ▸ IsSummable.sum fun u _ => (hW u).C_mul _, ?_⟩
  rw [hsplit, hsplit', moments_sum fun u _ => (hW u).C_mul _,
    moments_sum fun u _ => (hV u).C_mul _, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [moments_C_mul (hW u), moments_C_mul (hV u),
    moments_C_mul_expQuadratic_mul_diffOperator_monomial hc u G A hG hA hAb,
    show u.degree = j by rw [Finsupp.degree_eq_weight_one]; exact hq (mem_support_iff.1 hu)]
  ring

/-- **Symmetric operators fixing `G` can be dropped beside it**: where `B` is the image of `A`
under `∑ U_i (∂)`, `U_0 = 1`, and the higher `U_i (∂)` kill the homogeneous polynomial `G`, the
series `G exp A` and `G exp B` have the same moments. -/
theorem moments_mul_expQuadratic_eq_of_diffOperator (hc : ∀ x, c x ≠ 0) {G : MvPolynomial σ K}
    (hG : G.IsHomogeneous g) (hG0 : G ≠ 0) {U : ℕ → MvPolynomial σ K} (hU0 : U 0 = 1)
    (hUh : ∀ i, (U i).IsHomogeneous i) (hUG : ∀ i ≠ 0, diffOperator (U i) G = 0)
    (hA : IsSummable (PowerSeries.C G * (expQuadratic c * A))) {D : ℕ → ℕ}
    (hD : ∀ d, (PowerSeries.coeff d A).totalDegree < D d)
    (hB : ∀ d, PowerSeries.coeff d B =
      ∑ i ∈ range (D d), diffOperator (U i) (PowerSeries.coeff d A)) :
    IsSummable (PowerSeries.C G * (expQuadratic c * B)) ∧
      moments c (PowerSeries.C G * (expQuadratic c * B)) =
        moments c (PowerSeries.C G * (expQuadratic c * A)) := by
  classical
  obtain ⟨hE', hEb⟩ := HasDegreeLE.of_C_mul hG hG0 (isSummable_iff.1 hA).1 (isSummable_iff.1 hA).2
  have hE : HasDegreeLE (-g) (expQuadratic c * A) := fun d e he => by
    have := hE' d e he; omega
  set F : ℕ → PowerSeries (MvPolynomial σ K) := fun i =>
    PowerSeries.C G * (expQuadratic c * mapCoeff (diffOperator (U i)) A) with hF
  have hparts := fun i => moments_C_mul_expQuadratic_mul_diffOperator hc (hUh i)
    hG.totalDegree_le hE hEb
  have hdeg : ∀ i d e, (PowerSeries.coeff d (F i)).coeff e ≠ 0 → e.degree + i ≤ 2 * d := by
    intro i d e he
    have hq : mapCoeff (diffOperator (U i)) A = ∑ u ∈ (U i).support,
        PowerSeries.C (C ((U i).coeff u)) * mapCoeff (diffOperator (monomial u 1)) A := by
      ext1 d'
      conv_lhs => rw [coeff_mapCoeff, (U i).as_sum, map_sum, LinearMap.sum_apply]
      rw [map_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [PowerSeries.coeff_C_mul, coeff_mapCoeff, ← mul_one ((U i).coeff u), ← C_mul_monomial,
        diffOperator_mul, diffOperator_C, mul_one]
    simp only [hF] at he
    rw [hq, mul_sum, mul_sum, map_sum, MvPolynomial.coeff_sum] at he
    obtain ⟨u, hu, hne⟩ := exists_ne_zero_of_sum_ne_zero he
    have hui : u.degree = i := by
      rw [Finsupp.degree_eq_weight_one]; exact hUh i (mem_support_iff.1 hu)
    rw [mul_left_comm (expQuadratic c), mul_left_comm (PowerSeries.C G), PowerSeries.coeff_C_mul,
      MvPolynomial.coeff_C_mul] at hne
    have := ((hasDegreeLE_C hG.totalDegree_le).1.mul
      (hasDegreeLE_expQuadratic_mul_diffOperator u hE hEb).1) d e (right_ne_zero_of_mul hne)
    omega
  have hsum : ∀ d, PowerSeries.coeff d (PowerSeries.C G * (expQuadratic c * B)) =
      ∑ i ∈ range (2 * d + 2), PowerSeries.coeff d (F i) := fun d => by
    set M := (2 * d + 2) + ∑ d' ∈ range (d + 1), D d'
    have hB' : ∀ d' ≤ d, PowerSeries.coeff d' B =
        ∑ i ∈ range M, PowerSeries.coeff d' (mapCoeff (diffOperator (U i)) A) := fun d' hd' => by
      simp only [coeff_mapCoeff]
      rw [hB]
      refine sum_subset (range_subset_range.2 ((single_le_sum (f := D) (fun _ _ => Nat.zero_le _)
        (mem_range.2 (Nat.lt_succ_of_le hd'))).trans (Nat.le_add_left _ _))) fun i _ hi => ?_
      rw [mem_range, not_lt] at hi
      refine MvPolynomial.ext _ _ fun e => ?_
      rw [coeff_zero]
      by_contra hne
      obtain ⟨e', he', hde⟩ := exists_coeff_ne_zero_of_diffOperator (hUh i) hne
      have := le_totalDegree (mem_support_iff.2 he')
      change e'.degree ≤ _ at this
      have := hD d'
      omega
    have hlin : PowerSeries.coeff d (PowerSeries.C G * (expQuadratic c * B)) =
        ∑ i ∈ range M, PowerSeries.coeff d (F i) := by
      simp only [hF, PowerSeries.coeff_C_mul]
      rw [← mul_sum]
      congr 1
      simp only [PowerSeries.coeff_mul]
      rw [sum_comm]
      refine sum_congr rfl fun ab hab => ?_
      rw [← mul_sum, hB' ab.2 (by have := mem_antidiagonal.1 hab; omega)]
    rw [hlin]
    refine (sum_subset (range_subset_range.2 (Nat.le_add_right _ _)) fun i _ hi => ?_).symm
    rw [mem_range, not_lt] at hi
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_zero]
    by_contra hne
    have := hdeg i d e hne
    omega
  obtain ⟨hS, hM⟩ := coeff_moments_eq_sum (c := c) (J := fun N => range (2 * N + 2))
    (fun a b hab => range_subset_range.2 (by omega)) hsum (fun i => (hparts i).1)
    fun i d e he => mem_range.2 (by have := hdeg i d e he; omega)
  refine ⟨hS, PowerSeries.ext fun N => ?_⟩
  have hF0 : F 0 = PowerSeries.C G * (expQuadratic c * A) := by
    have : mapCoeff (diffOperator (U 0)) A = A := by ext1 d; simp [hU0]
    simp only [hF, this]
  rw [hM, sum_eq_single_of_mem 0 (mem_range.2 (by omega)) fun i _ hi => ?_, hF0]
  simp only [hF, (hparts i).2, hUG i hi]
  simp

/-- The inverse of an operator with constant term `1`, part by part. -/
def inversePart (U : ℕ → MvPolynomial σ K) : ℕ → MvPolynomial σ K
  | 0 => 1
  | i + 1 => -∑ j : Fin (i + 1), U (i + 1 - j) * inversePart U j

omit [Fintype σ] [CharZero K] in
/-- The parts of the inverse are homogeneous. -/
theorem isHomogeneous_inversePart {U : ℕ → MvPolynomial σ K}
    (hUh : ∀ i, (U i).IsHomogeneous i) (i : ℕ) : (inversePart U i).IsHomogeneous i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · rw [inversePart]
      exact isHomogeneous_one σ K
    · rw [inversePart]
      refine (IsHomogeneous.sum _ _ _ fun j _ => ?_).neg
      have h := (hUh (i + 1 - j)).mul (ih j j.isLt)
      rwa [Nat.sub_add_cancel j.isLt.le] at h

omit [Fintype σ] [CharZero K] in
/-- The parts of the inverse solve the equation of an inverse. -/
theorem sum_mul_inversePart {U : ℕ → MvPolynomial σ K} (hU0 : U 0 = 1) (k : ℕ) :
    ∑ q ∈ antidiagonal k, U q.1 * inversePart U q.2 = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [inversePart, hU0]
  · rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      if_neg (Nat.succ_ne_zero _), sum_range_succ]
    simp only [Prod.fst_swap, Prod.snd_swap,
      Nat.sub_self, hU0, one_mul]
    conv_lhs => arg 2; rw [inversePart]
    rw [Fin.sum_univ_eq_sum_range (fun j => U (k + 1 - j) * inversePart U j), add_neg_cancel]

/-- **The same from the image**: where the moments of `G exp B` exist and `B` is the image of `A`
under `∑ U_i (∂)`, those of `G exp A` exist and are the same. -/
theorem moments_mul_expQuadratic_eq_of_eq_sum_diffOperator (hc : ∀ x, c x ≠ 0)
    {G : MvPolynomial σ K} (hG : G.IsHomogeneous g) (hG0 : G ≠ 0) {U : ℕ → MvPolynomial σ K}
    (hU0 : U 0 = 1) (hUh : ∀ i, (U i).IsHomogeneous i) (hUG : ∀ i ≠ 0, diffOperator (U i) G = 0)
    (hB : IsSummable (PowerSeries.C G * (expQuadratic c * B))) {D : ℕ → ℕ}
    (hD : ∀ d, (PowerSeries.coeff d A).totalDegree < D d)
    (hAB : ∀ d, PowerSeries.coeff d B =
      ∑ i ∈ range (D d), diffOperator (U i) (PowerSeries.coeff d A)) :
    IsSummable (PowerSeries.C G * (expQuadratic c * A)) ∧
      moments c (PowerSeries.C G * (expQuadratic c * A)) =
        moments c (PowerSeries.C G * (expQuadratic c * B)) := by
  classical
  have hzero : ∀ {q p : MvPolynomial σ K} {i : ℕ}, q.IsHomogeneous i → p.totalDegree < i →
      diffOperator q p = 0 := fun {q p i} hq hp => by
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_zero]
    by_contra hne
    obtain ⟨e', he', hd⟩ := exists_coeff_ne_zero_of_diffOperator hq hne
    have := le_totalDegree (mem_support_iff.2 he')
    change e'.degree ≤ _ at this
    omega
  have hVh := isHomogeneous_inversePart hUh
  refine moments_mul_expQuadratic_eq_of_diffOperator hc hG hG0 (U := inversePart U)
    (D := fun d => (PowerSeries.coeff d B).totalDegree + D d) (by rw [inversePart]) hVh
    (fun i hi => ?_) hB (fun d => by have := hD d; omega) fun d => ?_
  · induction i using Nat.strong_induction_on with
    | _ i ih =>
      obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [inversePart, map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply, neg_eq_zero]
      refine sum_eq_zero fun j _ => ?_
      rw [mul_comm, diffOperator_mul, hUG _ (by omega), map_zero]
  · set A' := PowerSeries.coeff d A
    set M := (PowerSeries.coeff d B).totalDegree + D d
    have hA' : A'.totalDegree < M := (hD d).trans_le (Nat.le_add_left _ _)
    have hBM : PowerSeries.coeff d B = ∑ i ∈ range M, diffOperator (U i) A' := by
      rw [hAB]
      refine sum_subset (range_subset_range.2 (Nat.le_add_left _ _)) fun i _ hi => ?_
      rw [mem_range, not_lt] at hi
      exact hzero (hUh i) ((hD d).trans_le hi)
    have hdouble : ∑ i ∈ range M, diffOperator (inversePart U i) (PowerSeries.coeff d B) =
        ∑ q ∈ range M ×ˢ range M, diffOperator (U q.2 * inversePart U q.1) A' := by
      rw [sum_product, hBM]
      refine sum_congr rfl fun i _ => ?_
      rw [map_sum]
      exact sum_congr rfl fun j _ => by rw [mul_comm, diffOperator_mul]
    rw [hdouble, ← sum_filter_of_ne (p := fun q => q.1 + q.2 < M) fun q _ hne => by
      by_contra hq
      exact hne (hzero (i := q.2 + q.1) ((hUh _).mul (hVh _)) (by omega))]
    rw [← sum_fiberwise_of_maps_to (t := range M) (g := fun q : ℕ × ℕ => q.1 + q.2)
      fun q hq => mem_range.2 (mem_filter.1 hq).2]
    rw [sum_eq_single_of_mem 0 (mem_range.2 (by omega)) fun k hk hk0 => ?_]
    · rw [show (((range M ×ˢ range M).filter fun q => q.1 + q.2 < M).filter
          fun q : ℕ × ℕ => q.1 + q.2 = 0) = {(0, 0)} by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product, mem_range, mem_singleton, Prod.ext_iff]
        omega, sum_singleton, hU0, inversePart, mul_one, map_one]
      rfl
    · rw [mem_range] at hk
      rw [show (((range M ×ˢ range M).filter fun q => q.1 + q.2 < M).filter
          fun q : ℕ × ℕ => q.1 + q.2 = k) = (antidiagonal k).map
            ⟨Prod.swap, Prod.swap_injective⟩ by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product, mem_range, mem_map, HasAntidiagonal.mem_antidiagonal,
          Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk, Prod.ext_iff]
        constructor
        · intro h
          exact ⟨b, a, by omega, rfl, rfl⟩
        · rintro ⟨x, y, hxy, rfl, rfl⟩
          omega, sum_map]
      simp only [Function.Embedding.coeFn_mk, Prod.fst_swap, Prod.snd_swap]
      rw [← LinearMap.sum_apply, ← map_sum, sum_mul_inversePart hU0, if_neg hk0]
      simp

/-- **Translation invariance**: where `B` is the translate of `A` by `s`, the series `exp A` and
`exp B` have the same moments. -/
theorem moments_expQuadratic_mul_translate (hc : ∀ x, c x ≠ 0) (s : σ → K)
    (hA : IsSummable (expQuadratic c * A)) :
    IsSummable (expQuadratic c * PowerSeries.map (taylorShift s).toRingHom A) ∧
      moments c (expQuadratic c * PowerSeries.map (taylorShift s).toRingHom A) =
        moments c (expQuadratic c * A) := by
  have h1 : (linearForm s).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _
  have h := moments_mul_expQuadratic_eq_of_diffOperator (g := 0) (G := 1)
    (U := fun k => MvPolynomial.C ((k.factorial : K)⁻¹) * linearForm s ^ k)
    (A := A) (B := PowerSeries.map (taylorShift s).toRingHom A)
    (D := fun d => (PowerSeries.coeff d A).totalDegree + 1)
    hc (isHomogeneous_one σ K) one_ne_zero (by simp)
    (fun k => by simpa using (h1.pow k).C_mul ((k.factorial : K)⁻¹))
    (fun k hk => ?_) (by simpa using hA) (fun d => Nat.lt_succ_self _) fun d => ?_
  · simpa using h
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [diffOperator_mul, pow_succ, diffOperator_mul, diffOperator_linearForm]
    simp
  · rw [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      taylorShift_eq_sum s _ (Nat.lt_succ_self _)]
    exact sum_congr rfl fun k _ => by rw [diffOperator_mul, diffOperator_C]

end FormalGauss

end
