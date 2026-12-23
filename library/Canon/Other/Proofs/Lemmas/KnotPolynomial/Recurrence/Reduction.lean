import Canon.Other.Proofs.Lemmas.KnotPolynomial.CharacteristicVariety

/-!
# Recurrence polynomials at `t = -1` against classical annihilators

The recurrence polynomial does not vanish at `t = -1`, its zeros there lie, up to lines of
constant `M`, in those of every annihilator at `t = -1`, and where some annihilator keeps an
extreme coefficient at `t = -1` so does the recurrence polynomial.

## Main results

* `Canon.reduceAtNegOne_ne_zero`
* `Canon.exists_forall_negOneValue_eq_zero`
* `Canon.reduceAtNegOne_coeff_natDegree_ne_zero`
* `Canon.reduceAtNegOne_coeff_zero_ne_zero`
-/

noncomputable section

open Polynomial LaurentPolynomial SkewMonoidAlgebra

namespace Canon

open QuantumTorus CharacterVariety

/-- An integral Laurent polynomial vanishing at `-1` has the factor `T + 1`. -/
theorem T_one_add_one_dvd_of_atNegOne {r : ℤ[T;T⁻¹]} (h : atNegOne r = 0) : T 1 + 1 ∣ r := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow r
  have h1 : p.IsRoot (-1) := by
    have := congrArg atNegOne hp
    rw [map_mul, h, zero_mul, atNegOne, eval₂_toLaurent] at this
    have h2 : ((p.eval (-1) : ℤ) : ℂ) = 0 := by
      rw [← eq_intCast (Int.castRingHom ℂ), ← Polynomial.eval₂_at_apply]
      simpa using this
    exact_mod_cast h2
  have h2 := _root_.map_dvd (toLaurent : ℤ[X] →+* ℤ[T;T⁻¹]) (dvd_iff_isRoot.2 h1)
  simp [hp] at h2
  exact (isUnit_T (n : ℤ)).dvd_mul_right.1 h2

/-- A map of the coefficients commutes with the inclusion of polynomials. -/
theorem mapRingHom_toLaurent {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : R[X]) :
    AddMonoidAlgebra.mapRingHom ℤ φ (toLaurent p) = toLaurent (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, toLaurent_C_mul_X_pow, toLaurent_C_mul_X_pow,
      ← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single]

/-- A polynomial with coprime coefficients does not vanish at `t = -1`. -/
theorem reduceAtNegOne_ne_zero {α : (ℤ[T;T⁻¹])[X][X]} (hα : α.IsPrimitive) :
    reduceAtNegOne α ≠ 0 := by
  intro h
  have hunit := (Polynomial.isUnit_C.1 (hα (Polynomial.C (T 1 + 1))
    (Polynomial.C_dvd_iff_dvd_coeff _ _ |>.2 fun i => Polynomial.C_dvd_iff_dvd_coeff _ _ |>.2
      fun j => T_one_add_one_dvd_of_atNegOne (by
        simpa [reduceAtNegOne] using congrArg (fun p => (p.coeff i).coeff j) h)))).map atNegOne
  simp [atNegOne] at hunit

/-- The coefficient of a product at an exponent reached by one pair of exponents only. -/
theorem coeff_mul_of_unique {R : Type*} [CommRing R] {q : Rˣ} {Q E : QuantumTorus R q} {k j : ℤ}
    (h : ∀ g, Q.coeff g ≠ 0 → g.exp ≠ k → E.coeff (QShift.of q (k + j - g.exp)) = 0) :
    (Q * E).coeff (QShift.of q (k + j)) =
      Q.coeff (QShift.of q k) * laurentScale (q ^ k) (E.coeff (QShift.of q j)) := by
  classical
  have hexp : ∀ g : QShift q ℤ, g⁻¹ * QShift.of q (k + j) = QShift.of q (k + j - g.exp) :=
    fun g => by
      conv_rhs => rw [← neg_add_eq_sub]
      rfl
  rw [coeff_mul_left, sum_def', Finset.sum_eq_single (QShift.of q k)]
  · rw [hexp, QShift.smul_laurent_def, QShift.exp_of, add_sub_cancel_left]
  · intro g hg hgk
    rw [hexp, h g (mem_support_iff.1 hg) fun e => hgk (by rw [← e, QShift.of_exp]), smul_zero,
      mul_zero]
  · intro hn
    rw [notMem_support_iff.1 hn, zero_mul]

variable {f : ℤ → ℂ[T;T⁻¹]} {α : (ℤ[T;T⁻¹])[X][X]}
  (hα : IsRecurrencePolynomial laurentComplexification variableSquare f α)

include hα

/-- The operator of the recurrence polynomial does not vanish at `t = -1`. -/
theorem reduceTorusAtNegOne_normalOrdered_ne_zero :
    reduceTorusAtNegOne (normalOrdered variableSquare laurentComplexification α) ≠ 0 := by
  intro h
  refine reduceAtNegOne_ne_zero hα.isPrimitive ((mul_eq_zero.1 (eq_zero_of_evalEval
    (p := reduceAtNegOne α * (Polynomial.X * Polynomial.C Polynomial.X)) fun m l => ?_)
    ).resolve_right (mul_ne_zero Polynomial.X_ne_zero (by simp)))
  rcases eq_or_ne m 0 with rfl | hm
  · simp [evalEval_C]
  rcases eq_or_ne l 0 with rfl | hl
  · simp [evalEval_C]
  have h0 := negOneValue_normalOrdered (Units.mk0 l hl) (Units.mk0 m hm) α
  rw [negOneValue, RingHom.comp_apply, h, map_zero] at h0
  simp only [Units.val_mk0] at h0
  simp [← h0]

/-- Off finitely many lines of constant `M`, every annihilator at `t = -1` vanishes on the zeros
of the recurrence polynomial at `t = -1`. -/
theorem exists_forall_negOneValue_eq_zero {P : QuantumTorus ℂ[T;T⁻¹] variableSquare}
    (hP : P ∈ recurrenceIdeal variableSquare f) :
    ∃ c : ℂ[X], c ≠ 0 ∧ ∀ l m : ℂˣ, (reduceAtNegOne α).evalEval (m : ℂ) (l : ℂ) = 0 →
      c.eval (m : ℂ) = 0 ∨ negOneValue l m P = 0 := by
  obtain ⟨g, Q, hg, hgP⟩ := exists_relation hα (reduceTorusAtNegOne_normalOrdered_ne_zero hα) hP
  refine ⟨g.map evalNegOne, hg, fun l m h => ?_⟩
  have e := congrArg (negOneValue l m) hgP
  rw [map_mul, map_mul, negOneValue_normalOrdered, h, mul_zero, mul_eq_zero, negOneValue_term,
    eval₂_toLaurent, zpow_zero, Units.val_one, mul_one, ← Polynomial.eval_map] at e
  exact e

/-- The quotient of an annihilator in the degrees `0, …, n` by the recurrence polynomial lies in
the degrees `0, …, n - d`. -/
theorem exists_reduced_relation_inWindow {P : QuantumTorus ℂ[T;T⁻¹] variableSquare}
    (hP : P ∈ recurrenceIdeal variableSquare f) {n : ℕ}
    (hwin : InWindow variableSquare (n + 1) P) :
    ∃ g Q, g.map evalNegOne ≠ 0 ∧
      term variableSquare (toLaurent g) 0 * P =
        Q * normalOrdered variableSquare laurentComplexification α ∧
      ∀ x, Q.coeff x ≠ 0 →
        0 ≤ x.exp ∧ x.exp + (α.map (Polynomial.mapRingHom laurentComplexification)).natDegree ≤ n :=
            by
  classical
  obtain ⟨g, Q, hg, hgP⟩ := exists_relation hα (reduceTorusAtNegOne_normalOrdered_ne_zero hα) hP
  refine ⟨g, Q, hg, hgP, fun x hx => ?_⟩
  set E := normalOrdered variableSquare laurentComplexification α
  set d := (α.map (Polynomial.mapRingHom laurentComplexification)).natDegree
  have hb : ∀ y, E.coeff y ≠ 0 → 0 ≤ y.exp ∧ y.exp ≤ d := fun y hy =>
    normalOrdered_bounds variableSquare laurentComplexification α y (by
      rwa [coeff_toLocalized, map_ne_zero_iff _ coeffToRatFunc_injective])
  have h0 : E.coeff (QShift.of variableSquare 0) ≠ 0 := by
    have := normalOrdered_coeff_one_ne_zero variableSquare laurentComplexification
      hα.coeff_zero_ne_zero
    rwa [coeff_toLocalized, map_ne_zero_iff _ coeffToRatFunc_injective, ← QShift.of_zero] at this
  have hd : E.coeff (QShift.of variableSquare (d : ℤ)) ≠ 0 := by
    have := normalOrdered_coeff_top_ne_zero variableSquare laurentComplexification
      hα.coeff_zero_ne_zero
    rwa [coeff_toLocalized, map_ne_zero_iff _ coeffToRatFunc_injective] at this
  have hprod : ∀ k j : ℤ, Q.coeff (QShift.of variableSquare k) ≠ 0 →
      E.coeff (QShift.of variableSquare j) ≠ 0 →
      (∀ y, Q.coeff y ≠ 0 → y.exp ≠ k → E.coeff (QShift.of variableSquare (k + j - y.exp)) = 0) →
      0 ≤ k + j ∧ k + j ≤ n := fun k j hk hj huniq => by
    have hne : (Q * E).coeff (QShift.of variableSquare (k + j)) ≠ 0 := by
      rw [coeff_mul_of_unique huniq]
      refine mul_ne_zero hk fun h => hj ?_
      have h' := congrArg (laurentScale (variableSquare ^ (-k))) h
      rwa [← laurentScale_mul, ← zpow_add, neg_add_cancel, zpow_zero, laurentScale_one,
        map_zero] at h'
    rw [← hgP] at hne
    have h2 : P.coeff (QShift.of variableSquare (k + j)) ≠ 0 := fun h => hne (by
      simp [term, QShift.of_zero, h])
    have := hwin _ h2
    simp only [QShift.exp_of] at this
    omega
  have hne : Q.support.Nonempty := ⟨x, mem_support_iff.2 hx⟩
  obtain ⟨t, ht, ht'⟩ := Q.support.exists_max_image QShift.exp hne
  obtain ⟨b, hb₀, hb'⟩ := Q.support.exists_min_image QShift.exp hne
  have etop := hprod t.exp d (by rw [QShift.of_exp]; exact mem_support_iff.1 ht) hd
    fun y hy hyt => by_contra fun h => by
      have h1 := hb _ h
      have h2 := ht' y (mem_support_iff.2 hy)
      simp only [QShift.exp_of] at h1
      omega
  have ebot := hprod b.exp 0 (by rw [QShift.of_exp]; exact mem_support_iff.1 hb₀) h0
    fun y hy hyb => by_contra fun h => by
      have h1 := hb _ h
      have h2 := hb' y (mem_support_iff.2 hy)
      simp only [QShift.exp_of] at h1
      omega
  have := ht' x (mem_support_iff.2 hx)
  have := hb' x (mem_support_iff.2 hx)
  omega

omit hα in
/-- If some annihilator keeps at `t = -1` a coefficient that only one coefficient of the recurrence
polynomial reaches, so does the recurrence polynomial. -/
theorem reduceAtNegOne_coeff_ne_zero {P : QuantumTorus ℂ[T;T⁻¹] variableSquare}
    {g : ℂ[T;T⁻¹][X]} {Q : QuantumTorus ℂ[T;T⁻¹] variableSquare} (hg : g.map evalNegOne ≠ 0)
    (hgP : term variableSquare (toLaurent g) 0 * P =
      Q * normalOrdered variableSquare laurentComplexification α)
    {k : ℤ} {j : ℕ}
    (huniq : ∀ x, Q.coeff x ≠ 0 → x.exp ≠ k →
      (normalOrdered variableSquare laurentComplexification α).coeff
        (QShift.of variableSquare (k + j - x.exp)) = 0)
    (hP : AddMonoidAlgebra.mapRingHom ℤ evalNegOne
      (P.coeff (QShift.of variableSquare (k + j))) ≠ 0) :
    (reduceAtNegOne α).coeff j ≠ 0 := by
  intro h0
  have hj : ((α.coeff j).map laurentComplexification).map evalNegOne = 0 := by
    rw [Polynomial.map_map, evalNegOne_comp_laurentComplexification]
    simpa [reduceAtNegOne] using h0
  have e := congrArg (fun X => AddMonoidAlgebra.mapRingHom ℤ evalNegOne
    (SkewMonoidAlgebra.coeff X (QShift.of variableSquare (k + j)))) hgP
  simp only [coeff_mul_of_unique huniq] at e
  simp only [coeff_normalOrdered, QShift.exp_of, Int.natCast_nonneg, if_pos, Int.toNat_natCast,
    map_mul, mapRingHom_evalNegOne_laurentScale, mapRingHom_toLaurent, hj, map_zero,
    mul_zero] at e
  simp [term, QShift.of_zero, mapRingHom_toLaurent, hP, hg] at e

/-- If some annihilator keeps its top coefficient at `t = -1`, so does the recurrence
polynomial. -/
theorem reduceAtNegOne_coeff_natDegree_ne_zero {P : QuantumTorus ℂ[T;T⁻¹] variableSquare}
    (hP : P ∈ recurrenceIdeal variableSquare f) {n : ℕ}
    (hwin : InWindow variableSquare (n + 1) P)
    (htop : AddMonoidAlgebra.mapRingHom ℤ evalNegOne
      (P.coeff (QShift.of variableSquare (n : ℤ))) ≠ 0) :
    (reduceAtNegOne α).coeff (α.map (Polynomial.mapRingHom laurentComplexification)).natDegree
      ≠ 0 := by
  obtain ⟨g, Q, hg, hgP, hQ⟩ := exists_reduced_relation_inWindow hα hP hwin
  set d := (α.map (Polynomial.mapRingHom laurentComplexification)).natDegree
  refine reduceAtNegOne_coeff_ne_zero hg hgP (k := (n : ℤ) - d)
    (fun x hx hxk => by_contra fun h => ?_) (by rwa [sub_add_cancel])
  have h1 := normalOrdered_bounds variableSquare laurentComplexification α _ (by
    rwa [coeff_toLocalized, map_ne_zero_iff _ coeffToRatFunc_injective])
  have := hQ x hx
  simp only [QShift.exp_of] at h1
  omega

/-- If some annihilator keeps its lowest coefficient at `t = -1`, so does the recurrence
polynomial. -/
theorem reduceAtNegOne_coeff_zero_ne_zero {P : QuantumTorus ℂ[T;T⁻¹] variableSquare}
    (hP : P ∈ recurrenceIdeal variableSquare f) {n : ℕ}
    (hwin : InWindow variableSquare (n + 1) P)
    (hbot : AddMonoidAlgebra.mapRingHom ℤ evalNegOne (P.coeff 1) ≠ 0) :
    (reduceAtNegOne α).coeff 0 ≠ 0 := by
  obtain ⟨g, Q, hg, hgP, hQ⟩ := exists_reduced_relation_inWindow hα hP hwin
  refine reduceAtNegOne_coeff_ne_zero hg hgP (k := 0)
    (fun x hx hxk => by_contra fun h => ?_) (by simpa [QShift.of_zero] using hbot)
  have h1 := normalOrdered_bounds variableSquare laurentComplexification α _ (by
    rwa [coeff_toLocalized, map_ne_zero_iff _ coeffToRatFunc_injective])
  have := hQ x hx
  simp only [QShift.exp_of] at h1
  omega

end Canon

end
