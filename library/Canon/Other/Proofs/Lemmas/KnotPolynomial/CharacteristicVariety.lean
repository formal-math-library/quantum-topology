import Canon.Other.Proofs.KnotPolynomial.CharacteristicVariety
import Canon.Other.Proofs.KnotPolynomial.AJProperty
import Canon.Other.Proofs.Lemmas.CharacterVariety.CurvePart
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Division

/-!
# The characteristic variety from the recurrence polynomial

If the recurrence polynomial of a sequence reduces at `t = -1` to `A` up to a factor in `M`, the
zeros of `A` in the torus lie in the characteristic variety, which lies in the zeros of `A`
together with finitely many lines of constant `M`. So the polynomial form of the AJ property gives
the essential equality of the characteristic and the deformation variety.

## Main results

* `Canon.exists_finset_curvePart_characteristicVariety`
* `Canon.essentiallyEqual_characteristicVariety`
-/

noncomputable section

open Polynomial LaurentPolynomial SkewMonoidAlgebra

namespace Canon

open QuantumTorus CharacterVariety

/-- The evaluation of a complex Laurent polynomial at `t = -1`. -/
abbrev evalNegOne : ℂ[T;T⁻¹] →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ)

/-- At `t = -1` the parameter `t²` is one. -/
theorem evalNegOne_variableSquare : evalNegOne variableSquare = 1 := by simp [variableSquare]

/-- At `t = -1` every power of `t²` is one. -/
theorem evalNegOne_variableSquare_zpow (k : ℤ) :
    evalNegOne ((variableSquare ^ k : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = 1 := by
  have h : Units.map evalNegOne.toMonoidHom variableSquare = 1 :=
    Units.ext evalNegOne_variableSquare
  exact congrArg Units.val ((map_zpow _ variableSquare k).trans (by rw [h, one_zpow]))

/-- At `t = -1` rescaling `M` by a power of `t²` is not seen. -/
theorem mapRingHom_evalNegOne_laurentScale (k : ℤ) (a : ℂ[T;T⁻¹][T;T⁻¹]) :
    AddMonoidAlgebra.mapRingHom ℤ evalNegOne (laurentScale (variableSquare ^ k) a) =
      AddMonoidAlgebra.mapRingHom ℤ evalNegOne a :=
  mapRingHom_laurentScale_of_eq_one _ evalNegOne_variableSquare k a

/-- The reduction at `t = -1` of the quantum torus with `L M = t² M L`. -/
abbrev reduceTorusAtNegOne : QuantumTorus ℂ[T;T⁻¹] variableSquare →+* ℂ[T;T⁻¹][T;T⁻¹] :=
  reduceTorus evalNegOne evalNegOne_variableSquare

/-- The closure in `ℂ²` of the characteristic variety at `t = -1` of the recurrence ideal of a
sequence in `ℤ[t^±1]`. -/
abbrev negOneVariety (J : ℤ → ℤ[T;T⁻¹]) : Set (ℂ × ℂ) :=
  planeZariskiClosure (characteristicVariety evalNegOne evalNegOne_variableSquare
    (recurrenceIdeal variableSquare fun n => laurentComplexification (J n)))

/-- The value at `(l, m)` of the reduction at `t = -1`. -/
def negOneValue (l m : ℂˣ) : QuantumTorus ℂ[T;T⁻¹] variableSquare →+* ℂ :=
  (LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) m) l).comp reduceTorusAtNegOne

/-- The reduction of a term. -/
theorem reduceTorusAtNegOne_term (a : ℂ[T;T⁻¹][T;T⁻¹]) (k : ℤ) :
    reduceTorusAtNegOne (term variableSquare a k) =
      LaurentPolynomial.C (AddMonoidAlgebra.mapRingHom ℤ evalNegOne a) * T k := by
  change liftNC ((LaurentPolynomial.C.comp (AddMonoidAlgebra.mapRingHom ℤ evalNegOne) :
    ℂ[T;T⁻¹][T;T⁻¹] →+* ℂ[T;T⁻¹][T;T⁻¹]) : ℂ[T;T⁻¹][T;T⁻¹] →+ ℂ[T;T⁻¹][T;T⁻¹])
    shiftToL (single (QShift.of variableSquare k) a) = _
  rw [liftNC_single]
  rfl

/-- The value of a term. -/
theorem negOneValue_term (l m : ℂˣ) (a : ℂ[T;T⁻¹][T;T⁻¹]) (k : ℤ) :
    negOneValue l m (term variableSquare a k) =
      LaurentPolynomial.eval₂ evalNegOne m a * ((l ^ k : ℂˣ) : ℂ) := by
  rw [negOneValue, RingHom.comp_apply, reduceTorusAtNegOne_term, LaurentPolynomial.eval₂_C_mul_T]
  congr 1
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T n r =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
      LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T]
    rfl

/-- A polynomial read as a Laurent polynomial has the same values. -/
theorem eval₂_toLaurent {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Sˣ)
    (p : R[X]) : LaurentPolynomial.eval₂ f x (toLaurent p) = p.eval₂ f (x : S) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, toLaurent_C_mul_X_pow,
      LaurentPolynomial.eval₂_C_mul_T]
    simp

/-- Complexifying and putting `t = -1` is putting `t = -1`. -/
theorem evalNegOne_comp_laurentComplexification :
    evalNegOne.comp laurentComplexification = atNegOne := by
  refine RingHom.ext fun a => ?_
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T n r =>
    rw [RingHom.comp_apply, ← LaurentPolynomial.single_eq_C_mul_T, laurentComplexification,
      AddMonoidAlgebra.mapRingHom_single, LaurentPolynomial.single_eq_C_mul_T, evalNegOne, atNegOne,
      LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.eval₂_C_mul_T,
      LaurentPolynomial.eval₂_C_mul_T]
    rfl

/-- The operator of a polynomial `α` takes the values of the reduction of `α`. -/
theorem negOneValue_normalOrdered (l m : ℂˣ) (α : (ℤ[T;T⁻¹])[X][X]) :
    negOneValue l m (normalOrdered variableSquare laurentComplexification α) =
      (reduceAtNegOne α).evalEval (m : ℂ) (l : ℂ) := by
  induction α using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [normalOrdered, Polynomial.sum_add_index _ _ _ (by simp [term])
      (fun i a b => by simp [term]), map_add, map_add, evalEval_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial j a =>
    rw [normalOrdered, Polynomial.sum_monomial_index _ _ (by simp [term]), negOneValue_term,
      eval₂_toLaurent, Polynomial.eval₂_map, evalNegOne_comp_laurentComplexification]
    simp [reduceAtNegOne, Polynomial.map_monomial, Polynomial.evalEval,
      Polynomial.eval_monomial, Polynomial.eval_map]

/-- After a monomial is cleared, the values of an element are those of a polynomial. -/
theorem exists_polynomial_value (P : QuantumTorus ℂ[T;T⁻¹] variableSquare) :
    ∃ (i j : ℕ) (p : ℂ[X][X]), ∀ l m : ℂˣ,
      (l : ℂ) ^ i * (m : ℂ) ^ j * negOneValue l m P = p.evalEval (m : ℂ) (l : ℂ) := by
  induction P using SkewMonoidAlgebra.induction_on with
  | zero => exact ⟨0, 0, 0, by simp⟩
  | single g a =>
    obtain ⟨j, a', ha⟩ := LaurentPolynomial.exists_T_pow a
    refine ⟨g.exp.natAbs, j,
      Polynomial.X ^ (g.exp + g.exp.natAbs).toNat * Polynomial.C (a'.map evalNegOne),
      fun l m => ?_⟩
    rw [show (single g a : QuantumTorus ℂ[T;T⁻¹] variableSquare) =
      term variableSquare a g.exp by rw [term, QShift.of_exp], negOneValue_term]
    have h := congrArg (LaurentPolynomial.eval₂ evalNegOne m) ha
    rw [eval₂_toLaurent, map_mul, LaurentPolynomial.eval₂_T] at h
    have h2 : (l : ℂ) ^ g.exp.natAbs * ((l ^ g.exp : ℂˣ) : ℂ) =
        (l : ℂ) ^ (g.exp + g.exp.natAbs).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, Units.val_zpow_eq_zpow_val, ← zpow_add₀ l.ne_zero]
      congr 1
      omega
    simp only [evalEval_mul, evalEval_pow, evalEval_X, evalEval_C, Polynomial.eval_map, h]
    rw [← h2]
    simp [zpow_natCast]
    ring
  | add P P' hP hP' =>
    obtain ⟨i, j, p, hp⟩ := hP
    obtain ⟨i', j', p', hp'⟩ := hP'
    refine ⟨i + i', j + j', Polynomial.X ^ i' * Polynomial.C (Polynomial.X ^ j') * p +
      Polynomial.X ^ i * Polynomial.C (Polynomial.X ^ j) * p', fun l m => ?_⟩
    simp only [evalEval_add, evalEval_mul, evalEval_pow, evalEval_X, evalEval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← hp, ← hp', map_add, pow_add]
    ring

/-- A Laurent polynomial in `t` vanishing at `-1` has the factor `t + 1`. -/
theorem T_one_add_one_dvd {r : ℂ[T;T⁻¹]} (h : evalNegOne r = 0) : T 1 + 1 ∣ r := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow r
  have h1 : p.IsRoot (-1) := by
    have := congrArg evalNegOne hp
    rw [map_mul, h, zero_mul, evalNegOne, eval₂_toLaurent] at this
    simpa using this
  have h2 := _root_.map_dvd (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) (dvd_iff_isRoot.2 h1)
  simp [hp] at h2
  exact (isUnit_T (n : ℤ)).dvd_mul_right.1 h2

/-- The coefficients of the reduction at `t = -1` are the reduced coefficients. -/
theorem coeff_reduceTorusAtNegOne (P : QuantumTorus ℂ[T;T⁻¹] variableSquare) (k : ℤ) :
    (reduceTorusAtNegOne P).coeff k =
      AddMonoidAlgebra.mapRingHom ℤ evalNegOne (P.coeff (QShift.of variableSquare k)) := by
  classical
  induction P using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g a =>
    rw [show (single g a : QuantumTorus ℂ[T;T⁻¹] variableSquare) =
      term variableSquare a g.exp by rw [term, QShift.of_exp], reduceTorusAtNegOne_term,
      ← LaurentPolynomial.single_eq_C_mul_T, term, coeff_single_apply]
    rcases eq_or_ne g.exp k with rfl | hk
    · simp [-LaurentPolynomial.single_eq_C_mul_T]
    · rw [if_neg fun e => hk (by simpa using congrArg QShift.exp e)]
      simp [-LaurentPolynomial.single_eq_C_mul_T, Ne.symm hk]
  | add P P' hP hP' => simp [hP, hP']

/-- An element with reduction zero has the factor `t + 1`. -/
theorem exists_eq_mul_of_reduceTorusAtNegOne_eq_zero
    {P : QuantumTorus ℂ[T;T⁻¹] variableSquare} (h : reduceTorusAtNegOne P = 0) :
    ∃ P', P = term variableSquare (LaurentPolynomial.C (T 1 + 1)) 0 * P' := by
  classical
  have hc : ∀ g, LaurentPolynomial.C (T 1 + 1) ∣ P.coeff g := fun g => by
    have h0 := coeff_reduceTorusAtNegOne P g.exp
    rw [h, QShift.of_exp] at h0
    have hdvd : ∀ n, T 1 + 1 ∣ (P.coeff g).coeff n := fun n => T_one_add_one_dvd (by
      simpa using (congrArg (fun x => (x : ℂ[T;T⁻¹]).coeff n) h0).symm)
    choose r hr using hdvd
    rw [← AddMonoidAlgebra.sum_coeff_single (P.coeff g)]
    refine Finset.dvd_sum fun n _ => ⟨LaurentPolynomial.C (r n) * T n, ?_⟩
    rw [LaurentPolynomial.single_eq_C_mul_T, hr, map_mul]
    ring
  choose b hb using hc
  refine ⟨∑ g ∈ P.support, single g (b g), SkewMonoidAlgebra.ext fun g => ?_⟩
  rw [Finset.mul_sum, ← coeffAddEquiv_apply, ← coeffAddEquiv_apply, _root_.map_sum,
    Finsupp.finsetSum_apply]
  simp only [coeffAddEquiv_apply, term, QShift.of_zero, single_mul_single, one_mul, one_smul,
    ← hb, coeff_single_apply, Finset.sum_ite_eq', SkewMonoidAlgebra.mem_support_iff]
  exact (ite_eq_left_iff.2 fun hg => (not_ne_iff.1 hg).symm).symm

/-- Left multiplication by a non-zero coefficient is injective. -/
theorem term_zero_mul_injective {a : ℂ[T;T⁻¹][T;T⁻¹]} (ha : a ≠ 0)
    {P P' : QuantumTorus ℂ[T;T⁻¹] variableSquare}
    (h : term variableSquare a 0 * P = term variableSquare a 0 * P') : P = P' := by
  refine SkewMonoidAlgebra.ext fun g => mul_left_cancel₀ ha ?_
  simpa [term, QShift.of_zero] using congrArg (fun x => SkewMonoidAlgebra.coeff x g) h

/-- In an equation `g(M) P = Q α` with `α` non-zero at `t = -1`, the factor `g` may be assumed
non-zero at `t = -1`. -/
theorem exists_reduced_relation {P E : QuantumTorus ℂ[T;T⁻¹] variableSquare}
    (hE : reduceTorusAtNegOne E ≠ 0) :
    ∀ (d : ℕ) (g : ℂ[T;T⁻¹][X]) (Q : QuantumTorus ℂ[T;T⁻¹] variableSquare) (i n : ℕ) (p : ℂ[X]),
      p ≠ 0 → p.natDegree ≤ d → g.coeff i * T (n : ℤ) = toLaurent p →
      term variableSquare (toLaurent g) 0 * P = Q * E →
      ∃ g' Q', g'.map evalNegOne ≠ 0 ∧ term variableSquare (toLaurent g') 0 * P = Q' * E := by
  intro d
  induction d with
  | zero =>
    intro g Q i n p hp hd hgp hgP
    refine ⟨g, Q, fun h0 => ?_, hgP⟩
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 hd)
    have := congrArg evalNegOne hgp
    rw [map_mul, ← Polynomial.coeff_map, h0, evalNegOne, eval₂_toLaurent] at this
    simp_all
  | succ d ih =>
    intro g Q i n p hp hd hgp hgP
    rcases eq_or_ne (g.map evalNegOne) 0 with h0 | h0
    swap
    · exact ⟨g, Q, h0, hgP⟩
    obtain ⟨g', rfl⟩ : Polynomial.C (T 1 + 1) ∣ g := Polynomial.C_dvd_iff_dvd_coeff _ _ |>.2
      fun k => T_one_add_one_dvd (by rw [← Polynomial.coeff_map, h0, Polynomial.coeff_zero])
    have hs : LaurentPolynomial.C (T 1 + 1 : ℂ[T;T⁻¹]) ≠ 0 := by
      intro h
      simpa using congrArg (LaurentPolynomial.eval₂
        (LaurentPolynomial.eval₂ (RingHom.id ℂ) (1 : ℂˣ)) (1 : ℂˣ)) h
    have hQ : reduceTorusAtNegOne Q = 0 := by
      have := congrArg reduceTorusAtNegOne hgP
      simp only [map_mul, reduceTorusAtNegOne_term] at this
      refine (mul_eq_zero.1 (this.symm.trans ?_)).resolve_right hE
      rw [toLaurent_C, show LaurentPolynomial.C (T 1 + 1 : ℂ[T;T⁻¹]) =
        AddMonoidAlgebra.single (0 : ℤ) (T 1 + 1) from rfl, AddMonoidAlgebra.mapRingHom_single,
        show evalNegOne (T 1 + 1 : ℂ[T;T⁻¹]) = 0 by simp [evalNegOne]]
      simp
    obtain ⟨Q', rfl⟩ := exists_eq_mul_of_reduceTorusAtNegOne_eq_zero hQ
    obtain ⟨p', rfl⟩ : Polynomial.X - Polynomial.C (-1) ∣ p := dvd_iff_isRoot.2 (by
      have := congrArg evalNegOne hgp
      rw [map_mul, ← Polynomial.coeff_map, h0, evalNegOne, eval₂_toLaurent] at this
      simpa using this.symm)
    rw [natDegree_mul (X_sub_C_ne_zero _) (right_ne_zero_of_mul hp), natDegree_X_sub_C] at hd
    refine ih g' Q' i n p' (right_ne_zero_of_mul hp) (by omega) ?_ (term_zero_mul_injective hs ?_)
    · rw [Polynomial.coeff_C_mul, map_mul] at hgp
      refine mul_left_cancel₀ (a := (T 1 + 1 : ℂ[T;T⁻¹])) (fun h => hs (by rw [h, map_zero])) ?_
      rw [← mul_assoc, hgp]
      simp
    · rw [← mul_assoc (term variableSquare (LaurentPolynomial.C _) 0) Q', ← hgP, ← mul_assoc,
        term_mul_term, zpow_zero, laurentScale_one, zero_add, map_mul, toLaurent_C]

/-- An annihilator times a polynomial in `M` that is non-zero at `t = -1` is a multiple of the
recurrence polynomial, unless the latter is zero at `t = -1`. -/
theorem exists_relation {f : ℤ → ℂ[T;T⁻¹]} {α : (ℤ[T;T⁻¹])[X][X]}
    (hα : IsRecurrencePolynomial laurentComplexification variableSquare f α)
    (hne : reduceTorusAtNegOne (normalOrdered variableSquare laurentComplexification α) ≠ 0)
    {P : QuantumTorus ℂ[T;T⁻¹] variableSquare} (hP : P ∈ recurrenceIdeal variableSquare f) :
    ∃ g' Q', g'.map evalNegOne ≠ 0 ∧ term variableSquare (toLaurent g') 0 * P =
      Q' * normalOrdered variableSquare laurentComplexification α := by
  have hmem : toLocalized variableSquare P ∈ extendedRecurrenceIdeal variableSquare f :=
    Ideal.mem_map_of_mem _ hP
  rw [← hα.span_eq, Ideal.mem_span_singleton'] at hmem
  obtain ⟨x, hx⟩ := hmem
  obtain ⟨g, Q, hg, hQ⟩ := exists_polynomial_mul_mem_range variableSquare x
  have hgP : term variableSquare (toLaurent g) 0 * P =
      Q * normalOrdered variableSquare laurentComplexification α :=
    toLocalized_injective variableSquare (by
      rw [map_mul, map_mul, toLocalized_polynomial, hQ, mul_assoc, hx])
  obtain ⟨i, hi⟩ : ∃ i, g.coeff i ≠ 0 := by
    by_contra! h
    exact hg (Polynomial.ext (by simpa using h))
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow (g.coeff i)
  refine exists_reduced_relation hne p.natDegree g Q i n p (fun h => hi ?_) le_rfl hp.symm hgP
  rw [h, map_zero] at hp
  exact (isUnit_T (n : ℤ)).mul_left_eq_zero.1 hp.symm

/-- A product of the recurrence polynomial with factors `M - t^(2n)` annihilates the sequence. -/
theorem exists_annihilator {f : ℤ → ℂ[T;T⁻¹]} {α : (ℤ[T;T⁻¹])[X][X]}
    (hα : IsRecurrencePolynomial laurentComplexification variableSquare f α) :
    ∃ c : ℂ[X], c ≠ 0 ∧ ∃ P ∈ recurrenceIdeal variableSquare f, ∀ l m : ℂˣ,
      negOneValue l m P = c.eval (m : ℂ) * (reduceAtNegOne α).evalEval (m : ℂ) (l : ℂ) := by
  classical
  set E := normalOrdered variableSquare laurentComplexification α with hE
  have hmem : toLocalized variableSquare E ∈ extendedRecurrenceIdeal variableSquare f :=
    hα.span_eq ▸ Ideal.mem_span_singleton_self _
  obtain ⟨g, P, hg, hP, hPE⟩ := (mem_extendedRecurrenceIdeal_iff variableSquare f _).1 hmem
  have hPE' : P = term variableSquare (toLaurent g) 0 * E :=
    toLocalized_injective variableSquare (by rw [map_mul, toLocalized_polynomial, hPE])
  let v : ℤ → ℂ[T;T⁻¹] := fun n => ((variableSquare ^ n : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])
  have hv : Function.Injective v := fun a b h => by
    have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 2 two_ne_zero)) h
    simp only [v, variableSquare] at h2
    have h3 : ∀ k : ℤ, LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 2 two_ne_zero)
        (((isUnit_T (R := ℂ) 2).unit ^ k : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = (4 : ℂ) ^ k := fun k => by
      have h4 : Units.map (LaurentPolynomial.eval₂ (RingHom.id ℂ)
          (Units.mk0 2 two_ne_zero)).toMonoidHom (isUnit_T (R := ℂ) 2).unit =
            Units.mk0 4 (by norm_num) := Units.ext (by norm_num)
      exact (congrArg Units.val ((map_zpow _ _ k).trans (by rw [h4]))).trans
        (Units.val_zpow_eq_zpow_val _ _)
    rw [h3, h3] at h2
    have h5 : ((4 : ℝ) ^ a : ℝ) = 4 ^ b := by
      apply Complex.ofReal_injective
      push_cast
      exact h2
    exact zpow_right_injective₀ (by norm_num) (by norm_num) h5
  let N := (g.roots.toFinset.finite_toSet.preimage hv.injOn).toFinset
  let c : ℂ[T;T⁻¹][X] := ∏ n ∈ N, (Polynomial.X - Polynomial.C (v n))
  refine ⟨(Polynomial.X - 1) ^ N.card, pow_ne_zero _ (X_sub_C_ne_zero 1),
    term variableSquare (toLaurent c) 0 * E, ?_, fun l m => ?_⟩
  · change act variableSquare _ f = 0
    rw [map_mul, Module.End.mul_apply]
    ext1 n
    rw [act_term, add_zero, eval₂_toLaurent, smul_eq_mul, Pi.zero_apply]
    have h := congrFun hP n
    rw [hPE', map_mul, Module.End.mul_apply, act_term, add_zero, eval₂_toLaurent, smul_eq_mul,
      Pi.zero_apply, mul_eq_zero] at h
    rcases h with h | h
    · have hn : n ∈ N := by
        simp only [N, Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe,
          Multiset.mem_toFinset, mem_roots hg]
        exact h
      rw [Polynomial.eval₂_finsetProd, Finset.prod_eq_zero hn (by simp [v]), zero_mul]
    · rw [h, mul_zero]
  · rw [map_mul, negOneValue_term, hE, negOneValue_normalOrdered, eval₂_toLaurent]
    simp [c, Polynomial.eval₂_finsetProd, v, evalNegOne_variableSquare_zpow]

/-- If the reduced recurrence polynomial is `A` up to a factor in `M`, and `A` has no factor in
`M` alone, the one-dimensional part of the characteristic variety is the zero set of `A` together
with finitely many lines of constant `M`. -/
theorem exists_finset_curvePart_characteristicVariety {J : ℤ → ℤ[T;T⁻¹]} {A : ℂ[X][X]}
    (hJ : IsAJPair J A) (hAX : ¬Polynomial.X ∣ A)
    (hAC : ∀ m : ℂ, m ≠ 0 → (A.coeff 0).eval m ≠ 0) (hAM : ¬Polynomial.C Polynomial.X ∣ A) :
    ∃ F : Finset ℂ, curvePart (negOneVariety J) =
      {x | A.evalEval x.2 x.1 = 0} ∪ {x | x.2 ∈ F} := by
  classical
  obtain ⟨α, hα, hα0, hA0, a, b, ha, hb, hab⟩ := hJ
  obtain ⟨c', hc', P₁, hP₁, hval⟩ := exists_annihilator hα
  set f := fun n => laurentComplexification (J n)
  set U : Set (ℂ × ℂ) := {x | ∃ l m : ℂˣ, x = ((l : ℂ), (m : ℂ)) ∧
    ∀ P ∈ recurrenceIdeal variableSquare f, negOneValue l m P = 0}
  have hU : negOneVariety J = planeZariskiClosure U := rfl
  rw [hU, curvePart_planeZariskiClosure]
  have hab' : ∀ x : ℂ × ℂ, a.eval x.2 * (reduceAtNegOne α).evalEval x.2 x.1 =
      b.eval x.2 * A.evalEval x.2 x.1 := fun x => by
    simpa [evalEval_C] using congrArg (evalEval x.2 x.1) hab
  have hne : reduceTorusAtNegOne (normalOrdered variableSquare laurentComplexification α) ≠ 0 := by
    intro h
    refine hα0 ((mul_eq_zero.1 (CharacterVariety.eq_zero_of_evalEval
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
  have hbound : Polynomial.C (c' * b) * A ∈ planeVanishingIdeal U := by
    rintro x ⟨l, m, rfl, hx⟩
    have h1 := hval l m
    rw [hx P₁ hP₁] at h1
    have h2 := hab' ((l : ℂ), (m : ℂ))
    simp only [evalEval_mul, evalEval_C, Polynomial.eval_mul]
    linear_combination (-a.eval (m : ℂ)) * h1 - c'.eval (m : ℂ) * h2
  have hU0 : planeVanishingIdeal U ≠ ⊥ := fun h =>
    mul_ne_zero (Polynomial.C_ne_zero.2 (mul_ne_zero hc' hb)) hA0
      ((Submodule.eq_bot_iff _).1 h _ hbound)
  have hfac : ∀ p : ℂ[X][X], Irreducible p → p ∣ A →
      ∀ q ∈ planeVanishingIdeal U, p ∣ q := by
    intro p hp hpA q hq
    have hax : ¬p ∣ Polynomial.X * Polynomial.C Polynomial.X := fun h => by
      rcases hp.prime.dvd_or_dvd h with h | h
      · exact hAX ((hp.associated_of_dvd irreducible_X h).symm.dvd.trans hpA)
      · exact hAM ((hp.associated_of_dvd
          (Polynomial.prime_C_iff.2 (prime_X (R := ℂ))).irreducible h).symm.dvd.trans hpA)
    refine PlaneCurve.dvd_of_torus_zeros_subset hp hax fun m l hm hl hml => ?_
    refine hq (l, m) ⟨Units.mk0 l hl, Units.mk0 m hm, rfl, fun P hP => ?_⟩
    obtain ⟨g, Q, hg, hgP⟩ := exists_relation hα hne hP
    obtain ⟨i, j, P', hP'⟩ := exists_polynomial_value P
    suffices p ∣ P' by
      obtain ⟨r, rfl⟩ := this
      have := hP' (Units.mk0 l hl) (Units.mk0 m hm)
      simp [evalEval_mul, hml, hl, hm] at this
      exact this
    refine (hp.prime.dvd_or_dvd (PlaneCurve.dvd_of_torus_zeros_subset hp hax
      (q := Polynomial.C (g.map evalNegOne * a) * P') fun y z hy hz hyz => ?_)).resolve_left
      fun h => ?_
    · obtain ⟨r, hr⟩ := hpA
      have h1 := congrArg (negOneValue (Units.mk0 z hz) (Units.mk0 y hy)) hgP
      rw [map_mul, map_mul, negOneValue_term, eval₂_toLaurent, negOneValue_normalOrdered] at h1
      have h2 := hP' (Units.mk0 z hz) (Units.mk0 y hy)
      have h3 := hab' (z, y)
      rw [hr] at h3
      simp only [Units.val_mk0, zpow_zero, Units.val_one, mul_one, ← Polynomial.eval_map] at h1 h2
      simp only [evalEval_mul, hyz, zero_mul, mul_zero] at h3
      simp only [evalEval_mul, evalEval_C, Polynomial.eval_mul, ← h2]
      linear_combination (z ^ i * y ^ j * a.eval y) * h1 +
        (z ^ i * y ^ j * negOneValue (Units.mk0 z hz) (Units.mk0 y hy) Q) * h3
    · obtain ⟨r, hr0, hpr⟩ := exists_root_of_dvd_C hp (mul_ne_zero hg ha) h
      rcases eq_or_ne r 0 with rfl | hr
      · exact hAM (by simpa using hpr.symm.dvd.trans hpA)
      · obtain ⟨u, hu⟩ := hpr.symm.dvd.trans hpA
        exact hAC r hr (by simp [hu])
  refine ⟨(c' * b).roots.toFinset.filter fun r =>
    ∀ q ∈ planeVanishingIdeal U, ∀ l, q.evalEval r l = 0, Set.ext fun x => ?_⟩
  rw [mem_curvePart_iff hU0, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Finset.mem_filter,
    Multiset.mem_toFinset, mem_roots (mul_ne_zero hc' hb)]
  constructor
  · rintro ⟨p, hp, hdvd, hx⟩
    rcases hp.prime.dvd_or_dvd (hdvd _ hbound) with h | h
    · obtain ⟨r, hr0, hpr⟩ := exists_root_of_dvd_C hp (mul_ne_zero hc' hb) h
      obtain ⟨u, hu⟩ := hpr.dvd
      have hxr : x.2 = r := by
        have := congrArg (evalEval x.2 x.1) hu
        simp [evalEval_C, hx, sub_eq_zero] at this
        exact this
      refine Or.inr ⟨hxr ▸ hr0, fun q hq l => ?_⟩
      obtain ⟨v, rfl⟩ := hpr.symm.dvd.trans (hdvd q hq)
      simp [evalEval_C, hxr]
    · obtain ⟨r, rfl⟩ := h
      simp [hx]
  · rintro (hx | ⟨-, hx⟩)
    · obtain ⟨p, hp, hpA, hpx⟩ := exists_irreducible_factor hA0 hx
      exact ⟨p, hp, hfac p hp hpA, hpx⟩
    · have hp : Irreducible (Polynomial.C (Polynomial.X - Polynomial.C x.2) : ℂ[X][X]) :=
        (Polynomial.prime_C_iff.2 (prime_X_sub_C _)).irreducible
      refine ⟨_, hp, fun q hq => PlaneCurve.dvd_of_zeros_subset hp fun m l h => ?_, ?_⟩
      · simp [evalEval_C, sub_eq_zero] at h
        exact h ▸ hx q hq l
      · simp [evalEval_C]

/-- For a knot with A-polynomial `A` without factor in `M` alone that forms an AJ pair with `J`,
the characteristic variety of `J` is essentially equal to the deformation variety. -/
theorem essentiallyEqual_characteristicVariety {J : ℤ → ℤ[T;T⁻¹]} {A : ℂ[X][X]}
    {K : Set SphereThree} (hA : IsKnotAPolynomial K A) (hJ : IsAJPair J A)
    (hAC : ∀ m : ℂ, m ≠ 0 → (A.coeff 0).eval m ≠ 0) :
    ∃ V, IsDeformationVariety K V ∧ EssentiallyEqual (negOneVariety J) V := by
  obtain ⟨τ, hτ, ho, hS, hK, hA⟩ := hA
  refine ⟨_, ⟨τ, hτ, ho, hS, hK, rfl⟩, ?_⟩
  obtain ⟨F, hF⟩ := exists_finset_curvePart_characteristicVariety hJ hA.2.1 hAC hA.2.2.1
  refine ⟨F, ?_⟩
  rw [hF, curvePart_planeZariskiClosure, hA.curvePart_eigenvalueSet]

end Canon
