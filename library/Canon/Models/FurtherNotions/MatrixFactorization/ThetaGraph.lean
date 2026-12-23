/-
The cohomology of the theta graph for `n = 4`.
-/
import Canon.Models.FurtherNotions.MatrixFactorization.KoszulAppend
import Canon.Lemmas.RingTheory.MvPolynomial.SquareModel
import Canon.Models.FurtherNotions.MatrixFactorization.Theta
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.AdjoinRoot

/-!
# The theta graph for `n = 4`

The theta graph has two vertices, joined by two edges with the label `1` and by one edge with the
label `2`. Let `x₁`, `x₂` be the variables of the thin edges and `s₁`, `s₂` the elementary symmetric
polynomials of the thick edge. The potential of a vertex for `n = 4` is
`g₁ (x₁ + x₂ - s₁) + g₂ (x₁ x₂ - s₂)`, that of the other one is its negative, and the factorization
of the graph is the tensor product of the two Koszul factorizations. Its cohomology is
`ℚ[x₁, x₂] / (h₃, h₄)` for the complete symmetric polynomials `h₃` and `h₄`, and has dimension `12`.

## Main results

* `KhovanovRozansky.Theta.nonempty_cohomologyEquiv`: the cohomology is the quotient of
  `ℚ[x₁, x₂, s₁, s₂]` by the ideal of `x₁ + x₂ - s₁`, `x₁ x₂ - s₂`, `g₁` and `g₂`.
* `KhovanovRozansky.Theta.ideal_eq`: in this ideal `h₃` and `h₄` can replace `g₁` and `g₂`.
* `KhovanovRozansky.Theta.finrank_cohomology`: the dimension is `12`.
-/

open MvPolynomial FreeFactorization

namespace KhovanovRozansky.Theta

/-! ### The substitution -/

/-- A substitution that is the identity on the variables modulo an ideal is the identity modulo
the ideal. -/
theorem sub_aeval_mem {v : Fin 4 → Ring} {I : Ideal Ring} (h : ∀ i, X i - v i ∈ I) (p : Ring) :
    p - aeval v p ∈ I := by
  have h₁ : Ideal.Quotient.mkₐ ℚ I = (Ideal.Quotient.mkₐ ℚ I).comp (aeval v) :=
    algHom_ext fun i => by
      rw [AlgHom.comp_apply, aeval_X]
      exact Ideal.Quotient.eq.2 (h i)
  exact Ideal.Quotient.eq.1 (AlgHom.congr_fun h₁ p)

/-- The polynomial `h₃ = x₁³ + x₁² x₂ + x₁ x₂² + x₂³`. -/
noncomputable def h₃ : Ring := X 0 ^ 3 + X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 + X 1 ^ 3

/-- The polynomial `h₄ = x₁⁴ + x₁³ x₂ + x₁² x₂² + x₁ x₂³ + x₂⁴`. -/
noncomputable def h₄ : Ring :=
  X 0 ^ 4 + X 0 ^ 3 * X 1 + X 0 ^ 2 * X 1 ^ 2 + X 0 * X 1 ^ 3 + X 1 ^ 4

/-- The polynomial `h₄` is `x₁⁴ + x₂ h₃`. -/
theorem h₄_eq : h₄ = X 0 ^ 4 + X 1 * h₃ := by
  rw [h₄, h₃]
  ring

/-- The variable `x₁` does not divide `h₃`. -/
theorem not_X_dvd_h₃ : ¬ (X 0 : Ring) ∣ h₃ := fun ⟨q, h⟩ => by
  have := congrArg (eval ![0, 1, 0, 0]) h
  simp [h₃] at this

/-- The substitution of `x₁ + x₂` for `s₁` and of `x₁ x₂` for `s₂`. -/
noncomputable def subst : Ring →ₐ[ℚ] Ring := aeval ![X 0, X 1, X 0 + X 1, X 0 * X 1]

/-- The substitution kills the differences. -/
theorem subst_difference (i : Fin 2) : subst (difference i) = 0 := by
  fin_cases i <;> simp [subst, difference]

/-- The substitution sends `g₁` to `5 h₄`. -/
theorem subst_quotient_zero : subst (quotient 0) = 5 * h₄ := by
  simp only [subst, quotient, h₄, Matrix.cons_val_zero, map_add, map_mul, map_pow, map_sub,
    map_ofNat, aeval_X]
  simp
  ring

/-- The substitution sends `g₂` to `-5 h₃`. -/
theorem subst_quotient_one : subst (quotient 1) = -5 * h₃ := by
  simp only [subst, quotient, h₃, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_mul,
    map_pow, map_sub, map_ofNat, aeval_X]
  simp
  ring

/-- Modulo the differences a polynomial is equal to its substitution. -/
theorem sub_subst_mem {I : Ideal Ring} (h : ∀ i, difference i ∈ I) (p : Ring) :
    p - subst p ∈ I := by
  refine sub_aeval_mem (fun i => ?_) p
  fin_cases i
  · exact (sub_self (X 0 : Ring)).symm ▸ zero_mem _
  · exact (sub_self (X 1 : Ring)).symm ▸ zero_mem _
  · exact neg_sub (X 0 + X 1 : Ring) (X 2) ▸ neg_mem (h 0)
  · exact neg_sub (X 0 * X 1 : Ring) (X 3) ▸ neg_mem (h 1)

/-- The constant `5` is a unit. -/
theorem isUnit_five : IsUnit (5 : Ring) := by
  have := (isUnit_iff_ne_zero.2 (by norm_num : (5 : ℚ) ≠ 0)).map (C : ℚ →+* Ring)
  rwa [map_ofNat] at this

/-- An ideal with the differences contains `g₁` if and only if it contains `h₄`. -/
theorem quotient_zero_mem_iff {I : Ideal Ring} (h : ∀ i, difference i ∈ I) :
    quotient 0 ∈ I ↔ h₄ ∈ I := by
  refine Iff.trans ?_ (Ideal.unit_mul_mem_iff_mem I isUnit_five)
  rw [← subst_quotient_zero]
  exact ⟨fun h' => (Submodule.sub_mem_iff_right _ h').1 (sub_subst_mem h _),
    fun h' => (Submodule.sub_mem_iff_left _ h').1 (sub_subst_mem h _)⟩

/-- An ideal with the differences contains `g₂` if and only if it contains `h₃`. -/
theorem quotient_one_mem_iff {I : Ideal Ring} (h : ∀ i, difference i ∈ I) :
    quotient 1 ∈ I ↔ h₃ ∈ I := by
  refine Iff.trans ?_ (Ideal.unit_mul_mem_iff_mem I isUnit_five.neg)
  rw [← subst_quotient_one]
  exact ⟨fun h' => (Submodule.sub_mem_iff_right _ h').1 (sub_subst_mem h _),
    fun h' => (Submodule.sub_mem_iff_left _ h').1 (sub_subst_mem h _)⟩

/-! ### The regular sequence -/

/-- The polynomials killed by the substitution are those of the ideal of the differences. -/
theorem subst_eq_zero_iff (p : Ring) :
    subst p = 0 ↔ p ∈ Ideal.ofList [-difference 0, -difference 1] := by
  refine ⟨fun h => sub_zero p ▸ h ▸ sub_subst_mem (fun i => neg_mem_iff.1 (Ideal.subset_span
    (by fin_cases i <;> simp))) p, fun hp => ?_⟩
  have h : Ideal.ofList [-difference 0, -difference 1] ≤ RingHom.ker subst :=
    Ideal.span_le.2 fun p hp => by
      rcases List.mem_pair.1 hp with rfl | rfl <;>
        exact (map_neg subst _).trans (neg_eq_zero.2 (subst_difference _))
  exact h hp

/-- The polynomials whose substitution is divisible by `h₃` are those of the ideal of the
differences and of `g₂`. -/
theorem h₃_dvd_subst_iff (p : Ring) :
    h₃ ∣ subst p ↔ p ∈ Ideal.ofList [-difference 0, -difference 1, quotient 1] := by
  have hJ (i : Fin 2) : difference i ∈ Ideal.ofList [-difference 0, -difference 1, quotient 1] :=
    neg_mem_iff.1 (Ideal.subset_span (by fin_cases i <;> simp))
  constructor
  · intro ⟨q, hq⟩
    have h₂ := add_mem (sub_subst_mem hJ p)
      (Ideal.mul_mem_right q _ ((quotient_one_mem_iff hJ).1 (Ideal.subset_span (by simp))))
    rwa [← hq, sub_add_cancel] at h₂
  · have h : Ideal.ofList [-difference 0, -difference 1, quotient 1] ≤
        (Ideal.span {h₃}).comap subst :=
      Ideal.span_le.2 fun p hp => by
        rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
        rcases List.mem_cons.1 hp with rfl | hp
        · exact (map_neg subst _).trans (neg_eq_zero.2 (subst_difference 0)) ▸ dvd_zero _
        · rcases List.mem_pair.1 hp with rfl | rfl
          · exact (map_neg subst _).trans (neg_eq_zero.2 (subst_difference 1)) ▸ dvd_zero _
          · exact subst_quotient_one ▸ dvd_mul_left _ _
    exact fun hp => Ideal.mem_span_singleton.1 (h hp)

/-- The differences with the opposite sign, `g₂` and `g₁` form a weakly regular sequence. -/
theorem isWeaklyRegular : RingTheory.Sequence.IsWeaklyRegular Ring
    [-difference 0, -difference 1, quotient 1, quotient 0] := by
  refine RingTheory.Sequence.isWeaklyRegular_of_forall_mul_mem _ fun n hn m hm => ?_
  simp only [List.length_cons, List.length_nil] at hn
  interval_cases n
  · rw [List.take_zero, Ideal.ofList_nil] at hm ⊢
    refine (mul_eq_zero.1 hm).resolve_left fun h => ?_
    have := congrArg (eval ![0, 0, 1, 0]) h
    simp [difference] at this
  · change m ∈ Ideal.ofList [-difference 0]
    change -difference 1 * m ∈ Ideal.ofList [-difference 0] at hm
    rw [Ideal.ofList_singleton] at hm ⊢
    let v : Fin 4 → Ring := ![X 0, X 1, X 0 + X 1, X 3]
    have h₁ := sub_aeval_mem (v := v) (I := Ideal.span {-difference 0})
      (fun i => by fin_cases i <;> simp [v, difference]) m
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hm
    have h₂ : aeval v (-difference 1) * aeval v m = aeval v (-difference 0) * aeval v c := by
      rw [← map_mul, ← map_mul, hc]
    have h₃ : aeval v (-difference 0) = 0 := by simp [v, difference]
    have h₄ : aeval v (-difference 1) ≠ 0 := fun h => by
      have := congrArg (eval ![0, 0, 0, 1]) h
      simp [v, difference] at this
    rw [h₃, zero_mul] at h₂
    rwa [(mul_eq_zero.1 h₂).resolve_left h₄, sub_zero] at h₁
  · change m ∈ Ideal.ofList [-difference 0, -difference 1]
    change quotient 1 * m ∈ Ideal.ofList [-difference 0, -difference 1] at hm
    rw [← subst_eq_zero_iff] at hm ⊢
    rw [map_mul, subst_quotient_one] at hm
    refine (mul_eq_zero.1 hm).resolve_left (mul_ne_zero (neg_ne_zero.2 isUnit_five.ne_zero) ?_)
    exact fun h => not_X_dvd_h₃ (h ▸ dvd_zero _)
  · change m ∈ Ideal.ofList [-difference 0, -difference 1, quotient 1]
    change quotient 0 * m ∈ Ideal.ofList [-difference 0, -difference 1, quotient 1] at hm
    rw [← h₃_dvd_subst_iff] at hm ⊢
    rw [map_mul, subst_quotient_zero, mul_assoc, isUnit_five.dvd_mul_left, h₄_eq, add_mul,
      mul_right_comm, dvd_add_left (dvd_mul_left _ _)] at hm
    obtain ⟨c, hc⟩ := hm
    obtain ⟨c, rfl⟩ := (X_prime (R := ℚ) (i := (0 : Fin 4))).pow_dvd_of_dvd_mul_left 4
      not_X_dvd_h₃ ⟨_, hc.symm⟩
    rw [mul_left_comm] at hc
    exact ⟨c, mul_left_cancel₀ (pow_ne_zero 4 (X_ne_zero 0)) hc⟩

/-! ### The cohomology -/

/-- The ideal of the theta graph, generated by the differences and the quotients. -/
noncomputable def ideal : Ideal Ring := Ideal.span (Set.range difference ∪ Set.range quotient)

/-- The ideal of the theta graph contains the differences. -/
theorem difference_mem (i : Fin 2) : difference i ∈ ideal := Ideal.subset_span (Or.inl ⟨i, rfl⟩)

/-- The ideal of the theta graph contains the quotients. -/
theorem quotient_mem (i : Fin 2) : quotient i ∈ ideal := Ideal.subset_span (Or.inr ⟨i, rfl⟩)

/-- The ideal of the theta graph contains `h₃`. -/
theorem h₃_mem : h₃ ∈ ideal := (quotient_one_mem_iff difference_mem).1 (quotient_mem 1)

/-- The ideal of the theta graph contains `h₄`. -/
theorem h₄_mem : h₄ ∈ ideal := (quotient_zero_mem_iff difference_mem).1 (quotient_mem 0)

/-- The ideal of the theta graph is generated by the differences, `h₃` and `h₄`. -/
theorem ideal_eq : ideal = Ideal.span (Set.range difference ∪ {h₃, h₄}) := by
  have hd (i : Fin 2) : difference i ∈ Ideal.span (Set.range difference ∪ {h₃, h₄}) :=
    Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hd i
    · fin_cases i
      · exact (quotient_zero_mem_iff hd).2 (Ideal.subset_span (Or.inr (Or.inr rfl)))
      · exact (quotient_one_mem_iff hd).2 (Ideal.subset_span (Or.inr (Or.inl rfl)))
  · rintro _ (⟨i, rfl⟩ | rfl | rfl)
    exacts [difference_mem i, h₃_mem, h₄_mem]

/-- The cohomology of the theta graph is the quotient of `ℚ[x₁, x₂, s₁, s₂]` by its ideal. -/
theorem nonempty_cohomologyEquiv (k k' : Fin 2 → ℤ) :
    Nonempty ((factorization k k').Cohomology ≃ₗ[Ring] Ring ⧸ ideal) := by
  obtain ⟨e⟩ := (isReindexed_koszul_tensor_koszul quotient difference k 2 quotient (-difference)
    k').nonempty_cohomologyEquiv
  let f : Fin (2 + 2) → Bool := ![true, true, false, false]
  let σ : Equiv.Perm (Fin (2 + 2)) := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩
  refine ⟨e.trans ((koszulCohomologyEquiv (f := f) (σ := σ) (Fin.append k k') ?_ ?_).trans
    (Submodule.quotEquivOfEq _ _ ?_))⟩
  · exact isWeaklyRegular
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
      add_neg_cancel]
  · refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [quotient_mem 0, quotient_mem 1, neg_mem (difference_mem 0),
        neg_mem (difference_mem 1)]
    · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine neg_mem_iff.1 (Ideal.subset_span ?_)
        fin_cases i
        exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
      · refine Ideal.subset_span ?_
        fin_cases i
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- The ring `ℚ[x] / (x⁴)`. -/
abbrev Trunc : Type := AdjoinRoot (Polynomial.X ^ 4 : Polynomial ℚ)

/-- The polynomial `y³ + x y² + x² y + x³` over `ℚ[x] / (x⁴)`. -/
noncomputable def cubic : Polynomial Trunc :=
  .X ^ 3 + (.C (AdjoinRoot.root _) * .X ^ 2 + .C (AdjoinRoot.root _ ^ 2) * .X +
    .C (AdjoinRoot.root _ ^ 3))

/-- The polynomial is monic. -/
theorem monic_cubic : cubic.Monic :=
  Polynomial.monic_X_pow_add (by compute_degree!)

/-- The ring `ℚ[x, y] / (x⁴, y³ + x y² + x² y + x³)` has dimension `12`. -/
theorem finrank_adjoinRoot_cubic : Module.finrank ℚ (AdjoinRoot cubic) = 12 := by
  have : Nontrivial Trunc := AdjoinRoot.nontrivial _ (by simp)
  have h₁ : Module.finrank ℚ Trunc = 4 := by
    rw [(AdjoinRoot.powerBasis' (Polynomial.monic_X_pow 4)).finrank]
    exact Polynomial.natDegree_X_pow 4
  have h₂ : Module.finrank Trunc (AdjoinRoot cubic) = 3 := by
    rw [(AdjoinRoot.powerBasis' monic_cubic).finrank]
    change cubic.natDegree = 3
    unfold cubic
    compute_degree!
  have := monic_cubic.free_adjoinRoot
  rw [← Module.finrank_mul_finrank ℚ Trunc, h₁, h₂]

/-- The quotient by the ideal of the theta graph is `ℚ[x, y] / (x⁴, y³ + x y² + x² y + x³)`. -/
theorem nonempty_quotientEquiv : Nonempty ((Ring ⧸ ideal) ≃ₐ[ℚ] AdjoinRoot cubic) := by
  let x : AdjoinRoot cubic := .of cubic (.root _)
  let y : AdjoinRoot cubic := .root _
  have hx : x ^ 4 = 0 := by
    rw [← map_pow, AdjoinRoot.root, ← map_pow, AdjoinRoot.mk_self, map_zero]
  have hy : y ^ 3 + (x * y ^ 2 + x ^ 2 * y + x ^ 3) = 0 := by
    have h : AdjoinRoot.mk cubic (.X ^ 3 + (.C (.root _) * .X ^ 2 + .C (.root _ ^ 2) * .X +
      .C (.root _ ^ 3))) = 0 := AdjoinRoot.mk_self
    rwa [map_add, map_add, map_add, map_mul, map_mul, map_pow, map_pow, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_C, map_pow, map_pow] at h
  have hx' : (X 0 : Ring) ^ 4 ∈ ideal :=
    (Submodule.add_mem_iff_left _ (Ideal.mul_mem_left _ _ h₃_mem)).1 (h₄_eq ▸ h₄_mem)
  obtain ⟨φ, hφ⟩ : ∃ φ : Trunc →ₐ[ℚ] Ring ⧸ ideal, φ (.root _) = Ideal.Quotient.mk ideal (X 0) :=
    ⟨AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ _) (Ideal.Quotient.mk ideal (X 0)) (by
      rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hx'), AdjoinRoot.liftAlgHom_root _ _ _ _⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Ring ⧸ ideal →ₐ[ℚ] AdjoinRoot cubic,
      ∀ i, ψ (Ideal.Quotient.mk ideal (X i)) = ![x, y, x + y, x * y] i := by
    have h : ideal ≤ RingHom.ker (aeval ![x, y, x + y, x * y]) := Ideal.span_le.2 (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i <;> simp [difference]
      · fin_cases i
        · simp [quotient]
          linear_combination 5 * hx + 5 * y * hy
        · simp [quotient]
          linear_combination - 5 * hy)
    exact ⟨Ideal.Quotient.liftₐ ideal (aeval ![x, y, x + y, x * y]) fun p hp => h hp,
      fun i => aeval_X _ i⟩
  obtain ⟨χ, hχ, hχ'⟩ : ∃ χ : AdjoinRoot cubic →ₐ[ℚ] Ring ⧸ ideal,
      χ x = Ideal.Quotient.mk ideal (X 0) ∧ χ y = Ideal.Quotient.mk ideal (X 1) := by
    refine ⟨AdjoinRoot.liftAlgHom _ φ (Ideal.Quotient.mk ideal (X 1)) ?_, ?_, ?_⟩
    · have h : Ideal.Quotient.mk ideal h₃ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h₃_mem
      simp only [h₃, map_add, map_mul, map_pow] at h
      rw [cubic]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, map_pow, RingHom.coe_coe, hφ]
      linear_combination h
    · rw [AdjoinRoot.liftAlgHom_of, hφ]
    · exact AdjoinRoot.liftAlgHom_root _ _ _ _
  refine ⟨AlgEquiv.ofAlgHom ψ χ (AdjoinRoot.algHom_ext' (AdjoinRoot.algHom_ext ?_) ?_)
    (Ideal.Quotient.algHom_ext _ (algHom_ext fun i => ?_))⟩
  · exact (congrArg ψ hχ).trans (hψ 0)
  · exact (congrArg ψ hχ').trans (hψ 1)
  · refine (congrArg χ (hψ i)).trans ?_
    fin_cases i
    · exact hχ
    · exact hχ'
    · refine (map_add χ x y).trans ?_
      rw [hχ, hχ', ← map_add]
      exact Ideal.Quotient.eq.2 (difference_mem 0)
    · refine (map_mul χ x y).trans ?_
      rw [hχ, hχ', ← map_mul]
      exact Ideal.Quotient.eq.2 (difference_mem 1)

/-- The cohomology of the theta graph for `n = 4` has dimension `12`. -/
theorem finrank_cohomology (k k' : Fin 2 → ℤ) :
    Module.finrank ℚ (factorization k k').Cohomology = 12 := by
  obtain ⟨e⟩ := nonempty_cohomologyEquiv k k'
  obtain ⟨e'⟩ := nonempty_quotientEquiv
  rw [(e.restrictScalars ℚ).finrank_eq, e'.toLinearEquiv.finrank_eq, finrank_adjoinRoot_cubic]

end KhovanovRozansky.Theta
