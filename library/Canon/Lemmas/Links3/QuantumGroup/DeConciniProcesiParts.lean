/-
Bases of the parts of the integral form of De Concini and Procesi.
-/
import Canon.Lemmas.Links3.QuantumGroup.DeConciniProcesiForm
import Canon.Lemmas.Links3.QuantumGroup.RationalParts
import Canon.Published3.QuantumGroup.DeConciniProcesiEvenForm

/-!
# Bases of the parts of the form `V_ℤ`

The positive part, the even negative part and the even part of the integral form `V_ℤ` of De Concini
and Procesi are its intersections with parts of the quantum group over the field of rational
functions in `v`. Along a longest reduced word each of them is spanned by some of the products
`(q; q)_m (q; q)_n F^(m) K_γ E^(n)` that span `V_ℤ`.

## Main results

* `Published3.DeConciniProcesi.positivePart_eq_span`: the positive part.
* `Published3.DeConciniProcesi.evenNegativePart_eq_span`: the even negative part.
* `Published3.DeConciniProcesi.evenForm_eq_span`: the even part.
* `Published3.DeConciniProcesi.form_eq_mul`: the triangular decomposition of `V_ℤ`.
* `Published3.DeConciniProcesi.evenForm_eq_mul`: the triangular decomposition of the even part.
* `Published3.DeConciniProcesi.smul_mem_form_iff`: the multiples of a product `F^(m) K_γ E^(n)` that
  lie in `V_ℤ`.
-/

noncomputable section

namespace Published3.DeConciniProcesi

open PowerSeries TensorProduct _root_.QuantumGroup

section NonZero

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- The factors `(q; q)_n` do not vanish. -/
theorem pochhammer_ne_zero (ht : constantCoeff t ≠ 0) (w : List I) (n : Fin w.length → ℕ) :
    pochhammer k C t w n ≠ 0 := by
  have := algebraRat.charZero k
  refine Finset.prod_ne_zero_iff.2 fun r _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
  have h2 := C.d_pos (w.get r)
  have h3 := (Finset.mem_Icc.1 hj).1
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast]
  refine sub_ne_zero.2 fun h => ?_
  have h1 := UhB.coeff_one_q_zpow t ((2 * C.d (w.get r) * j : ℕ) : ℤ)
  rw [← h, coeff_one, if_neg one_ne_zero] at h1
  exact mul_ne_zero (Int.cast_ne_zero.2 (by positivity)) ht h1.symm

/-- The factors `(q; q)_n` are Laurent polynomials in `v`. -/
theorem pochhammer_mem (w : List I) (n : Fin w.length → ℕ) :
    pochhammer k C t w n ∈ UhB.integerRing k t :=
  prod_mem fun r _ => prod_mem fun j _ => sub_mem (one_mem _) (pow_mem (by
    rw [Units.val_pow_eq_pow_val]
    exact pow_mem (Subring.subset_closure (Set.mem_insert _ _)) _) j)

/-- The factor `(q; q)_0` is `1`. -/
theorem pochhammer_zero (w : List I) : pochhammer k C t w 0 = 1 := by
  simp [pochhammer, qPochhammerSelf]

/-- The products of divided powers with all exponents `0` are `1`. -/
theorem prod_dividedPower_zero {B : Type*} [Ring B] {R : Type*} [CommRing R] [Algebra R B] {n : ℕ}
    (v : Fin n → Rˣ) (x : Fin n → B) :
    (List.ofFn fun r => dividedPowerB (v r) (x r) ((0 : Fin n → ℕ) r)).reverse.prod = 1 := by
  simp [dividedPower_zero, List.ofFn_const]

end NonZero

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {w : List I}

/-- **The part of the form `V_ℤ` in a part of the quantum group.**  Let the elements
`F^(m) K_γ E^(n)` of a longest word, for a family of triples `(m, γ, n)`, lie in the subalgebra that
a set `S` generates over the rational functions in `v`, and span it over the field of fractions of
`k⟦X⟧`.  Then the elements of `V_ℤ` in this subalgebra are spanned by the products
`(q; q)_m (q; q)_n F^(m) K_γ E^(n)` of the family. -/
theorem form_inf_eq_span (hw : C.IsLongestWord w) {S : Set (UhB k C t)} {κ : Type*}
    (m n : κ → Fin w.length → ℕ) (γ : κ → I →₀ ℤ)
    (h1 : ∀ j, UhB.negDividedMonomial k C t w (m j) * (UhB.rootK k C t (γ j) : UhB k C t) *
      UhB.posDividedMonomial k C t w (n j) ∈ UhB.rationalSubalgebra k C t S)
    (h2 : ∀ x ∈ UhB.rationalSubalgebra k C t S, ∃ y ∈ Submodule.span (FractionRing k⟦X⟧)
      (Set.range fun j => Uq.negDividedMonomial (FractionRing k⟦X⟧) (UhB.qFrac k t) C w (m j) *
        Uq.K _ _ (RootDatum.rootLattice C) (γ j) *
        Uq.posDividedMonomial (FractionRing k⟦X⟧) (UhB.qFrac k t) C w (n j)),
      UhB.ofUq k C t ht y = Hadic.fracMk k (UhB k C t) x) :
    Subalgebra.toSubmodule (form k C t hC ht ⊓ UhB.rationalSubalgebra k C t S) =
      Submodule.span (UhB.integerRing k t) (Set.range fun j =>
        (pochhammer k C t w (m j) * pochhammer k C t w (n j)) •
          (UhB.negDividedMonomial k C t w (m j) * (UhB.rootK k C t (γ j) : UhB k C t) *
            UhB.posDividedMonomial k C t w (n j))) := by
  have hform : ∀ x, x ∈ form k C t hC ht ↔ x ∈ Submodule.span (UhB.integerRing k t)
      (Set.range fun p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) =>
        (pochhammer k C t w p.1 * pochhammer k C t w p.2.2) •
          (UhB.negDividedMonomial k C t w p.1 * (UhB.rootK k C t p.2.1 : UhB k C t) *
            UhB.posDividedMonomial k C t w p.2.2)) := fun x => by
    rw [← form_eq_span hC ht hw, Subalgebra.mem_toSubmodule]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨y, hy, hyx⟩ := h2 x hx'
    obtain ⟨B, hB⟩ := PartBases.exists_basis (k := FractionRing k⟦X⟧) hC
      (UhB.qFrac_pow_ne_one k t ht) hw
    have h := UhB.mem_span_image_of_mem_span hC ht B _ (fun p => ?_)
      (fun p => pochhammer k C t w p.1 * pochhammer k C t w p.2.2)
      (fun p => mul_ne_zero (pochhammer_ne_zero ht _ _) (pochhammer_ne_zero ht _ _))
      (Set.range fun j => (m j, γ j, n j)) ((hform x).1 hx) ?_ hyx
    · rwa [← Set.range_comp] at h
    · rw [hB p.1 p.2.1 p.2.2, map_mul, map_mul, UhB.ofUq_negDividedMonomial, UhB.ofUq_K,
        UhB.ofUq_posDividedMonomial, map_mul, map_mul]
    · refine Submodule.span_mono ?_ hy
      rintro _ ⟨j, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, hB _ _ _⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨(hform _).2 (Submodule.subset_span ⟨(m j, γ j, n j), rfl⟩), Subalgebra.smul_mem _ (h1 j)
      (⟨_, mul_mem (pochhammer_mem w (m j)) (pochhammer_mem w (n j))⟩ : UhB.integerRing k t)⟩

include hC ht in
/-- The monomials `E^(n)` of a longest word lie in the part `U_q⁺` of the quantum group. -/
theorem posDividedMonomial_mem (hw : C.IsLongestWord w) (n : Fin w.length → ℕ) :
    UhB.posDividedMonomial k C t w n ∈ UhB.rationalPositive k C t := by
  refine UhB.mem_rationalSubalgebra_of_ofGeneric hC ht (T := Set.range (Uq.E _ _ _)) ?_
    ((PartBases.linearIndependent_span_dividedMonomial (k := RatFunc ℚ) hC
      LusztigAlgebraB.inv_mk0_X_pow_ne_one hw).1.2.le (Submodule.subset_span ⟨n, rfl⟩))
    (UhB.ofGeneric_posDividedMonomial ht w n)
  rintro _ ⟨i, rfl⟩
  exact ⟨_, ⟨i, rfl⟩, UhB.ofGeneric_E ht i⟩

include hC ht in
/-- The products `F^(m) K_m` of a longest word lie in the part `U_q^{ev,-}` of the quantum group. -/
theorem negDividedMonomial_mul_rootK_mem (hw : C.IsLongestWord w) (m : Fin w.length → ℕ) :
    UhB.negDividedMonomial k C t w m *
        (UhB.rootK k C t (∑ r, m r • C.wordRoot w r) : UhB k C t) ∈
      UhB.rationalEvenNegative k C t := by
  refine UhB.mem_rationalSubalgebra_of_ofGeneric hC ht
    (T := Set.range fun i => Uq.F _ _ _ i * Uq.K _ _ _ (Finsupp.single i 1)) ?_
    ((PartBases.span_negDividedMonomial_mul_K (k := RatFunc ℚ) hC
      LusztigAlgebraB.inv_mk0_X_pow_ne_one hw).le (Submodule.subset_span ⟨m, rfl⟩)) ?_
  · rintro _ ⟨i, rfl⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [map_mul, UhB.ofGeneric_F, UhB.ofGeneric_K, map_mul, UhB.rootK_lattice_single, zpow_one]
  · rw [map_mul, UhB.ofGeneric_negDividedMonomial, UhB.ofGeneric_K, map_mul]

include hC ht in
/-- The elements `K_{2 γ}` lie in the part `U_q^{ev,0}` of the quantum group. -/
theorem rootK_two_nsmul_mem (γ : I →₀ ℤ) :
    (UhB.rootK k C t (2 • γ) : UhB k C t) ∈ UhB.rationalEvenCartan k C t := by
  refine UhB.mem_rationalSubalgebra_of_ofGeneric hC ht
    (T := PartBases.cartanSquares (RatFunc ℚ) LusztigFree.vParameter C) ?_
    (PartBases.span_K_two_nsmul.le (Submodule.subset_span ⟨γ, rfl⟩)) (UhB.ofGeneric_K ht _)
  rintro _ ⟨i, rfl | rfl⟩
  · refine ⟨_, ⟨i, Or.inl rfl⟩, ?_⟩
    rw [map_pow, UhB.ofGeneric_K, map_pow, UhB.rootK_lattice_single, zpow_one]
  · refine ⟨_, ⟨i, Or.inr rfl⟩, ?_⟩
    rw [map_pow, UhB.ofGeneric_K, map_pow, UhB.rootK_lattice_single, zpow_neg_one]

/-- **The positive part `V_ℤ⁺`** is spanned by the elements `(q; q)_n E^(n)` of any longest reduced
word. -/
theorem positivePart_eq_span (hw : C.IsLongestWord w) :
    Subalgebra.toSubmodule (positivePart k C t hC ht) = Submodule.span (UhB.integerRing k t)
      (Set.range fun n => pochhammer k C t w n • UhB.posDividedMonomial k C t w n) := by
  have h0 : UhB.negDividedMonomial k C t w 0 = 1 := prod_dividedPower_zero _ _
  have h0' : Uq.negDividedMonomial (FractionRing k⟦X⟧) (UhB.qFrac k t) C w 0 = 1 :=
    prod_dividedPower_zero _ _
  refine (form_inf_eq_span hC ht hw (fun _ => 0) id (fun _ => 0) (fun n => ?_) fun x hx => ?_).trans
    ?_
  · rw [h0, UhB.rootK_lattice_zero, Units.val_one, one_mul, one_mul]
    exact posDividedMonomial_mem hC ht hw n
  · obtain ⟨y, hy, hyx⟩ := UhB.exists_ofUq_eq hC ht (T := Set.range (Uq.E _ _ _)) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, UhB.ofUq_E ht i⟩) hx
    refine ⟨y, ?_, hyx⟩
    simp only [h0', Uq.K_zero, one_mul]
    exact (PartBases.linearIndependent_span_dividedMonomial (k := FractionRing k⟦X⟧) hC
      (UhB.qFrac_pow_ne_one k t ht) hw).1.2.ge hy
  · simp only [h0, pochhammer_zero, UhB.rootK_lattice_zero, Units.val_one, one_mul, id_eq]

/-- **The even negative part `V_ℤ^{ev,-}`** is spanned by the elements `(q; q)_m F^(m) K_m` of any
longest reduced word, where `K_m = K_γ` for the weight `-γ` of `F^(m)`. -/
theorem evenNegativePart_eq_span (hw : C.IsLongestWord w) :
    Subalgebra.toSubmodule (evenNegativePart k C t hC ht) = Submodule.span (UhB.integerRing k t)
      (Set.range fun m => pochhammer k C t w m • (UhB.negDividedMonomial k C t w m *
        (UhB.rootK k C t (∑ r, m r • C.wordRoot w r) : UhB k C t))) := by
  have h0 : UhB.posDividedMonomial k C t w 0 = 1 := prod_dividedPower_zero _ _
  have h0' : Uq.posDividedMonomial (FractionRing k⟦X⟧) (UhB.qFrac k t) C w 0 = 1 :=
    prod_dividedPower_zero _ _
  refine (form_inf_eq_span hC ht hw id (fun _ => 0) (fun m => ∑ r, m r • C.wordRoot w r)
    (fun m => ?_) fun x hx => ?_).trans ?_
  · rw [h0, mul_one]
    exact negDividedMonomial_mul_rootK_mem hC ht hw m
  · obtain ⟨y, hy, hyx⟩ := UhB.exists_ofUq_eq hC ht
      (T := Set.range fun i => Uq.F _ _ _ i * Uq.K _ _ _ (Finsupp.single i 1)) (by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, by rw [map_mul, UhB.ofUq_F, UhB.ofUq_K_single, map_mul]⟩) hx
    refine ⟨y, ?_, hyx⟩
    simp only [h0', mul_one]
    exact (PartBases.span_negDividedMonomial_mul_K (k := FractionRing k⟦X⟧) hC
      (UhB.qFrac_pow_ne_one k t ht) hw).ge hy
  · simp only [h0, pochhammer_zero, mul_one, id_eq]

/-- **The even Cartan part `V_ℤ^{ev,0}`**: the elements of `V_ℤ` in the part `U_q^{ev,0}` of the
quantum group are spanned by the elements `K_{2 γ}`. -/
theorem form_inf_rationalEvenCartan :
    Subalgebra.toSubmodule (form k C t hC ht ⊓ UhB.rationalEvenCartan k C t) =
      Submodule.span (UhB.integerRing k t)
        (Set.range fun γ : I →₀ ℤ => (UhB.rootK k C t (2 • γ) : UhB k C t)) := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have h0 : UhB.negDividedMonomial k C t w 0 = 1 := prod_dividedPower_zero _ _
  have h0' : Uq.negDividedMonomial (FractionRing k⟦X⟧) (UhB.qFrac k t) C w 0 = 1 :=
    prod_dividedPower_zero _ _
  have h1 : UhB.posDividedMonomial k C t w 0 = 1 := prod_dividedPower_zero _ _
  have h1' : Uq.posDividedMonomial (FractionRing k⟦X⟧) (UhB.qFrac k t) C w 0 = 1 :=
    prod_dividedPower_zero _ _
  refine (form_inf_eq_span hC ht hw (fun _ => 0) (fun _ => 0) (fun γ : I →₀ ℤ => 2 • γ)
    (fun γ => ?_) fun x hx => ?_).trans ?_
  · rw [h0, h1, mul_one, one_mul]
    exact rootK_two_nsmul_mem hC ht γ
  · obtain ⟨y, hy, hyx⟩ := UhB.exists_ofUq_eq hC ht
      (T := PartBases.cartanSquares (FractionRing k⟦X⟧) (UhB.qFrac k t) C) (by
        rintro _ ⟨i, rfl | rfl⟩
        · exact ⟨_, ⟨i, Or.inl rfl⟩, by rw [map_pow, UhB.ofUq_K_single, map_pow]⟩
        · exact ⟨_, ⟨i, Or.inr rfl⟩, by rw [map_pow, UhB.ofUq_K_single_neg, map_pow]⟩) hx
    refine ⟨y, ?_, hyx⟩
    simp only [h0', h1', mul_one, one_mul]
    exact PartBases.span_K_two_nsmul.ge hy
  · simp only [h0, h1, pochhammer_zero, mul_one, one_mul, one_smul]

omit [Fintype I] [DecidableEq I] in
/-- The parts `U_q^{ev,-}`, `U_q^{ev,0}` and `U_q⁺` of the quantum group lie in its even part. -/
theorem le_rationalEven : UhB.rationalEvenNegative k C t ≤ UhB.rationalEven k C t ∧
    UhB.rationalEvenCartan k C t ≤ UhB.rationalEven k C t ∧
    UhB.rationalPositive k C t ≤ UhB.rationalEven k C t := by
  have h {S S' : Set (UhB k C t)} (h : S ⊆ S') :
      UhB.rationalSubalgebra k C t S ≤ UhB.rationalSubalgebra k C t S' :=
    fun _ ⟨r, hr, hx⟩ => ⟨r, hr, Algebra.adjoin_mono h hx⟩
  exact ⟨h fun _ hx => Or.inr hx, h fun _ hx => Or.inl (Or.inl hx),
    h fun _ hx => Or.inl (Or.inr hx)⟩

/-- **The even part `V_ℤ^ev`** is spanned by the elements
`(q; q)_m (q; q)_n F^(m) K_m K_{2 γ} E^(n)` of any longest reduced word. -/
theorem evenForm_eq_span (hw : C.IsLongestWord w) :
    Subalgebra.toSubmodule (evenForm k C t hC ht) = Submodule.span (UhB.integerRing k t)
      (Set.range fun p : (Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℤ) =>
        (pochhammer k C t w p.1 * pochhammer k C t w p.2.1) • (UhB.negDividedMonomial k C t w p.1 *
          (UhB.rootK k C t (∑ r, p.1 r • C.wordRoot w r + 2 • p.2.2) : UhB k C t) *
            UhB.posDividedMonomial k C t w p.2.1)) := by
  obtain ⟨h1, h2, h3⟩ := le_rationalEven (k := k) (C := C) (t := t)
  refine (form_inf_eq_span hC ht hw
    (fun p : (Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℤ) => p.1) (fun p => p.2.1)
    (fun p => ∑ r, p.1 r • C.wordRoot w r + 2 • p.2.2) (fun p => ?_) fun x hx => ?_ :)
  · rw [UhB.rootK_lattice_add, Units.val_mul, ← mul_assoc]
    exact mul_mem (mul_mem (h1 (negDividedMonomial_mul_rootK_mem hC ht hw p.1))
      (h2 (rootK_two_nsmul_mem hC ht p.2.2))) (h3 (posDividedMonomial_mem hC ht hw p.2.1))
  · have := algebraRat.charZero (FractionRing k⟦X⟧)
    obtain ⟨y, hy, hyx⟩ := UhB.exists_ofUq_eq hC ht
      (T := Set.range (Uq.E (FractionRing k⟦X⟧) (UhB.qFrac k t) (RootDatum.rootLattice C)) ∪
        Set.range (fun i => Uq.F _ _ (RootDatum.rootLattice C) i *
          Uq.K _ _ _ ((RootDatum.rootLattice C).root i)) ∪
        Set.range fun μ => Uq.K _ _ (RootDatum.rootLattice C) μ ^ 2) (by
        rintro _ ((⟨i, rfl | rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
        · exact ⟨_, Or.inr ⟨Finsupp.single i 1, rfl⟩, by
            rw [map_pow, UhB.ofUq_K_single, map_pow]⟩
        · exact ⟨_, Or.inr ⟨Finsupp.single i (-1), rfl⟩, by
            rw [map_pow, UhB.ofUq_K_single_neg, map_pow]⟩
        · exact ⟨_, Or.inl (Or.inl ⟨i, rfl⟩), UhB.ofUq_E ht i⟩
        · refine ⟨_, Or.inl (Or.inr ⟨i, rfl⟩), ?_⟩
          rw [map_mul, UhB.ofUq_F, map_mul]
          exact congrArg _ (UhB.ofUq_K_single ht i)) hx
    exact ⟨y, PartBases.mem_span_of_mem_evenPart two_ne_zero hC (UhB.qFrac_pow_ne_one k t ht) hw
      hy, hyx⟩

/-- **The triangular decomposition of the even part `V_ℤ^ev`**: it is the product of the even
negative part, the module spanned by the `K_{2 γ}`, and the positive part. -/
theorem evenForm_eq_mul : Subalgebra.toSubmodule (evenForm k C t hC ht) =
    Subalgebra.toSubmodule (evenNegativePart k C t hC ht) *
        Submodule.span (UhB.integerRing k t)
          (Set.range fun γ : I →₀ ℤ => (UhB.rootK k C t (2 • γ) : UhB k C t)) *
      Subalgebra.toSubmodule (positivePart k C t hC ht) := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨h1, h2, h3⟩ := le_rationalEven (k := k) (C := C) (t := t)
  refine le_antisymm ((evenForm_eq_span hC ht hw).trans_le (Submodule.span_le.2 ?_)) ?_
  · rintro _ ⟨p, rfl⟩
    have h4 := Submodule.mul_mem_mul (Submodule.mul_mem_mul
      ((evenNegativePart_eq_span hC ht hw).ge (Submodule.subset_span ⟨p.1, rfl⟩))
      (Submodule.subset_span (R := UhB.integerRing k t) (Set.mem_range_self
        (f := fun γ : I →₀ ℤ => (UhB.rootK k C t (2 • γ) : UhB k C t)) p.2.2)))
      ((positivePart_eq_span hC ht hw).ge (Submodule.subset_span ⟨p.2.1, rfl⟩))
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at h4
    rw [mul_comm (pochhammer k C t w p.2.1)] at h4
    simpa only [UhB.rootK_lattice_add, Units.val_mul, ← mul_assoc, SetLike.mem_coe] using h4
  · have h4 : Submodule.span (UhB.integerRing k t)
          (Set.range fun γ : I →₀ ℤ => (UhB.rootK k C t (2 • γ) : UhB k C t)) ≤
        Subalgebra.toSubmodule (evenForm k C t hC ht) := Submodule.span_le.2 (by
      rintro _ ⟨γ, rfl⟩
      exact ⟨rootK_mem_form hC ht _, h2 (rootK_two_nsmul_mem hC ht γ)⟩)
    have h5 := (Subalgebra.isIdempotentElem_toSubmodule (evenForm k C t hC ht)).eq
    have h6 : Subalgebra.toSubmodule (evenNegativePart k C t hC ht) ≤
      Subalgebra.toSubmodule (evenForm k C t hC ht) := fun x hx => ⟨hx.1, h1 hx.2⟩
    have h7 : Subalgebra.toSubmodule (positivePart k C t hC ht) ≤
      Subalgebra.toSubmodule (evenForm k C t hC ht) := fun x hx => ⟨hx.1, h3 hx.2⟩
    exact (mul_le_mul' ((mul_le_mul' h6 h4).trans_eq h5) h7).trans_eq h5

/-- **The triangular decomposition of the form `V_ℤ`**: it is the product of the even negative part,
the module spanned by the `K_γ`, and the positive part. -/
theorem form_eq_mul : Subalgebra.toSubmodule (form k C t hC ht) =
    Subalgebra.toSubmodule (evenNegativePart k C t hC ht) *
        Submodule.span (UhB.integerRing k t)
          (Set.range fun γ : I →₀ ℤ => (UhB.rootK k C t γ : UhB k C t)) *
      Subalgebra.toSubmodule (positivePart k C t hC ht) := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  refine le_antisymm ((form_eq_span hC ht hw).trans_le (Submodule.span_le.2 ?_)) ?_
  · rintro _ ⟨p, rfl⟩
    have h4 := Submodule.mul_mem_mul (Submodule.mul_mem_mul
      ((evenNegativePart_eq_span hC ht hw).ge (Submodule.subset_span ⟨p.1, rfl⟩))
      (Submodule.subset_span (R := UhB.integerRing k t) (Set.mem_range_self
        (f := fun γ : I →₀ ℤ => (UhB.rootK k C t γ : UhB k C t))
          (p.2.1 - ∑ r, p.1 r • C.wordRoot w r))))
      ((positivePart_eq_span hC ht hw).ge (Submodule.subset_span ⟨p.2.2, rfl⟩))
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at h4
    rw [mul_comm (pochhammer k C t w p.2.2), mul_assoc (UhB.negDividedMonomial k C t w p.1),
      ← Units.val_mul, ← UhB.rootK_lattice_add, add_sub_cancel] at h4
    exact h4
  · have h4 : Submodule.span (UhB.integerRing k t)
          (Set.range fun γ : I →₀ ℤ => (UhB.rootK k C t γ : UhB k C t)) ≤
        Subalgebra.toSubmodule (form k C t hC ht) := Submodule.span_le.2 (by
      rintro _ ⟨γ, rfl⟩
      exact rootK_mem_form hC ht γ)
    have h5 := (Subalgebra.isIdempotentElem_toSubmodule (form k C t hC ht)).eq
    have h6 : Subalgebra.toSubmodule (evenNegativePart k C t hC ht) ≤
      Subalgebra.toSubmodule (form k C t hC ht) := fun x hx => hx.1
    have h7 : Subalgebra.toSubmodule (positivePart k C t hC ht) ≤
      Subalgebra.toSubmodule (form k C t hC ht) := fun x hx => hx.1
    exact (mul_le_mul' ((mul_le_mul' h6 h4).trans_eq h5) h7).trans_eq h5

include hC ht in
/-- **Linear independence.**  The products `F^(m) K_γ E^(n)` of a longest word are linearly
independent. -/
theorem linearIndependent_mul_rootK_mul (hw : C.IsLongestWord w) : LinearIndependent k⟦X⟧
    fun p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) =>
      UhB.negDividedMonomial k C t w p.1 * (UhB.rootK k C t p.2.1 : UhB k C t) *
        UhB.posDividedMonomial k C t w p.2.2 := by
  obtain ⟨B, hB⟩ := PartBases.exists_basis (k := FractionRing k⟦X⟧) hC
    (UhB.qFrac_pow_ne_one k t ht) hw
  refine linearIndependent_iff'.2 fun s g hg p hp => ?_
  have h : UhB.ofUq k C t ht (∑ p ∈ s, algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (g p) • B p) = 0 := by
    rw [map_sum, ← map_zero (Hadic.fracMk k (UhB k C t)), ← hg, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, ← Hadic.algebraMap_smul_fracMk, hB p.1 p.2.1 p.2.2, map_mul, map_mul,
      UhB.ofUq_negDividedMonomial, UhB.ofUq_K, UhB.ofUq_posDividedMonomial, map_mul, map_mul]
  exact IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧) ((linearIndependent_iff'.1
    B.linearIndependent s _ (UhB.ofUq_injective hC ht (h.trans (map_zero _).symm)) p hp).trans
      (map_zero _).symm)

include hC ht in
/-- If a nonzero multiple of a product `F^(m) K_γ E^(n)` of a longest word lies in the span of
multiples of such products, then it is one of these products. -/
theorem mem_range_of_smul_mem_span (hw : C.IsLongestWord w) {κ : Type*}
    (f : κ → (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) (d : κ → k⟦X⟧)
    {p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)} {c : k⟦X⟧} (hc : c ≠ 0)
    (h : c • (UhB.negDividedMonomial k C t w p.1 * (UhB.rootK k C t p.2.1 : UhB k C t) *
        UhB.posDividedMonomial k C t w p.2.2) ∈ Submodule.span (UhB.integerRing k t)
      (Set.range fun j => d j • (UhB.negDividedMonomial k C t w (f j).1 *
        (UhB.rootK k C t (f j).2.1 : UhB k C t) *
          UhB.posDividedMonomial k C t w (f j).2.2))) : p ∈ Set.range f := by
  by_contra hp
  refine hc ((linearIndependent_mul_rootK_mul hC ht hw).eq_zero_of_smul_mem_span p c
    (Submodule.span_le.2 ?_ (Submodule.span_subset_span (UhB.integerRing k t) k⟦X⟧ _ h)))
  rintro _ ⟨j, rfl⟩
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨f j, ⟨Set.mem_univ _, fun h => hp ⟨j, h⟩⟩, rfl⟩)

/-- **The coefficients of the PBW products.** Along a longest word a multiple `c F^(m) K_γ E^(n)`
lies in the form `V_ℤ` if and only if `c` is a multiple of `(q; q)_m (q; q)_n` by a Laurent
polynomial in `v`. -/
theorem smul_mem_form_iff (hw : C.IsLongestWord w) (m n : Fin w.length → ℕ) (γ : I →₀ ℤ)
    (c : k⟦X⟧) :
    c • (UhB.negDividedMonomial k C t w m * (UhB.rootK k C t γ : UhB k C t) *
        UhB.posDividedMonomial k C t w n) ∈ form k C t hC ht ↔
      ∃ a ∈ UhB.integerRing k t, c = a * (pochhammer k C t w m * pochhammer k C t w n) := by
  obtain ⟨B, hB⟩ := PartBases.exists_basis (k := FractionRing k⟦X⟧) hC
    (UhB.qFrac_pow_ne_one k t ht) hw
  have hb (p) : UhB.ofUq k C t ht (B p) = Hadic.fracMk k (UhB k C t)
      (UhB.negDividedMonomial k C t w p.1 * (UhB.rootK k C t p.2.1 : UhB k C t) *
        UhB.posDividedMonomial k C t w p.2.2) := by
    rw [hB p.1 p.2.1 p.2.2, map_mul, map_mul, UhB.ofUq_negDividedMonomial, UhB.ofUq_K,
      UhB.ofUq_posDividedMonomial, map_mul, map_mul]
  rw [← Subalgebra.mem_toSubmodule, form_eq_span hC ht hw]
  constructor
  · intro h
    have h1 := UhB.mem_span_image_of_mem_span hC ht B _ hb
      (fun p => pochhammer k C t w p.1 * pochhammer k C t w p.2.2)
      (fun p => mul_ne_zero (pochhammer_ne_zero ht _ _) (pochhammer_ne_zero ht _ _))
      {(m, γ, n)} h (y := algebraMap k⟦X⟧ (FractionRing k⟦X⟧) c • B (m, γ, n)) ?_ ?_
    · rw [Set.image_singleton, Submodule.mem_span_singleton] at h1
      obtain ⟨a, ha⟩ := h1
      refine ⟨a, a.2, (sub_eq_zero.1 (linearIndependent_iff'.1
        (linearIndependent_mul_rootK_mul hC ht hw) {(m, γ, n)}
        (fun _ => a * (pochhammer k C t w m * pochhammer k C t w n) - c) ?_ (m, γ, n)
        (Finset.mem_singleton_self _))).symm⟩
      rw [Finset.sum_singleton, sub_smul, sub_eq_zero, mul_smul]
      exact ha
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, rfl⟩)
    · rw [map_smul, hb, Hadic.algebraMap_smul_fracMk]
  · rintro ⟨a, ha, rfl⟩
    rw [mul_smul]
    exact Submodule.smul_mem _ (⟨a, ha⟩ : UhB.integerRing k t)
      (Submodule.subset_span ⟨(m, γ, n), rfl⟩)

end Published3.DeConciniProcesi

end
