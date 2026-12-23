/-
The even Cartan part and the even negative part of Lusztig's form of the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.CartanAdjoin
import Canon.Lemmas.QuantumGroup.EvenPart.Factor

/-!
# Two even parts of Lusztig's integral form inside the `h`-adic quantum group

For a Cartan datum of finite type and a parameter `t` with nonzero constant coefficient, Lusztig's
integral form `U_ℤ` over the ring `ℤ[v, v⁻¹]` is a subalgebra of the `h`-adic quantum group.

* `mem_span_cartanQEv`: its elements that are Laurent polynomials in the `K_i²`, up to a nonzero
  power series, are spanned by the elements `Q^ev(n)`, which lie in it (`cartanQEv_mem_form`).
* `mem_adjoin_dividedPower_F_mul_K_pow`: its elements that are polynomials in the `F_i K_i`, up to a
  nonzero power series, are polynomials in the elements `F_i^(s) K_i ^ s`.

Both follow from the same statements for the quantum group over the field of fractions of `k⟦h⟧`,
because the comparison of the two quantum groups is injective in finite type.
-/

open PowerSeries TensorProduct AddMonoidAlgebra

namespace Published3.EvenPart

open _root_.QuantumGroup _root_.QuantumGroup.UhB
open Published.QuantumGroup (hadicLusztigGenerators)
open Published3.UhB (integerRing)

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- The integral powers of `v` lie in the ring `ℤ[v, v⁻¹]`. -/
theorem zpow_q_mem_integerRing (m : ℤ) :
    ((q k t ^ m : (k⟦X⟧)ˣ) : k⟦X⟧) ∈ integerRing k t := by
  have h1 : (q k t : k⟦X⟧) ∈ integerRing k t :=
    Subring.subset_closure (Set.mem_insert _ _)
  have h2 : (((q k t)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) ∈ integerRing k t :=
    Subring.subset_closure (Set.mem_insert_of_mem _ rfl)
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact pow_mem h1 n
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem h2 n

/-- The image of a power of `v` in the field of fractions. -/
theorem algebraMap_zpow_q (m : ℤ) :
    ((qFrac k t ^ m : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) ((q k t ^ m : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  have h := zpow_qFrac (k := k) (t := t) 1 m
  rwa [pow_one, pow_one] at h

/-- The integral powers of `v` in the field of fractions come from the ring `ℤ[v, v⁻¹]`. -/
theorem zpow_qFrac_mem_range (m : ℤ) :
    ((qFrac k t ^ m : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) ∈
      (algebraMap (integerRing k t) (FractionRing k⟦X⟧)).range :=
  ⟨⟨_, zpow_q_mem_integerRing m⟩, (algebraMap_zpow_q m).symm⟩

variable {ht : constantCoeff t ≠ 0}
  {y : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)} {x : UhB k C t}

/-- Every element of Lusztig's form of the `h`-adic quantum group corresponds to an element of
Lusztig's form of the quantum group over the field of fractions. -/
theorem exists_corresponds_of_mem_form
    (hx : x ∈ Algebra.adjoin (integerRing k t) (hadicLusztigGenerators k C t)) :
    ∃ y ∈ Uq.lusztigFormOver (integerRing k t) (qFrac k t) (RootDatum.rootLattice C),
      Corresponds ht y x := by
  refine exists_corresponds_of_mem_adjoin ?_ hx
  rintro _ (((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨i, rfl | rfl⟩) | ⟨m, rfl⟩)
  · exact ⟨_, Uq.dividedPower_E_mem_lusztigForm i n, (corresponds_E i).dividedPower _ n⟩
  · exact ⟨_, Uq.dividedPower_F_mem_lusztigForm i n, (corresponds_F i).dividedPower _ n⟩
  · exact ⟨_, Uq.K_mem_lusztigForm _, corresponds_K i⟩
  · exact ⟨_, Uq.K_mem_lusztigForm _, corresponds_K_inv i⟩
  · refine ⟨(⟨_, zpow_q_mem_integerRing m⟩ : integerRing k t) • 1,
      Subalgebra.smul_mem _ (one_mem _) _, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact corresponds_one.smul' _

/-- The elements `K_μ` correspond to elements of Lusztig's form. -/
theorem exists_corresponds_K (μ : I →₀ ℤ) :
    ∃ x ∈ Algebra.adjoin (integerRing k t) (hadicLusztigGenerators k C t),
      Corresponds ht (Uq.K _ _ (RootDatum.rootLattice C) μ) x := by
  have h1 (i : I) : (K k C t i : UhB k C t) ∈
      Algebra.adjoin (integerRing k t) (hadicLusztigGenerators k C t) :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, Or.inl rfl⟩))
  have h2 (i : I) : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ∈
      Algebra.adjoin (integerRing k t) (hadicLusztigGenerators k C t) :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, Or.inr rfl⟩))
  have h0 : ∃ x ∈ Algebra.adjoin (integerRing k t) (hadicLusztigGenerators k C t),
      Corresponds ht (Uq.K _ _ (RootDatum.rootLattice C) 0) x :=
    ⟨1, one_mem _, by rw [Uq.K_zero]; exact corresponds_one⟩
  induction μ using Finsupp.induction_linear with
  | zero => exact h0
  | add μ ν hμ hν =>
    obtain ⟨x, hx, e⟩ := hμ
    obtain ⟨x', hx', e'⟩ := hν
    exact ⟨x * x', mul_mem hx hx', by rw [← Uq.K_mul_K]; exact e.mul e'⟩
  | single i n =>
    induction n using Int.induction_on with
    | zero => rwa [Finsupp.single_zero]
    | succ n ih =>
      obtain ⟨x, hx, e⟩ := ih
      exact ⟨x * K k C t i, mul_mem hx (h1 i), by
        rw [Finsupp.single_add, ← Uq.K_mul_K]; exact e.mul (corresponds_K i)⟩
    | pred n ih =>
      obtain ⟨x, hx, e⟩ := ih
      exact ⟨x * ((K k C t i)⁻¹ : (UhB k C t)ˣ), mul_mem hx (h2 i), by
        rw [sub_eq_add_neg, Finsupp.single_add, ← Uq.K_mul_K]; exact e.mul (corresponds_K_inv i)⟩

/-- Every element of Lusztig's form of the quantum group over the field of fractions corresponds to
an element of Lusztig's form of the `h`-adic quantum group. -/
theorem exists_corresponds_of_mem_lusztigFormOver
    (hy : y ∈ Uq.lusztigFormOver (integerRing k t) (qFrac k t)
      (RootDatum.rootLattice C)) :
    ∃ x ∈ Algebra.adjoin (integerRing k t) (hadicLusztigGenerators k C t),
      Corresponds ht y x := by
  refine exists_corresponds_of_mem_adjoin' ?_ hy
  rintro _ ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩)
  · exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨i, n, rfl⟩))),
      (corresponds_E i).dividedPower _ n⟩
  · exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, n, rfl⟩))),
      (corresponds_F i).dividedPower _ n⟩
  · exact exists_corresponds_K μ

variable [Fintype I]

/-- For a Cartan datum of finite type, an element of the `h`-adic quantum group is determined by an
element that corresponds to it. -/
theorem Corresponds.right_unique (hC : C.IsFiniteType) {x' : UhB k C t} (h : Corresponds ht y x)
    (h' : Corresponds ht y x') : x = x' := by
  classical
  exact fracMk_injective hC ht (h.symm.trans h')

/-- For a Cartan datum of finite type, an element of the quantum group over the field of fractions
is determined by an element that corresponds to it. -/
theorem Corresponds.left_unique (hC : C.IsFiniteType)
    {y' : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)} (h : Corresponds ht y x)
    (h' : Corresponds ht y' x) : y = y' := by
  classical
  exact ofUq_injective hC ht (h.trans h'.symm)

/-- Let a nonzero multiple `r x` of an element of Lusztig's form lie in the algebra over `k⟦h⟧`
generated by a set whose elements correspond to elements of a subalgebra of the quantum group over
the field of fractions.  Then `x` corresponds to an element of Lusztig's form over the field of
fractions that lies in this subalgebra. -/
theorem exists_corresponds_of_smul_mem (hC : C.IsFiniteType) {S : Set (UhB k C t)}
    {T : Subalgebra (FractionRing k⟦X⟧)
      (Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))}
    (hS : ∀ g ∈ S, ∃ y ∈ T, Corresponds ht y g)
    (hx : x ∈ Algebra.adjoin (integerRing k t) (hadicLusztigGenerators k C t))
    {r : k⟦X⟧} (hr : r ≠ 0) (hrx : r • x ∈ Algebra.adjoin k⟦X⟧ S) :
    ∃ y ∈ Uq.lusztigFormOver (integerRing k t) (qFrac k t) (RootDatum.rootLattice C),
      y ∈ T ∧ Corresponds ht y x := by
  have := Uq.isScalarTower k⟦X⟧ (qFrac k t) (RootDatum.rootLattice C)
  obtain ⟨y, hy, e⟩ := exists_corresponds_of_mem_form (ht := ht) hx
  obtain ⟨z, hz, e'⟩ := exists_corresponds_of_mem_adjoin (ht := ht)
    (T := T.restrictScalars k⟦X⟧) hS hrx
  have h := e'.left_unique hC (e.smul r)
  have hr' : algebraMap k⟦X⟧ (FractionRing k⟦X⟧) r ≠ 0 := fun h0 =>
    hr (IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧) (h0.trans (map_zero _).symm))
  refine ⟨y, hy, ?_, e⟩
  have h1 := T.smul_mem (show z ∈ T from hz) (algebraMap k⟦X⟧ (FractionRing k⟦X⟧) r)⁻¹
  rwa [h, smul_smul, inv_mul_cancel₀ hr', one_smul] at h1

/-- **The even Cartan part of Lusztig's form.**  For a Cartan datum of finite type, let `x` be an
element of Lusztig's form such that a nonzero multiple of `x` is a Laurent polynomial in the `K_i²`
over `k⟦h⟧`.  Then `x` is a linear combination of the elements `Q^ev(n)` with coefficients in
`ℤ[v, v⁻¹]`. -/
theorem mem_span_cartanQEv (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    (hx : x ∈ Algebra.adjoin (integerRing k t) (hadicLusztigGenerators k C t))
    {r : k⟦X⟧} (hr : r ≠ 0) (hrx : r • x ∈ Algebra.adjoin k⟦X⟧ ({x | ∃ i : I,
      x = K k C t i ^ 2 ∨ x = ((K k C t i)⁻¹ : (UhB k C t)ˣ) ^ 2} : Set (UhB k C t))) :
    x ∈ Submodule.span (integerRing k t)
      (Set.range (LusztigForm.cartanQEv k C t)) := by
  have h2 (i : I) (n : ℤ) :
      Uq.K _ (qFrac k t) (RootDatum.rootLattice C) (Finsupp.single i n) ^ 2 =
        Uq.K _ _ _ (2 • Finsupp.single i n) := (Uq.K_nsmul _ _).symm
  obtain ⟨y, hy, hyT, e⟩ := exists_corresponds_of_smul_mem (ht := ht) hC
    (T := Uq.spanKSubalgebra _ (qFrac k t) (RootDatum.rootLattice C)
      (AddMonoidHom.mrange (nsmulAddMonoidHom 2))) (by
        rintro _ ⟨i, rfl | rfl⟩
        · refine ⟨_, ?_, (corresponds_K i).pow 2⟩
          rw [h2]
          exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩
        · refine ⟨_, ?_, (corresponds_K_inv i).pow 2⟩
          rw [h2]
          exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) hx hr hrx
  have h3 := mem_span_cartanHom_prod_evenBinom (qFrac_pow_ne_one k t ht)
    (by simpa using zpow_qFrac_mem_range (k := k) (t := t) 1)
    (by simpa using zpow_qFrac_mem_range (k := k) (t := t) (-1)) hy (by
      rw [← Subalgebra.mem_toSubmodule, Uq.spanKSubalgebra_toSubmodule, AddMonoidHom.coe_mrange,
        ← Set.range_comp] at hyT
      exact hyT)
  obtain ⟨x', hx', e'⟩ := exists_corresponds_of_mem_span (ht := ht)
    (T := Submodule.span (integerRing k t)
      (Set.range (LusztigForm.cartanQEv k C t))) (by
        rintro _ ⟨n, rfl⟩
        obtain ⟨m, h⟩ := exists_corresponds_cartanQEv (C := C) (ht := ht)
          (Finsupp.equivFunOnFinite.symm n)
        refine ⟨(⟨_, zpow_q_mem_integerRing (-m)⟩ : integerRing k t) •
          LusztigForm.cartanQEv k C t (Finsupp.equivFunOnFinite.symm n),
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), ?_⟩
        have h4 := h.smul (((q k t ^ (-m) : (k⟦X⟧)ˣ)) : k⟦X⟧)
        rw [← algebraMap_zpow_q, map_smul, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
          zpow_zero, Units.val_one, one_smul] at h4
        exact h4) h3
  rwa [e.right_unique hC e']

/-- For a Cartan datum of finite type, the elements `Q^ev(n)` lie in Lusztig's form. -/
theorem cartanQEv_mem_form (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (n : I →₀ ℕ) :
    LusztigForm.cartanQEv k C t n ∈
      Algebra.adjoin (integerRing k t) (hadicLusztigGenerators k C t) := by
  have := Uq.isScalarTower (integerRing k t) (qFrac k t) (RootDatum.rootLattice C)
  obtain ⟨m, h⟩ := exists_corresponds_cartanQEv (C := C) (ht := ht) n
  have h1 : Uq.cartanHom _ (qFrac k t) (RootDatum.rootLattice C)
      (((qFrac k t ^ m : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) •
        ∏ i, evenBinom (qFrac k t ^ C.d i) (var _ i 1) (var _ i (-1)) (n i)) ∈
      Uq.lusztigFormOver (integerRing k t) (qFrac k t)
        (RootDatum.rootLattice C) := by
    rw [map_smul]
    refine Uq.smul_mem_of_mem_range (A := integerRing k t) _
      (zpow_qFrac_mem_range (k := k) (t := t) m) ?_
    refine Subalgebra.prod_mem ((Uq.lusztigFormOver (integerRing k t) (qFrac k t)
      (RootDatum.rootLattice C)).comap ((Uq.cartanHom _ (qFrac k t)
        (RootDatum.rootLattice C)).restrictScalars (integerRing k t))) fun i _ => ?_
    rw [evenBinom]
    refine mul_mem (pow_mem ?_ _) ?_
    · rw [Subalgebra.mem_comap, AlgHom.restrictScalars_apply, Uq.cartanHom_single, one_smul]
      exact Uq.K_mem_lusztigForm _
    · have h2 := Uq.kBinom_mem_lusztigForm (qFrac k t) (RootDatum.rootLattice C)
        (integerRing k t)
        (by simpa using zpow_qFrac_mem_range (k := k) (t := t) 1)
        (by simpa using zpow_qFrac_mem_range (k := k) (t := t) (-1)) i
        (fun n hn => by
          rw [← pow_mul]
          exact qFrac_pow_ne_one k t ht _ (Nat.mul_ne_zero (C.d_pos i).ne' hn))
        (n i / 2 : ℕ) (n i)
      rw [show (RootDatum.rootLattice C).root i = Finsupp.single i (1 : ℤ) from rfl,
        ← Finsupp.single_neg] at h2
      rw [Subalgebra.mem_comap, AlgHom.restrictScalars_apply, map_kBinom,
        Uq.cartanHom_single, one_smul, Uq.cartanHom_single, one_smul]
      exact h2
  obtain ⟨x, hx, e⟩ := exists_corresponds_of_mem_lusztigFormOver (ht := ht) h1
  rwa [h.right_unique hC e]

/-- **The even negative part of Lusztig's form.**  For a Cartan datum of finite type, let `x` be an
element of Lusztig's form such that a nonzero multiple of `x` is a polynomial in the `F_i K_i` over
`k⟦h⟧`.  Then `x` is a polynomial in the elements `F_i^(s) K_i ^ s` with coefficients in
`ℤ[v, v⁻¹]`. -/
theorem mem_adjoin_dividedPower_F_mul_K_pow (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    (hx : x ∈ Algebra.adjoin (integerRing k t) (hadicLusztigGenerators k C t))
    {r : k⟦X⟧} (hr : r ≠ 0) (hrx : r • x ∈ Algebra.adjoin k⟦X⟧
      (Set.range fun i => F k C t i * (K k C t i : UhB k C t))) :
    x ∈ Algebra.adjoin (integerRing k t) (Set.range fun p : I × ℕ =>
      dividedPowerB (q k t ^ C.d p.1) (F k C t p.1) p.2 * (K k C t p.1 : UhB k C t) ^ p.2) := by
  obtain ⟨y, hy, hyT, e⟩ := exists_corresponds_of_smul_mem (ht := ht) hC
    (T := Algebra.adjoin _ (Set.range fun i => Uq.F _ (qFrac k t) (RootDatum.rootLattice C) i *
      Uq.K _ _ _ ((RootDatum.rootLattice C).root i))) (by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, Algebra.subset_adjoin (Set.mem_range_self i),
          (corresponds_F i).mul (corresponds_K i)⟩) hx hr hrx
  have h := mem_adjoin_dividedPower_F_mul_K
    (by simpa using zpow_qFrac_mem_range (k := k) (t := t) 1)
    (by simpa using zpow_qFrac_mem_range (k := k) (t := t) (-1)) (qFrac_pow_ne_one k t ht) hy hyT
  obtain ⟨x', hx', e'⟩ := exists_corresponds_of_mem_adjoin' (ht := ht)
    (T := Algebra.adjoin (integerRing k t) (Set.range fun p : I × ℕ =>
      dividedPowerB (q k t ^ C.d p.1) (F k C t p.1) p.2 * (K k C t p.1 : UhB k C t) ^ p.2)) (by
        rintro _ ⟨p, rfl⟩
        exact ⟨_, Algebra.subset_adjoin (Set.mem_range_self p),
          ((corresponds_F p.1).dividedPower _ p.2).mul ((corresponds_K p.1).pow p.2)⟩) h
  rwa [e.right_unique hC e']

end Published3.EvenPart
