import Canon.Lemmas.MatrixFactorization.RowExclusion
import Mathlib.RingTheory.AdjoinRoot

/-!
# Exclusion of a variable through a monic row

Let `x_{i₀}` be the only variable outside the image of `f : κ → ι`, and let
`b = x_{i₀}ᵈ + ∑_{j < d} cⱼ x_{i₀}ʲ` be monic in `x_{i₀}`, with coefficients `cⱼ` in the variables
`κ`.  The quotient of the polynomial ring in the variables `ι` by `b` is free over the polynomial
ring in the variables `κ`, with the basis `1, x_{i₀}, …, x_{i₀}ᵈ⁻¹`, and `x_{i₀}` acts on it by the
companion matrix of `b`.  So, by the exclusion of a variable through a row with a free quotient,
`M ⊗ {a, b}` regarded over the variables `κ` is homotopy equivalent to `M / b M`: the
factorization with `d` generators for each generator of `M`, whose differential has the matrix
of the differential of `M` with `x_{i₀}` replaced by the companion matrix.  This is the form of
Khovanov and Rozansky's exclusion of a variable (*Matrix factorizations and link homology*,
Proposition 9) used for wide edges and closed loops, where `b` has degree `2` or `n` in the
excluded variable.

The quotient is realised as `AdjoinRoot` of the polynomial `tᵈ + ∑ⱼ cⱼ tʲ` in one variable over
the polynomial ring in the variables `κ`, with its power basis.

## Main definitions and results

* `MatrixFactorization.monicOutside`: the polynomial `b`.
* `MatrixFactorization.companionRep`: the representation on the quotient by `b`, graded by
  `companionRep_deg`.
* `MatrixFactorization.companionDivision`: division with remainder by `b`, the datum that the
  exclusion of the variable `x_{i₀}` through a row with a free quotient takes;
  `companionDivision_one`, `companionDivision_mulMatrix`: the class of `1` and the matrix of a
  multiplication between two quotients.
-/

open CategoryTheory Matrix

namespace MatrixFactorization

variable {ι κ : Type}

section Companion

variable {d : ℕ} (c : Fin d → MvPolynomial κ ℚ)

/-- The monic polynomial `tᵈ + ∑ⱼ cⱼ tʲ` in one variable `t` over the polynomial ring in the
variables `κ`. -/
noncomputable def companionPolynomial : Polynomial (MvPolynomial κ ℚ) :=
  Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

/-- The polynomial `tᵈ + ∑ⱼ cⱼ tʲ` is monic. -/
theorem companionPolynomial_monic : (companionPolynomial c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c)

/-- The polynomial `tᵈ + ∑ⱼ cⱼ tʲ` has degree `d`. -/
theorem natDegree_companionPolynomial : (companionPolynomial c).natDegree = d := by
  have h := Polynomial.degree_sum_fin_lt c
  rw [companionPolynomial, add_comm]
  exact Polynomial.natDegree_add_eq_right_of_degree_lt
    (by rw [Polynomial.degree_X_pow]; exact h) |>.trans (Polynomial.natDegree_X_pow d)

/-- The basis `1, t, …, tᵈ⁻¹` of the quotient of the polynomials in `t` by the monic polynomial
`tᵈ + ∑ⱼ cⱼ tʲ`. -/
noncomputable def companionBasis :
    Module.Basis (Fin d) (MvPolynomial κ ℚ) (AdjoinRoot (companionPolynomial c)) :=
  (AdjoinRoot.powerBasis' (companionPolynomial_monic c)).basis.reindex
    (finCongr (natDegree_companionPolynomial c))

/-- The `j`-th element of the basis of the quotient is the class of `tʲ`. -/
theorem companionBasis_apply (j : Fin d) :
    companionBasis c j = AdjoinRoot.root (companionPolynomial c) ^ (j : ℕ) := by
  rw [companionBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- The value of the polynomial `tᵈ + ∑ⱼ cⱼ tʲ` at an element of a ring. -/
theorem eval₂_companionPolynomial {S : Type} [CommRing S] (φ : MvPolynomial κ ℚ →+* S) (x : S) :
    (companionPolynomial c).eval₂ φ x = x ^ d + ∑ j : Fin d, φ (c j) * x ^ (j : ℕ) := by
  rw [companionPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]

/-- In the quotient, `tᵈ = -∑ⱼ cⱼ tʲ`. -/
theorem root_companionPolynomial_pow :
    AdjoinRoot.root (companionPolynomial c) ^ d = -∑ j : Fin d, c j • companionBasis c j := by
  have h := AdjoinRoot.eval₂_root (companionPolynomial c)
  rw [eval₂_companionPolynomial] at h
  rw [eq_neg_iff_add_eq_zero, ← h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [companionBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- The matrix of the multiplication by `t` on the quotient by `tᵈ + ∑ⱼ cⱼ tʲ`, in the basis
`1, t, …, tᵈ⁻¹`, is the companion matrix. -/
theorem leftMulMatrix_companionBasis_root (r s : Fin d) :
    Algebra.leftMulMatrix (companionBasis c) (AdjoinRoot.root (companionPolynomial c)) r s
      = if (s : ℕ) + 1 < d then (if (r : ℕ) = s + 1 then 1 else 0) else -c r := by
  classical
  rw [Algebra.leftMulMatrix_eq_repr_mul, companionBasis_apply, ← pow_succ']
  split_ifs with h1 h2
  · rw [← companionBasis_apply c ⟨(s : ℕ) + 1, h1⟩, Module.Basis.repr_self, Finsupp.single_apply,
      if_pos (Fin.ext h2.symm)]
  · rw [← companionBasis_apply c ⟨(s : ℕ) + 1, h1⟩, Module.Basis.repr_self, Finsupp.single_apply,
      if_neg fun e => h2 (congrArg Fin.val e).symm]
  · have hs : (s : ℕ) + 1 = d := by omega
    rw [hs, root_companionPolynomial_pow, map_neg, Finsupp.neg_apply, Module.Basis.repr_sum_self]

/-- The homomorphism from the polynomial ring in the variables `ι` to the quotient of the
polynomials in `t` over the polynomial ring in the variables `κ` by `tᵈ + ∑ⱼ cⱼ tʲ`: the variable
`x_{f j}` goes to `x_j`, and every variable outside the image of `f` goes to `t`. -/
noncomputable def companionQuotientMap (f : κ → ι) {d : ℕ} (c : Fin d → MvPolynomial κ ℚ) :
    MvPolynomial ι ℚ →ₐ[ℚ] AdjoinRoot (companionPolynomial c) :=
  open Classical in
  MvPolynomial.aeval fun i => if h : i ∈ Set.range f
    then AdjoinRoot.of (companionPolynomial c) (MvPolynomial.X h.choose)
    else AdjoinRoot.root (companionPolynomial c)

variable {f : κ → ι}

/-- The variable `x_{f j}` goes to the class of `x_j`. -/
theorem companionQuotientMap_X_apply (hf : Function.Injective f) (j : κ) :
    companionQuotientMap f c (MvPolynomial.X (f j))
      = AdjoinRoot.of (companionPolynomial c) (MvPolynomial.X j) := by
  classical
  have h : f j ∈ Set.range f := ⟨j, rfl⟩
  rw [companionQuotientMap, MvPolynomial.aeval_X, dif_pos h, hf h.choose_spec]

/-- A variable outside the image of `f` goes to the class of `t`. -/
theorem companionQuotientMap_X_of_notMem {i : ι} (hi : i ∉ Set.range f) :
    companionQuotientMap f c (MvPolynomial.X i) = AdjoinRoot.root (companionPolynomial c) := by
  classical
  rw [companionQuotientMap, MvPolynomial.aeval_X, dif_neg hi]

/-- A polynomial in the variables `κ`, renamed along `f`, goes to its class. -/
theorem companionQuotientMap_rename (hf : Function.Injective f) (s : MvPolynomial κ ℚ) :
    companionQuotientMap f c (MvPolynomial.rename f s)
      = AdjoinRoot.of (companionPolynomial c) s := by
  have h : (companionQuotientMap f c).comp (MvPolynomial.rename f)
      = IsScalarTower.toAlgHom ℚ (MvPolynomial κ ℚ) (AdjoinRoot (companionPolynomial c)) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, companionQuotientMap_X_apply c hf,
      IsScalarTower.coe_toAlgHom', AdjoinRoot.algebraMap_eq]
  have h1 := AlgHom.congr_fun h s
  rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AdjoinRoot.algebraMap_eq] at h1
  exact h1

/-- The polynomial `x_{i₀}ᵈ + ∑ⱼ cⱼ x_{i₀}ʲ` in the variables `ι`, monic in the variable
`x_{i₀}`, with coefficients `cⱼ` in the variables `κ` renamed along `f`. -/
noncomputable def monicOutside (f : κ → ι) (i₀ : ι) {d : ℕ} (c : Fin d → MvPolynomial κ ℚ) :
    MvPolynomial ι ℚ :=
  MvPolynomial.X i₀ ^ d + ∑ j : Fin d, MvPolynomial.rename f (c j) * MvPolynomial.X i₀ ^ (j : ℕ)

/-- The polynomial `x_{i₀}ᵈ + ∑ⱼ cⱼ x_{i₀}ʲ` goes to zero in the quotient. -/
theorem companionQuotientMap_monicOutside (hf : Function.Injective f) {i₀ : ι}
    (hi₀ : i₀ ∉ Set.range f) : companionQuotientMap f c (monicOutside f i₀ c) = 0 := by
  rw [monicOutside, map_add, map_pow, companionQuotientMap_X_of_notMem c hi₀, map_sum,
    ← AdjoinRoot.eval₂_root (companionPolynomial c), eval₂_companionPolynomial]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, companionQuotientMap_X_of_notMem c hi₀, companionQuotientMap_rename c hf]

/-- The class in the quotient of a polynomial of degree less than `d` in the variable
`x_{i₀}`. -/
theorem companionQuotientMap_sum (hf : Function.Injective f) {i₀ : ι} (hi₀ : i₀ ∉ Set.range f)
    (u : Fin d → MvPolynomial κ ℚ) :
    companionQuotientMap f c
        (∑ j : Fin d, MvPolynomial.rename f (u j) * MvPolynomial.X i₀ ^ (j : ℕ))
      = ∑ j : Fin d, u j • companionBasis c j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, companionQuotientMap_X_of_notMem c hi₀, companionQuotientMap_rename c hf,
    companionBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- Every polynomial in the variables `ι` is a polynomial in `x_{i₀}` with coefficients in the
variables `κ`, when `x_{i₀}` is the only variable outside the image of `f`. -/
theorem exists_eval₂_rename_eq {i₀ : ι} (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀)
    (p : MvPolynomial ι ℚ) :
    ∃ P : Polynomial (MvPolynomial κ ℚ),
      P.eval₂ (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
        (MvPolynomial.X i₀) = p := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨Polynomial.C (MvPolynomial.C q), ?_⟩
    rw [Polynomial.eval₂_C]
    exact MvPolynomial.rename_C f q
  | add p p' hp hp' =>
    obtain ⟨P, rfl⟩ := hp
    obtain ⟨P', rfl⟩ := hp'
    exact ⟨P + P', Polynomial.eval₂_add _ _⟩
  | mul_X p i hp =>
    obtain ⟨P, rfl⟩ := hp
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      refine ⟨P * Polynomial.C (MvPolynomial.X j), ?_⟩
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      congr 1
      exact MvPolynomial.rename_X f j
    · obtain rfl := (hi₀ i).1 hi
      exact ⟨P * Polynomial.X, by rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]⟩

/-- The class in the quotient of a polynomial in `x_{i₀}` with coefficients in the variables
`κ` is its class as a polynomial in `t`. -/
theorem companionQuotientMap_eval₂ (hf : Function.Injective f) {i₀ : ι} (hi₀ : i₀ ∉ Set.range f)
    (P : Polynomial (MvPolynomial κ ℚ)) :
    companionQuotientMap f c
        (P.eval₂ (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
          (MvPolynomial.X i₀))
      = AdjoinRoot.mk (companionPolynomial c) P := by
  have h : ((companionQuotientMap f c : MvPolynomial ι ℚ →+* _).comp
        (Polynomial.eval₂RingHom
          (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
          (MvPolynomial.X i₀)))
      = AdjoinRoot.mk (companionPolynomial c) := by
    refine Polynomial.ringHom_ext (fun s => ?_) ?_
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AdjoinRoot.mk_C]
      exact companionQuotientMap_rename c hf s
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, AdjoinRoot.mk_X]
      exact companionQuotientMap_X_of_notMem c hi₀
  exact RingHom.congr_fun h P

/-- The polynomial `x_{i₀}ᵈ + ∑ⱼ cⱼ x_{i₀}ʲ` is the polynomial `tᵈ + ∑ⱼ cⱼ tʲ` at
`t = x_{i₀}`. -/
theorem eval₂_companionPolynomial_rename (i₀ : ι) :
    (companionPolynomial c).eval₂
        (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
        (MvPolynomial.X i₀)
      = monicOutside f i₀ c := by
  rw [eval₂_companionPolynomial]
  rfl

/-- The polynomial `x_{i₀}ᵈ + ∑ⱼ cⱼ x_{i₀}ʲ` is not zero. -/
theorem monicOutside_ne_zero (hf : Function.Injective f) {i₀ : ι} (hi₀ : i₀ ∉ Set.range f) :
    monicOutside f i₀ c ≠ 0 := by
  classical
  let Ψ : MvPolynomial ι ℚ →ₐ[ℚ] Polynomial (MvPolynomial κ ℚ) :=
    MvPolynomial.aeval fun i => if h : i ∈ Set.range f
      then Polynomial.C (MvPolynomial.X h.choose) else Polynomial.X
  have hΨ : ∀ s : MvPolynomial κ ℚ, Ψ (MvPolynomial.rename f s) = Polynomial.C s := by
    have h : Ψ.comp (MvPolynomial.rename f)
        = IsScalarTower.toAlgHom ℚ (MvPolynomial κ ℚ) (Polynomial (MvPolynomial κ ℚ)) := by
      refine MvPolynomial.algHom_ext fun j => ?_
      have hj : f j ∈ Set.range f := ⟨j, rfl⟩
      rw [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X, dif_pos hj,
        hf hj.choose_spec, IsScalarTower.coe_toAlgHom', Polynomial.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    intro s
    have h1 := AlgHom.congr_fun h s
    rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  have hX : Ψ (MvPolynomial.X i₀) = Polynomial.X := by
    rw [MvPolynomial.aeval_X, dif_neg hi₀]
  intro h0
  have h1 : Ψ (monicOutside f i₀ c) = companionPolynomial c := by
    rw [monicOutside, companionPolynomial, map_add, map_pow, hX, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hX, hΨ]
  rw [h0, map_zero] at h1
  exact (companionPolynomial_monic c).ne_zero h1.symm

/-- The action of the polynomial ring in the variables `ι` on the quotient by
`tᵈ + ∑ⱼ cⱼ tʲ` by matrices in the basis `1, t, …, tᵈ⁻¹`: the variable `x_{f j}` acts by the
scalar `x_j`, and every variable outside the image of `f` by the companion matrix. -/
noncomputable def companionAlgHom (f : κ → ι) {d : ℕ} (c : Fin d → MvPolynomial κ ℚ) :
    MvPolynomial ι ℚ →ₐ[ℚ] Matrix (Fin d) (Fin d) (MvPolynomial κ ℚ) :=
  ((Algebra.leftMulMatrix (companionBasis c)).restrictScalars ℚ).comp (companionQuotientMap f c)

/-- The matrix of a polynomial is the matrix of the multiplication by its class. -/
theorem companionAlgHom_apply (p : MvPolynomial ι ℚ) :
    companionAlgHom f c p
      = Algebra.leftMulMatrix (companionBasis c) (companionQuotientMap f c p) :=
  rfl

/-- A polynomial in the variables `κ` acts by a scalar matrix. -/
theorem companionAlgHom_rename (hf : Function.Injective f) (s : MvPolynomial κ ℚ) :
    companionAlgHom f c (MvPolynomial.rename f s)
      = s • (1 : Matrix (Fin d) (Fin d) (MvPolynomial κ ℚ)) := by
  rw [companionAlgHom_apply, companionQuotientMap_rename c hf, ← AdjoinRoot.algebraMap_eq,
    AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

/-- A variable outside the image of `f` acts by the companion matrix. -/
theorem companionAlgHom_X_of_notMem {i : ι} (hi : i ∉ Set.range f) (r s : Fin d) :
    companionAlgHom f c (MvPolynomial.X i) r s
      = if (s : ℕ) + 1 < d then (if (r : ℕ) = s + 1 then 1 else 0) else -c r := by
  rw [companionAlgHom_apply, companionQuotientMap_X_of_notMem c hi,
    leftMulMatrix_companionBasis_root]

/-- The polynomial `x_{i₀}ᵈ + ∑ⱼ cⱼ x_{i₀}ʲ` acts by zero. -/
theorem companionAlgHom_monicOutside (hf : Function.Injective f) {i₀ : ι}
    (hi₀ : i₀ ∉ Set.range f) : companionAlgHom f c (monicOutside f i₀ c) = 0 := by
  rw [companionAlgHom_apply, companionQuotientMap_monicOutside c hf hi₀, map_zero]

/-- The vector of the class of a polynomial: the coordinates of the class in the basis
`1, t, …, tᵈ⁻¹`. -/
theorem companionAlgHom_mulVec_repr_one (p : MvPolynomial ι ℚ) :
    companionAlgHom f c p *ᵥ ⇑((companionBasis c).repr 1)
      = ⇑((companionBasis c).repr (companionQuotientMap f c p)) := by
  rw [companionAlgHom_apply, Algebra.leftMulMatrix_mulVec_repr, mul_one]

/-- The coordinates of `1` in the basis `1, t, …, tᵈ⁻¹`. -/
theorem companionBasis_repr_one (j : Fin d) :
    (companionBasis c).repr 1 j = if (j : ℕ) = 0 then 1 else 0 := by
  classical
  have h1 : (1 : AdjoinRoot (companionPolynomial c)) = companionBasis c ⟨0, j.pos⟩ := by
    rw [companionBasis_apply, pow_zero]
  rw [h1, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hj : (j : ℕ) = 0
  · rw [if_pos hj, if_pos (Fin.ext hj.symm)]
  · rw [if_neg hj, if_neg fun e => hj (congrArg Fin.val e).symm]

section Rep

variable (hf : Function.Injective f) {i₀ : ι} (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀)

/-- The regular representation of the quotient of the polynomial ring in the variables `ι` by
`b = x_{i₀}ᵈ + ∑ⱼ cⱼ x_{i₀}ʲ`, a polynomial monic in the only variable `x_{i₀}` outside the image
of `f`, over the polynomial ring in the variables `κ`, in the basis `1, x_{i₀}, …, x_{i₀}ᵈ⁻¹`:
the variable `x_{f j}` acts by the scalar `x_j` and `x_{i₀}` by the companion matrix of `b`.  It
takes a potential `w₁` such that `w₁ + a b` is a polynomial `w` in the variables `κ` to `w`. -/
noncomputable def companionRep (hf : Function.Injective f) {i₀ : ι}
    (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀) {d : ℕ} (c : Fin d → MvPolynomial κ ℚ)
    (hc : ∀ j : Fin d, HasDegree (c j) (2 * ((d : ℤ) - ((j : ℕ) : ℤ))))
    {w₁ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ} {a : MvPolynomial ι ℚ}
    (h : w₁ + a * monicOutside f i₀ c = MvPolynomial.rename f w) : MatRep ι κ w₁ w where
  C := Fin d
  deg j := 2 * ((j : ℕ) : ℤ)
  toAlgHom := companionAlgHom f c
  graded i := by
    intro r s
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      rw [← MvPolynomial.rename_X, companionAlgHom_rename c hf, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      split_ifs with hrs
      · subst hrs
        rw [mul_one]
        exact (HasDegree.X j).congr (by ring)
      · rw [mul_zero]
        exact HasDegree.zero _
    · rw [companionAlgHom_X_of_notMem c hi]
      split_ifs with h1 h2
      · have hr : ((r : ℕ) : ℤ) = ((s : ℕ) : ℤ) + 1 := by exact_mod_cast h2
        exact HasDegree.one.congr (by show (0 : ℤ) = 2 + 2 * ((s : ℕ) : ℤ) - 2 * ((r : ℕ) : ℤ)
                                      rw [hr]; ring)
      · exact HasDegree.zero _
      · have hs : (d : ℤ) = ((s : ℕ) : ℤ) + 1 := by
          have : (s : ℕ) + 1 = d := by omega
          exact_mod_cast this.symm
        exact (hc r).neg.congr (by
          show 2 * ((d : ℤ) - ((r : ℕ) : ℤ)) = 2 + 2 * ((s : ℕ) : ℤ) - 2 * ((r : ℕ) : ℤ)
          rw [hs]; ring)
  map_potential := by
    have h1 := congrArg (companionAlgHom f c) h
    rw [map_add, map_mul, companionAlgHom_monicOutside c hf ((hi₀ i₀).2 rfl), mul_zero, add_zero,
      companionAlgHom_rename c hf] at h1
    exact h1

/-- The polynomial of degree less than `d` in `x_{i₀}` with given coefficients in the variables
`κ`, semilinear along the renaming. -/
noncomputable def companionLift (f : κ → ι) (i₀ : ι) (d : ℕ) :
    (Fin d → MvPolynomial κ ℚ) →ₛₗ[(MvPolynomial.rename f :
      MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom] MvPolynomial ι ℚ where
  toFun u := ∑ j : Fin d, MvPolynomial.rename f (u j) * MvPolynomial.X i₀ ^ (j : ℕ)
  map_add' u u' := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' s u := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
    rfl

/-- The polynomial with given coefficients. -/
theorem companionLift_apply (u : Fin d → MvPolynomial κ ℚ) (i₀ : ι) :
    companionLift f i₀ d u
      = ∑ j : Fin d, MvPolynomial.rename f (u j) * MvPolynomial.X i₀ ^ (j : ℕ) :=
  rfl

include hf in
/-- The vector of the class of the polynomial with given coefficients is the vector of the
coefficients. -/
theorem companionAlgHom_companionLift_mulVec {i₀ : ι} (hi₀ : i₀ ∉ Set.range f)
    (u : Fin d → MvPolynomial κ ℚ) :
    companionAlgHom f c (companionLift f i₀ d u) *ᵥ ⇑((companionBasis c).repr 1) = u := by
  rw [companionAlgHom_mulVec_repr_one, companionLift_apply,
    companionQuotientMap_sum c hf hi₀, Module.Basis.repr_sum_self]

include hf hi₀ in
/-- Division with remainder by `b = x_{i₀}ᵈ + ∑ⱼ cⱼ x_{i₀}ʲ`: every polynomial differs by a
multiple of `b` from the polynomial of degree less than `d` in `x_{i₀}` whose coefficients are
the coordinates of its class. -/
theorem monicOutside_dvd_sub_companionLift (p : MvPolynomial ι ℚ) :
    monicOutside f i₀ c ∣ p - companionLift f i₀ d
      (companionAlgHom f c p *ᵥ ⇑((companionBasis c).repr 1)) := by
  rw [companionAlgHom_mulVec_repr_one]
  obtain ⟨P, rfl⟩ := exists_eval₂_rename_eq hi₀ p
  rw [companionQuotientMap_eval₂ c hf ((hi₀ i₀).2 rfl)]
  set u := (companionBasis c).repr (AdjoinRoot.mk (companionPolynomial c) P) with hu
  -- the remainder as a polynomial in `t`
  set U : Polynomial (MvPolynomial κ ℚ) :=
    ∑ j : Fin d, Polynomial.C (u j) * Polynomial.X ^ (j : ℕ) with hU
  have hU1 : U.eval₂ (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
      (MvPolynomial.X i₀) = companionLift f i₀ d ⇑u := by
    rw [hU, Polynomial.eval₂_finsetSum, companionLift_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rfl
  have hU2 : AdjoinRoot.mk (companionPolynomial c) U
      = AdjoinRoot.mk (companionPolynomial c) P := by
    rw [hU, map_sum]
    conv_rhs => rw [← (companionBasis c).sum_repr (AdjoinRoot.mk (companionPolynomial c) P)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, companionBasis_apply,
      Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  have hdvd : companionPolynomial c ∣ P - U := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, hU2, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨Q.eval₂ (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
    (MvPolynomial.X i₀), ?_⟩
  rw [← hU1, ← Polynomial.eval₂_sub, hQ, Polynomial.eval₂_mul,
    eval₂_companionPolynomial_rename]

/-- The coordinates of `1` in the basis `1, t, …, tᵈ⁻¹` are homogeneous. -/
theorem hasDegree_companionBasis_repr_one (j : Fin d) :
    HasDegree ((companionBasis c).repr 1 j) (-(2 * ((j : ℕ) : ℤ))) := by
  rw [companionBasis_repr_one]
  split_ifs with hj
  · exact HasDegree.one.congr (by rw [hj]; simp)
  · exact HasDegree.zero _

/-- The polynomial with the coefficients of a unit vector is a power of `x_{i₀}`. -/
theorem companionLift_single (i₀ : ι) (j : Fin d) :
    companionLift f i₀ d (Pi.single j 1) = MvPolynomial.X i₀ ^ (j : ℕ) := by
  classical
  rw [companionLift_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, map_one, one_mul]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, map_zero, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Division with remainder by the monic polynomial `b = x_{i₀}ᵈ + ∑ⱼ cⱼ x_{i₀}ʲ`: the remainders
are the polynomials of degree less than `d` in `x_{i₀}`, and the class of `1` has the vector
`(1, 0, …, 0)`. -/
noncomputable def companionDivision (hf : Function.Injective f) {i₀ : ι}
    (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀) {d : ℕ} (c : Fin d → MvPolynomial κ ℚ)
    (hc : ∀ j : Fin d, HasDegree (c j) (2 * ((d : ℤ) - ((j : ℕ) : ℤ))))
    {w₁ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ} {a : MvPolynomial ι ℚ}
    (h : w₁ + a * monicOutside f i₀ c = MvPolynomial.rename f w) :
    (companionRep hf hi₀ c hc h).Division f (monicOutside f i₀ c) where
  one := ⇑((companionBasis c).repr 1)
  lift := companionLift f i₀ d
  map_rename := companionAlgHom_rename c hf
  map_self := companionAlgHom_monicOutside c hf ((hi₀ i₀).2 rfl)
  map_lift := companionAlgHom_companionLift_mulVec c hf ((hi₀ i₀).2 rfl)
  dvd_sub := monicOutside_dvd_sub_companionLift c hf hi₀
  ne_zero := monicOutside_ne_zero c hf ((hi₀ i₀).2 rfl)
  one_graded := hasDegree_companionBasis_repr_one c
  lift_graded := fun j : Fin d => by
    have e := companionLift_single (f := f) i₀ j
    have hdeg : HasDegree (companionLift f i₀ d (Pi.single j 1)) (2 * ((j : ℕ) : ℤ)) := by
      rw [e]
      exact ((HasDegree.X i₀).pow (j : ℕ)).congr (by ring)
    exact hdeg

end Rep

section Api

variable {n : ℕ} (hf : Function.Injective f) {i₀ : ι} (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀)
  (hc : ∀ j : Fin d, HasDegree (c j) (2 * ((d : ℤ) - ((j : ℕ) : ℤ))))
  {w₁ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ} {a : MvPolynomial ι ℚ}
  (h : w₁ + a * monicOutside f i₀ c = MvPolynomial.rename f w)

include hc in
/-- The degree of the `j`-th basis element `x_{i₀}ʲ` of the quotient is `2 j`. -/
theorem companionRep_deg (j : Fin d) :
    (companionRep hf hi₀ c hc h).deg j = 2 * ((j : ℕ) : ℤ) :=
  rfl

/-- The vector of the class of `1` in the quotient by `b` is `(1, 0, …, 0)`. -/
theorem companionDivision_one (j : Fin d) :
    (companionDivision hf hi₀ c hc h).one j = if (j : ℕ) = 0 then 1 else 0 :=
  companionBasis_repr_one c j

/-- The `j`-th column of the matrix of the multiplication by `u` from the quotient by `b` to
another quotient is the vector of the class of `u x_{i₀}ʲ`. -/
theorem companionDivision_mulMatrix {ρ' : MatRep ι κ w₁ w} {b' : MvPolynomial ι ℚ}
    (D' : ρ'.Division f b') (u : MvPolynomial ι ℚ) (c' : ρ'.C) (j : Fin d) :
    (companionDivision hf hi₀ c hc h).mulMatrix D' u c' j
      = (ρ'.toAlgHom (u * MvPolynomial.X i₀ ^ (j : ℕ)) *ᵥ D'.one) c' :=
  congrArg (fun p => (ρ'.toAlgHom (u * p) *ᵥ D'.one) c') (companionLift_single i₀ j)

end Api

end Companion

end MatrixFactorization
