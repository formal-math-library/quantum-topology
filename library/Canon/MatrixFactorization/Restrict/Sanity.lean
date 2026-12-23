import Canon.MatrixFactorization.Restrict
import Canon.MatrixFactorization.Operations
import Canon.MatrixFactorization.Cohomology
import Canon.MatrixFactorization.Koszul
import Canon.Lemmas.MatrixFactorization.Computations
import Canon.Lemmas.MatrixFactorization.Degree

/-!
# Tests for the restriction of a graded factorization to a subset of the variables

The restricted factorization has the same elements and the same differential, and the polynomials
in the smaller set of variables act through the renaming. Its basis consists of the monomials in
the remaining variables times the original basis elements: the power `x_iᵏ` of a remaining
variable times a basis element of degree `e` has degree `e + 2 k`. The rank is unchanged when no
variable remains and infinite as soon as one does; the example is the polynomial ring in one
variable as a graded vector space.
-/

namespace MatrixFactorization

section

open CategoryTheory

variable {ι κ : Type} {n : ℕ} {w : MvPolynomial κ ℚ}

/-- Property. The restricted factorization has the same differential. -/
theorem GradedFactorization.restrict_d_apply (f : κ → ι) (hf : Function.Injective f)
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) (x : M.carrier) :
    (M.restrict f hf).d x = M.d x :=
  rfl

/-- Property. On the restricted factorization a polynomial in the smaller set of variables acts
as the polynomial with its variables renamed acts on the original one. -/
theorem GradedFactorization.restrict_smul_d (f : κ → ι) (hf : Function.Injective f)
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) (p : MvPolynomial κ ℚ)
    (x : M.carrier) :
    p • (M.restrict f hf).d x = MvPolynomial.rename f p • M.d x :=
  rfl

/-- In the split form, a variable outside the image of `f` is a variable. -/
theorem splitVariables_X_of_not_mem (f : κ → ι) (hf : Function.Injective f) (i : ι)
    (hi : i ∉ Set.range f) :
    splitVariables f hf (MvPolynomial.X i) = MvPolynomial.X ⟨i, hi⟩ := by
  have hk : (complSumEquiv f hf).symm i = Sum.inl ⟨i, hi⟩ :=
    (complSumEquiv f hf).symm_apply_eq.mpr rfl
  simp [splitVariables, hk]

/-- Value. The basis element of the restricted factorization given by the power `x_iᵏ` of a
variable outside the image of `f` and a basis element `g` is `x_iᵏ` times `g`. -/
theorem GradedFactorization.restrict_basis_single (f : κ → ι) (hf : Function.Injective f)
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) (g : M.Gen) (i : ι)
    (hi : i ∉ Set.range f) (k : ℕ) :
    ((M.restrict f hf).basis (g, Finsupp.single ⟨i, hi⟩ k) : M.carrier)
      = (MvPolynomial.X i ^ k : MvPolynomial ι ℚ) • M.basis g := by
  have h1 : ((M.restrict f hf).basis (g, Finsupp.single ⟨i, hi⟩ k) : M.carrier)
      = (splitVariables f hf).symm (MvPolynomial.monomial (Finsupp.single ⟨i, hi⟩ k) 1)
        • M.basis g :=
    restrictBasis_apply hf M.basis g _
  have h2 : (splitVariables f hf).symm (MvPolynomial.monomial (Finsupp.single ⟨i, hi⟩ k) 1)
      = MvPolynomial.X i ^ k := by
    rw [AlgEquiv.symm_apply_eq, map_pow, splitVariables_X_of_not_mem f hf i hi,
      MvPolynomial.X_pow_eq_monomial]
  rw [h1, h2]

/-- Value. The basis element given by the power `x_iᵏ` of a variable outside the image of `f` and
a basis element `g` has the parity of `g` and the degree of `g` plus `2 k`. -/
theorem GradedFactorization.restrict_parity_deg_single (f : κ → ι) (hf : Function.Injective f)
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) (g : M.Gen) (i : ι)
    (hi : i ∉ Set.range f) (k : ℕ) :
    (M.restrict f hf).parity (g, Finsupp.single ⟨i, hi⟩ k) = M.parity g
      ∧ (M.restrict f hf).deg (g, Finsupp.single ⟨i, hi⟩ k) = M.deg g + 2 * k := by
  refine ⟨rfl, ?_⟩
  show M.deg g + 2 * ((Finsupp.degree (Finsupp.single (⟨i, hi⟩ : {i // i ∉ Set.range f}) k) : ℕ)
    : ℤ) = M.deg g + 2 * k
  rw [Finsupp.degree_single]

/-- Value. An original basis element, as a basis element of the restricted factorization, keeps
its parity and its degree. -/
theorem GradedFactorization.restrict_parity_deg_zero (f : κ → ι) (hf : Function.Injective f)
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) (g : M.Gen) :
    (M.restrict f hf).parity (g, 0) = M.parity g ∧ (M.restrict f hf).deg (g, 0) = M.deg g := by
  refine ⟨rfl, ?_⟩
  show M.deg g + 2 * ((Finsupp.degree (0 : {i // i ∉ Set.range f} →₀ ℕ) : ℕ) : ℤ) = M.deg g
  rw [map_zero, Nat.cast_zero, mul_zero, add_zero]

/-- Property. As soon as a variable lies outside the image of `f`, the restriction of a nonzero
factorization has infinite rank. -/
theorem GradedFactorization.infinite_gen_restrict (f : κ → ι) (hf : Function.Injective f)
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) (g : M.Gen) (i : ι)
    (hi : i ∉ Set.range f) : Infinite (M.restrict f hf).Gen := by
  refine Infinite.of_injective
    (fun k : ℕ => ((g, Finsupp.single ⟨i, hi⟩ k) : M.Gen × ({i // i ∉ Set.range f} →₀ ℕ))) ?_
  intro k l h
  have h2 := congrArg (fun x : M.Gen × ({i // i ∉ Set.range f} →₀ ℕ) => x.2 ⟨i, hi⟩) h
  simpa using h2

/-- Property. When every variable lies in the image of `f`, restriction does not change the
rank. -/
theorem GradedFactorization.nonempty_gen_restrict_equiv (f : κ → ι) (hf : Function.Injective f)
    (hs : Function.Surjective f) (M : GradedFactorization ι n (MvPolynomial.rename f w)) :
    Nonempty ((M.restrict f hf).Gen ≃ M.Gen) := by
  have he : IsEmpty {i // i ∉ Set.range f} := ⟨fun i => i.2 (hs i.1)⟩
  exact ⟨Equiv.prodUnique M.Gen ({i // i ∉ Set.range f} →₀ ℕ)⟩

/-- Value. For a factorization with zero differential, the cohomology of the restriction in a
given parity and degree has for dimension the number of pairs of a basis element and a monomial
in the remaining variables, of that parity and with degrees adding up to that degree, the
variables having degree `2`. -/
theorem finrank_cohomology_restrict_of_d_eq_zero (f : κ → ι) (hf : Function.Injective f)
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) (hd : M.d = 0) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((M.restrict f hf).cohomology ε j)
      = Nat.card {x : M.Gen × ({i // i ∉ Set.range f} →₀ ℕ) //
          M.parity x.1 = ε ∧ M.deg x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) = j} := by
  have h0 : (M.restrict f hf).dBar = 0 := by
    refine GradedFactorization.dBar_eq_zero _ fun g h => ?_
    have e : (M.restrict f hf).d ((M.restrict f hf).basis g) = 0 :=
      LinearMap.congr_fun hd _
    rw [e, map_zero, Finsupp.zero_apply, map_zero]
  rw [LinearEquiv.finrank_eq ((M.restrict f hf).cohomologyEquivOfDBarEqZero h0 ε j)]
  exact Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne

/-- Example. The polynomial ring in one variable `x`, as a factorization of `0` of rank one with
zero differential, restricted to no variables, is the graded rational vector space with basis the
powers of `x`, the power `xᵏ` in degree `2 k`: its cohomology in parity `0` is of dimension `1`
in the degrees `2 k` with `k` a natural number, and vanishes in the other degrees. -/
theorem finrank_cohomology_restrict_zeroDifferential (n : ℕ) :
    (∀ k : ℕ, Module.finrank ℚ ((((GradedFactorization.zeroDifferential Unit n Unit (fun _ => 0)
        (fun _ => 0)).ofEq
          (map_zero (MvPolynomial.rename (Empty.elim : Empty → Unit))).symm).restrict
            Empty.elim (fun a => a.elim)).cohomology 0 (2 * k)) = 1)
      ∧ ∀ j : ℤ, (∀ k : ℕ, j ≠ 2 * k) →
        Module.finrank ℚ ((((GradedFactorization.zeroDifferential Unit n Unit (fun _ => 0)
          (fun _ => 0)).ofEq
            (map_zero (MvPolynomial.rename (Empty.elim : Empty → Unit))).symm).restrict
              Empty.elim (fun a => a.elim)).cohomology 0 j) = 0 := by
  have key : ∀ j : ℤ, Module.finrank ℚ ((((GradedFactorization.zeroDifferential Unit n Unit
      (fun _ => 0) (fun _ => 0)).ofEq
        (map_zero (MvPolynomial.rename (Empty.elim : Empty → Unit))).symm).restrict
          Empty.elim (fun a => a.elim)).cohomology 0 j)
      = Nat.card {x : Unit × ({i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)} →₀ ℕ) //
          (0 : ZMod 2) = 0 ∧ (0 : ℤ) + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) = j} := fun j =>
    finrank_cohomology_restrict_of_d_eq_zero (w := (0 : MvPolynomial Empty ℚ)) Empty.elim
      (fun a => a.elim) _ rfl 0 j
  have hv : ∀ a : {i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)},
      a = ⟨(), fun ⟨e, _⟩ => e.elim⟩ := fun a => Subtype.ext rfl
  have hm : ∀ m : {i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)} →₀ ℕ,
      m = Finsupp.single ⟨(), fun ⟨e, _⟩ => e.elim⟩ (Finsupp.degree m) := by
    intro m
    have h1 : m = Finsupp.single ⟨(), fun ⟨e, _⟩ => e.elim⟩ (m ⟨(), fun ⟨e, _⟩ => e.elim⟩) := by
      refine Finsupp.ext fun a => ?_
      rw [hv a, Finsupp.single_eq_same]
    have h2 := congrArg Finsupp.degree h1
    rw [Finsupp.degree_single] at h2
    rw [h2]
    exact h1
  refine ⟨fun k => ?_, fun j hj => ?_⟩
  · rw [key, Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨⟨((), Finsupp.single ⟨(), fun ⟨e, _⟩ => e.elim⟩ k), rfl, ?_⟩⟩⟩
    · rintro ⟨⟨-, m⟩, -, h1⟩ ⟨⟨-, m'⟩, -, h2⟩
      have e1 : Finsupp.degree m = k := by
        simp only at h1
        omega
      have e2 : Finsupp.degree m' = k := by
        simp only at h2
        omega
      have e3 : m = m' := by
        rw [hm m, hm m', e1, e2]
      subst e3
      rfl
    · simp only
      rw [Finsupp.degree_single, zero_add]
  · rw [key]
    have he : IsEmpty {x : Unit × ({i : Unit // i ∉ Set.range (Empty.elim : Empty → Unit)} →₀ ℕ) //
        (0 : ZMod 2) = 0 ∧ (0 : ℤ) + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) = j} :=
      ⟨fun x => hj (Finsupp.degree x.1.2) (x.2.2.symm.trans (zero_add _))⟩
    exact Nat.card_of_isEmpty

/-- In the split form, a monomial in the variables outside the image of `f` is that monomial. -/
theorem splitVariables_monomial_mapDomain (f : κ → ι) (hf : Function.Injective f)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    splitVariables f hf (MvPolynomial.monomial (m.mapDomain Subtype.val) 1)
      = MvPolynomial.monomial m 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
    Finsupp.prod_mapDomain_index_inj Subtype.val_injective, Finsupp.prod, Finsupp.prod, map_prod]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, splitVariables_X_of_not_mem f hf i.1 i.2]

/-- Value. The basis element of the restricted factorization given by any monomial `m` in the
variables outside the image of `f` and a basis element `g` is the monomial times `g`; it has the
parity of `g`, and the degree of `g` plus twice the sum of the exponents of `m`. -/
theorem GradedFactorization.restrict_basis_monomial (f : κ → ι) (hf : Function.Injective f)
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) (g : M.Gen)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    ((M.restrict f hf).basis (g, m) : M.carrier)
        = (MvPolynomial.monomial (m.mapDomain Subtype.val) 1 : MvPolynomial ι ℚ) • M.basis g
      ∧ (M.restrict f hf).parity (g, m) = M.parity g
      ∧ (M.restrict f hf).deg (g, m) = M.deg g + 2 * ((∑ i ∈ m.support, m i : ℕ) : ℤ) := by
  refine ⟨?_, rfl, ?_⟩
  · have h1 : ((M.restrict f hf).basis (g, m) : M.carrier)
        = (splitVariables f hf).symm (MvPolynomial.monomial m 1) • M.basis g :=
      restrictBasis_apply hf M.basis g _
    rw [h1, ← splitVariables_monomial_mapDomain f hf m, AlgEquiv.symm_apply_apply]
  · show M.deg g + 2 * ((Finsupp.degree m : ℕ) : ℤ) = _
    rw [Finsupp.degree_apply]

/-- The polynomial `(n + 1) xⁿ` is homogeneous of degree `2 n`. -/
theorem hasDegree_C_mul_X_pow (n : ℕ) :
    HasDegree (MvPolynomial.C ((n : ℚ) + 1) * MvPolynomial.X () ^ n : MvPolynomial Unit ℚ)
      (2 * n) :=
  ((HasDegree.C (ι := Unit) ((n : ℚ) + 1)).mul ((HasDegree.X (ι := Unit) ()).pow n)).congr
    (by ring)

/-- Example. The factorization of a circle with one mark `x`: the factorization
`ℚ[x] → ℚ[x]{1 - n} → ℚ[x]` with maps `(n + 1) xⁿ` and `0`, of the zero potential, the potential
written as a polynomial in no variables. -/
noncomputable def markedCircle (n : ℕ) :
    GradedFactorization Unit n (MvPolynomial.rename (Empty.elim : Empty → Unit) 0) :=
  (koszul n (MvPolynomial.C ((n : ℚ) + 1) * MvPolynomial.X () ^ n) 0 (2 * n)
    (hasDegree_C_mul_X_pow n) (HasDegree.zero _)).ofEq (by simp)

/-- Example. The factorization of a circle with one mark has rank two over `ℚ[x]`; restricted to
no variables it has infinite rank over `ℚ`, but finite-dimensional cohomology: of dimension `1` in
odd parity in each of the degrees `1 - n, 3 - n, …, n - 1`, and zero otherwise. -/
theorem finrank_cohomology_restrict_markedCircle (n : ℕ) :
    Infinite ((markedCircle n).restrict Empty.elim (fun a => a.elim)).Gen
      ∧ ∀ (ε : ZMod 2) (j : ℤ),
        Module.finrank ℚ (((markedCircle n).restrict Empty.elim (fun a => a.elim)).cohomology ε j)
          = if ε = 1 ∧ ∃ i : ℕ, i < n ∧ j = 1 - n + 2 * i then 1 else 0 := by
  refine ⟨GradedFactorization.infinite_gen_restrict (w := 0) Empty.elim (fun a => a.elim)
    (markedCircle n) (0 : Fin 2) () (fun ⟨e, _⟩ => e.elim), fun ε j => ?_⟩
  have h0 : (markedCircle n).d ((markedCircle n).basis (0 : Fin 2))
      = (MvPolynomial.C ((n : ℚ) + 1) * MvPolynomial.X () ^ n : MvPolynomial Unit ℚ)
        • (markedCircle n).basis (1 : Fin 2) := by
    show Matrix.toLin' !![0, 0; MvPolynomial.C ((n : ℚ) + 1) * MvPolynomial.X () ^ n, 0]
        (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0)
      = (MvPolynomial.C ((n : ℚ) + 1) * MvPolynomial.X () ^ n : MvPolynomial Unit ℚ)
        • Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 1
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]
  have h1 : (markedCircle n).d ((markedCircle n).basis (1 : Fin 2)) = 0 := by
    show Matrix.toLin' !![0, 0; MvPolynomial.C ((n : ℚ) + 1) * MvPolynomial.X () ^ n, 0]
        (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 1) = 0
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hall : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  have hc : (n : ℚ) + 1 ≠ 0 := by positivity
  have h := GradedFactorization.finrank_cohomology_restrict_of_two (w := 0) (markedCircle n)
    (fun a => a.elim) (0 : Fin 2) (1 : Fin 2) hne hall ((n : ℚ) + 1) hc n h0 h1 ε j
  rw [h]
  have hp : (markedCircle n).parity (1 : Fin 2) = 1 := rfl
  have hd : (markedCircle n).deg (1 : Fin 2) = n + 1 - 2 * n := rfl
  rw [hp, hd]
  have e1 : ((1 : ZMod 2) = ε) = (ε = 1) := propext eq_comm
  have e2 : ∀ i : ℕ, (j = (n : ℤ) + 1 - 2 * n + 2 * i) = (j = 1 - n + 2 * i) := fun i => by
    congr 1
    ring
  simp only [e1, e2]

end

end MatrixFactorization
