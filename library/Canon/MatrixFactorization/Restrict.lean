import Canon.MatrixFactorization.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Restriction of a graded factorization to a subset of the variables

A graded factorization over `ℚ[x_i : i ∈ ι]` whose potential only involves the variables in the
image of an injection `f : κ → ι` is a graded factorization over `ℚ[x_k : k ∈ κ]`, of infinite
rank as soon as a variable lies outside the image: the monomials in the remaining variables,
times the elements of a homogeneous basis, form a homogeneous basis over the smaller ring.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι κ : Type}

/-- The weighted degree of a monomial, every variable of weight `2`, is twice its total degree. -/
theorem weight_two (d : ι →₀ ℕ) :
    Finsupp.weight (fun _ : ι => (2 : ℤ)) d = 2 * ((Finsupp.degree d : ℕ) : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- A polynomial is homogeneous of degree `k`, the variables having degree `2`, exactly when
twice the total degree of every monomial occurring in it is `k`. -/
theorem hasDegree_iff (p : MvPolynomial ι ℚ) (k : ℤ) :
    HasDegree p k ↔
      ∀ d, MvPolynomial.coeff d p ≠ 0 → 2 * ((Finsupp.degree d : ℕ) : ℤ) = k := by
  unfold HasDegree MvPolynomial.IsWeightedHomogeneous
  simp only [weight_two]

/-- The inclusion of the complement of the image of an injection `f : κ → ι`, together with `f`,
is a bijection from the disjoint union of that complement and of `κ` onto `ι`. -/
theorem bijective_sumElim_val (f : κ → ι) (hf : Function.Injective f) :
    Function.Bijective (Sum.elim (Subtype.val : {i // i ∉ Set.range f} → ι) f) := by
  constructor
  · rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) h
    · simp only [Sum.elim_inl] at h
      subst h
      rfl
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      exact absurd ⟨b, h.symm⟩ ha
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      exact absurd ⟨a, h⟩ hb
    · simp only [Sum.elim_inr] at h
      rw [hf h]
  · intro i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hi
      exact ⟨Sum.inr k, rfl⟩
    · exact ⟨Sum.inl ⟨i, hi⟩, rfl⟩

/-- A set of variables `ι` is the disjoint union of the complement of the image of an injection
`f : κ → ι` and of `κ`. -/
noncomputable def complSumEquiv (f : κ → ι) (hf : Function.Injective f) :
    {i // i ∉ Set.range f} ⊕ κ ≃ ι :=
  Equiv.ofBijective (Sum.elim Subtype.val f) (bijective_sumElim_val f hf)

/-- The polynomial ring in the variables `ι` as a polynomial ring, in the variables outside the
image of `f : κ → ι`, over the polynomial ring in the variables `κ`. -/
noncomputable def splitVariables (f : κ → ι) (hf : Function.Injective f) :
    MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial {i // i ∉ Set.range f} (MvPolynomial κ ℚ) :=
  (MvPolynomial.renameEquiv ℚ (complSumEquiv f hf).symm).trans (MvPolynomial.sumAlgEquiv ℚ _ κ)

/-- The coefficients of a polynomial in two sets of variables, regarded as a polynomial in the
first set with coefficients polynomials in the second. -/
theorem coeff_sumAlgEquiv (S₁ S₂ : Type) (p : MvPolynomial (S₁ ⊕ S₂) ℚ) (m : S₁ →₀ ℕ)
    (a : S₂ →₀ ℕ) :
    MvPolynomial.coeff a (MvPolynomial.coeff m (MvPolynomial.sumAlgEquiv ℚ S₁ S₂ p))
      = MvPolynomial.coeff (m.sumElim a) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    obtain ⟨⟨m', a'⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective d
    have key : m'.sumElim a' = m.sumElim a ↔ m' = m ∧ a' = a := by
      rw [← Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply (m', a'),
        ← Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply (m, a), EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq]
    simp only [MvPolynomial.sumAlgEquiv, MvPolynomial.monomial, MvPolynomial.coeff,
      Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply, AlgEquiv.trans_apply]
    simp only [AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.domCongr_single,
      Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim,
      AddMonoidAlgebra.curryAlgEquiv_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, key]
    by_cases h1 : m' = m
    · simp [h1, Finsupp.single_apply]
    · simp [h1]
  | add p q hp hq => simp [hp, hq]

/-- The coefficients of a polynomial in the split form: the coefficient of the monomial `a` in the
coefficient of the monomial `m` is the coefficient of the product of the two monomials. -/
theorem coeff_splitVariables (f : κ → ι) (hf : Function.Injective f) (p : MvPolynomial ι ℚ)
    (m : {i // i ∉ Set.range f} →₀ ℕ) (a : κ →₀ ℕ) :
    MvPolynomial.coeff a (MvPolynomial.coeff m (splitVariables f hf p))
      = MvPolynomial.coeff (m.mapDomain Subtype.val + a.mapDomain f) p := by
  rw [splitVariables, AlgEquiv.trans_apply, coeff_sumAlgEquiv]
  have h : m.sumElim a = Finsupp.mapDomain (complSumEquiv f hf).symm
      (m.mapDomain Subtype.val + a.mapDomain f) := by
    rw [Finsupp.sumElim_eq_add, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp]
    congr 2
    · funext t
      exact ((complSumEquiv f hf).symm_apply_apply (Sum.inl t)).symm
    · funext k
      exact ((complSumEquiv f hf).symm_apply_apply (Sum.inr k)).symm
  rw [h]
  exact MvPolynomial.coeff_rename_mapDomain _ (complSumEquiv f hf).symm.injective p _

/-- A polynomial in the variables `κ`, renamed along `f`, is constant in the variables outside
the image of `f`. -/
theorem splitVariables_rename (f : κ → ι) (hf : Function.Injective f) (p : MvPolynomial κ ℚ) :
    splitVariables f hf (MvPolynomial.rename f p) = MvPolynomial.C p := by
  have h : ((splitVariables f hf).toAlgHom.comp (MvPolynomial.rename f)).toRingHom
      = (MvPolynomial.C : MvPolynomial κ ℚ →+* MvPolynomial {i // i ∉ Set.range f} _) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun k => ?_)
    · simp [splitVariables]
    · have hk : (complSumEquiv f hf).symm (f k) = Sum.inr k :=
        (complSumEquiv f hf).symm_apply_eq.mpr rfl
      simp [splitVariables, hk]
  exact RingHom.congr_fun h p

/-- The coefficients of a homogeneous polynomial, with respect to the monomials in the variables
outside the image of `f`, are homogeneous. -/
theorem HasDegree.coeff_splitVariables (f : κ → ι) (hf : Function.Injective f)
    {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k) (m : {i // i ∉ Set.range f} →₀ ℕ) :
    HasDegree (MvPolynomial.coeff m (splitVariables f hf p))
      (k - 2 * ((Finsupp.degree m : ℕ) : ℤ)) := by
  rw [hasDegree_iff] at hp ⊢
  intro a ha
  rw [MatrixFactorization.coeff_splitVariables] at ha
  have := hp _ ha
  rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain] at this
  push_cast at this
  linarith

section coordinates

variable {N : Type} [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {G : Type}

/-- The coordinates of an element of a free module over the polynomial ring in the variables
`ι`, with respect to the monomials in the variables outside the image of `f` times the elements
of a basis: the coefficients of its coordinates in that basis. -/
noncomputable def splitCoordinates (f : κ → ι) (hf : Function.Injective f)
    (c : Module.Basis G (MvPolynomial ι ℚ) N) :
    N ≃+ (G × ({i // i ∉ Set.range f} →₀ ℕ) →₀ MvPolynomial κ ℚ) :=
  c.repr.toAddEquiv.trans ((Finsupp.mapRange.addEquiv
    ((splitVariables f hf).toAddEquiv.trans
      (MvPolynomial.basisMonomials _ (MvPolynomial κ ℚ)).repr.toAddEquiv)).trans
    Finsupp.curryAddEquiv.symm)

/-- The split coordinates are the coefficients of the coordinates in the original basis. -/
theorem splitCoordinates_apply (f : κ → ι) (hf : Function.Injective f)
    (c : Module.Basis G (MvPolynomial ι ℚ) N) (x : N) (g : G)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    splitCoordinates f hf c x (g, m)
      = MvPolynomial.coeff m (splitVariables f hf (c.repr x g)) :=
  rfl

/-- The element with a single split coordinate `1` is a monomial in the variables outside the
image of `f` times a basis element. -/
theorem splitCoordinates_symm_single (f : κ → ι) (hf : Function.Injective f)
    (c : Module.Basis G (MvPolynomial ι ℚ) N) (g : G) (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (splitCoordinates f hf c).symm (Finsupp.single (g, m) 1)
      = (splitVariables f hf).symm (MvPolynomial.monomial m 1) • c g := by
  rw [AddEquiv.symm_apply_eq]
  classical
  refine Finsupp.ext fun ⟨g', m'⟩ => ?_
  rw [splitCoordinates_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases hg : g = g'
  · subst hg
    simp [MvPolynomial.coeff_monomial]
  · simp [hg]

/-- The split coordinates of a multiple by a polynomial in the variables `κ`. -/
theorem splitCoordinates_smul (f : κ → ι) (hf : Function.Injective f)
    (c : Module.Basis G (MvPolynomial ι ℚ) N) (p : MvPolynomial κ ℚ) (x : N) :
    splitCoordinates f hf c (MvPolynomial.rename f p • x) = p • splitCoordinates f hf c x := by
  refine Finsupp.ext fun ⟨g, m⟩ => ?_
  rw [splitCoordinates_apply, Finsupp.smul_apply, splitCoordinates_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul, map_mul, splitVariables_rename, MvPolynomial.coeff_C_mul,
    smul_eq_mul]

end coordinates

/-- A module `N` over the polynomial ring in the variables `ι`, regarded as a module over the
polynomial ring in the variables `κ`, a polynomial acting after the renaming of its variables
along `f`. -/
def RestrictVariables (_f : κ → ι) (N : Type) : Type := N

section RestrictVariables

variable (f : κ → ι) {N N' : Type} [AddCommGroup N] [Module (MvPolynomial ι ℚ) N]
  [AddCommGroup N'] [Module (MvPolynomial ι ℚ) N'] {G G' : Type}

instance : AddCommGroup (RestrictVariables f N) := ‹AddCommGroup N›

noncomputable instance : Module (MvPolynomial κ ℚ) (RestrictVariables f N) :=
  Module.compHom N (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom

/-- A linear map over the polynomial ring in the variables `ι` as a linear map of the modules
restricted to the variables `κ`. -/
noncomputable def restrictLinearMap (h : N →ₗ[MvPolynomial ι ℚ] N') :
    RestrictVariables f N →ₗ[MvPolynomial κ ℚ] RestrictVariables f N' where
  toFun := h
  map_add' := h.map_add
  map_smul' p x := h.map_smul (MvPolynomial.rename f p) x

variable {f}

/-- The basis of the restricted module: the monomials in the variables outside the image of `f`
times the elements of a basis of the original module. -/
noncomputable def restrictBasis (hf : Function.Injective f)
    (c : Module.Basis G (MvPolynomial ι ℚ) N) :
    Module.Basis (G × ({i // i ∉ Set.range f} →₀ ℕ)) (MvPolynomial κ ℚ) (RestrictVariables f N) :=
  Module.Basis.ofRepr
    { toFun := splitCoordinates f hf c
      invFun := (splitCoordinates f hf c).symm
      left_inv := (splitCoordinates f hf c).left_inv
      right_inv := (splitCoordinates f hf c).right_inv
      map_add' := (splitCoordinates f hf c).map_add
      map_smul' := fun p x => splitCoordinates_smul f hf c p x }

/-- The coordinates in the restricted basis are the coefficients of the coordinates in the
original basis. -/
theorem restrictBasis_repr (hf : Function.Injective f) (c : Module.Basis G (MvPolynomial ι ℚ) N)
    (x : N) (g : G) (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (restrictBasis hf c).repr x (g, m)
      = MvPolynomial.coeff m (splitVariables f hf (c.repr x g)) :=
  rfl

/-- An element of the restricted basis is a monomial in the variables outside the image of `f`
times an element of the original basis. -/
theorem restrictBasis_apply (hf : Function.Injective f) (c : Module.Basis G (MvPolynomial ι ℚ) N)
    (g : G) (m : {i // i ∉ Set.range f} →₀ ℕ) :
    restrictBasis hf c (g, m) = (splitVariables f hf).symm (MvPolynomial.monomial m 1) • c g :=
  splitCoordinates_symm_single f hf c g m

/-- The matrix entries of a restricted linear map in the restricted bases: coefficients of the
matrix entries of the original map. -/
theorem restrictBasis_repr_restrictLinearMap (hf : Function.Injective f)
    (c₁ : Module.Basis G (MvPolynomial ι ℚ) N) (c₂ : Module.Basis G' (MvPolynomial ι ℚ) N')
    (h : N →ₗ[MvPolynomial ι ℚ] N') (g : G) (m : {i // i ∉ Set.range f} →₀ ℕ) (g' : G')
    (m' : {i // i ∉ Set.range f} →₀ ℕ) :
    (restrictBasis hf c₂).repr (restrictLinearMap f h (restrictBasis hf c₁ (g, m))) (g', m')
      = if m ≤ m' then MvPolynomial.coeff (m' - m) (splitVariables f hf (c₂.repr (h (c₁ g)) g'))
        else 0 := by
  have e : restrictLinearMap f h (restrictBasis hf c₁ (g, m))
      = (splitVariables f hf).symm (MvPolynomial.monomial m 1) • h (c₁ g) := by
    rw [restrictBasis_apply]
    exact h.map_smul _ _
  rw [e, restrictBasis_repr, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
    AlgEquiv.apply_symm_apply, MvPolynomial.coeff_monomial_mul', one_mul]

/-- The restriction of a graded map is graded, of the same parity shift and degree, when a
monomial of total degree `e` times a basis element is given the parity of the basis element and
its degree plus `2 e`. -/
theorem IsGradedMap.restrict (hf : Function.Injective f)
    {c₁ : Module.Basis G (MvPolynomial ι ℚ) N} {p₁ : G → ZMod 2} {d₁ : G → ℤ}
    {c₂ : Module.Basis G' (MvPolynomial ι ℚ) N'} {p₂ : G' → ZMod 2} {d₂ : G' → ℤ}
    {h : N →ₗ[MvPolynomial ι ℚ] N'} {ε : ZMod 2} {k : ℤ}
    (hh : IsGradedMap c₁ p₁ d₁ c₂ p₂ d₂ h ε k) :
    IsGradedMap (restrictBasis hf c₁) (fun x => p₁ x.1)
      (fun x => d₁ x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ))
      (restrictBasis hf c₂) (fun x => p₂ x.1)
      (fun x => d₂ x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)) (restrictLinearMap f h) ε k := by
  rintro ⟨g, m⟩ ⟨g', m'⟩
  rw [restrictBasis_repr_restrictLinearMap]
  refine ⟨fun hne => ?_, ?_⟩
  · rw [(hh g g').1 hne]
    simp
  · split_ifs with hm
    · have := (hh g g').2.coeff_splitVariables f hf (m' - m)
      have hdeg : (Finsupp.degree (m' - m) : ℕ) + Finsupp.degree m = Finsupp.degree m' := by
        rw [← map_add, tsub_add_cancel_of_le hm]
      convert this using 1
      simp only
      rw [← hdeg]
      push_cast
      ring
    · exact HasDegree.zero _

end RestrictVariables

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial κ ℚ}

/-- A graded factorization `M` over the polynomial ring in the variables `ι`, whose potential is a
polynomial `w` in the variables `κ` renamed along the injection `f : κ → ι`, regarded as a graded
factorization of `w` over the polynomial ring in the variables `κ`: the same module and the same
differential, a polynomial in the variables `κ` acting through the renaming. A homogeneous basis
consists of the monomials in the variables outside the image of `f` times the elements of the
basis of `M`; such a product has the parity of the basis element, and its degree plus twice the
total degree of the monomial. -/
noncomputable def restrict (f : κ → ι) (hf : Function.Injective f)
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) : GradedFactorization κ n w where
  carrier := RestrictVariables f M.carrier
  Gen := M.Gen × ({i // i ∉ Set.range f} →₀ ℕ)
  basis := restrictBasis hf M.basis
  parity x := M.parity x.1
  deg x := M.deg x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)
  d := restrictLinearMap f M.d
  d_graded := M.d_graded.restrict hf
  d_sq m := M.d_sq m

/-- The restriction of a homomorphism of graded factorizations to the variables `κ`. -/
noncomputable def restrictMap (f : κ → ι) (hf : Function.Injective f)
    {M N : GradedFactorization ι n (MvPolynomial.rename f w)} (φ : M ⟶ N) :
    M.restrict f hf ⟶ N.restrict f hf :=
  ⟨restrictLinearMap (N := M.carrier) (N' := N.carrier) f φ.1, φ.2.1.restrict hf,
    LinearMap.ext fun x => LinearMap.congr_fun φ.2.2 x⟩

/-- The restriction of a homomorphism is the same map of the underlying modules. -/
theorem restrictMap_apply (f : κ → ι) (hf : Function.Injective f)
    {M N : GradedFactorization ι n (MvPolynomial.rename f w)} (φ : M ⟶ N) (x : M.carrier) :
    (restrictMap f hf φ).1 x = φ.1 x :=
  rfl

/-- Restrictions of homotopic homomorphisms are homotopic. -/
theorem Homotopic.restrict (f : κ → ι) (hf : Function.Injective f)
    {M N : GradedFactorization ι n (MvPolynomial.rename f w)} {φ ψ : M ⟶ N}
    (h : Homotopic φ ψ) : Homotopic (restrictMap f hf φ) (restrictMap f hf ψ) := by
  obtain ⟨h, hh, e⟩ := h
  exact ⟨restrictLinearMap (N := M.carrier) (N' := N.carrier) f h, hh.restrict hf,
    LinearMap.ext fun x => LinearMap.congr_fun e x⟩

end GradedFactorization

/-- Restriction to the variables `κ` as a functor from the graded factorizations of the renamed
potential to the graded factorizations of `w`. -/
noncomputable def restrictFunctor (f : κ → ι) (hf : Function.Injective f) (n : ℕ)
    (w : MvPolynomial κ ℚ) :
    GradedFactorization ι n (MvPolynomial.rename f w) ⥤ GradedFactorization κ n w where
  obj M := M.restrict f hf
  map φ := GradedFactorization.restrictMap f hf φ
  map_id _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_comp φ ψ := Subtype.ext (LinearMap.ext fun x => by
    show ψ.1 (φ.1 x) = ψ.1 (φ.1 x)
    rfl)

instance (f : κ → ι) (hf : Function.Injective f) (n : ℕ) (w : MvPolynomial κ ℚ) :
    (restrictFunctor f hf n w).Additive where
  map_add {M N φ ψ} := Subtype.ext (LinearMap.ext fun x => by
    show φ.1 x + ψ.1 x = φ.1 x + ψ.1 x
    rfl)

/-- Restriction to the variables `κ` as a functor between the homotopy categories. -/
noncomputable def restrictHmfAll (f : κ → ι) (hf : Function.Injective f) (n : ℕ)
    (w : MvPolynomial κ ℚ) : hmfAll ι n (MvPolynomial.rename f w) ⥤ hmfAll κ n w :=
  CategoryTheory.Quotient.lift _ (restrictFunctor f hf n w ⋙ toHmfAll κ n w)
    (fun _ _ φ ψ h => (toHmfAll_map_eq_iff (GradedFactorization.restrictMap f hf φ)
      (GradedFactorization.restrictMap f hf ψ)).mpr (GradedFactorization.Homotopic.restrict f hf h))

end MatrixFactorization
