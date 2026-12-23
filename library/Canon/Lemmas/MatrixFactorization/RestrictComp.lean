import Canon.Lemmas.MatrixFactorization.BasisIso
import Canon.Lemmas.MatrixFactorization.Rename
import Canon.Lemmas.MatrixFactorization.Substitution

/-!
# Restriction of the variables in stages, and after a bijective renaming

Two natural isomorphisms between functors on graded factorizations.

* Restriction along a composite `g ∘ f₀` of two injections of variable sets is the restriction
  along `g` followed by the restriction along `f₀`.  The isomorphism is the identity of the
  underlying modules; a monomial in the variables outside the image of `g ∘ f₀` is the product of
  a monomial in the variables outside the image of `g` and of a monomial in the images of the
  variables outside the image of `f₀`, which matches the two bases.
* Renaming the variables by a bijection `e` and restricting along `e ∘ f` is restricting along
  `f`.  The isomorphism is the passage to the coordinates after the renaming.

## Main definitions

* `MatrixFactorization.GradedFactorization.restrictCompIso`,
  `MatrixFactorization.GradedFactorization.restrictRenameIso`: the two isomorphisms for one
  graded factorization.

## Main results

* `MatrixFactorization.nonempty_iso_restrictFunctor_comp`: restriction in stages.
* `MatrixFactorization.nonempty_iso_renameFunctor_restrictFunctor_equiv`: renaming by a
  bijection, then restricting.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι κ : Type} {n : ℕ}

/-! ### Restriction in stages -/

section Stages

variable {lam : Type} (g : lam → ι) (f₀ : κ → lam)

/-- A variable outside the image of `g ∘ f₀` is either outside the image of `g`, or the image
under `g` of a variable outside the image of `f₀`. -/
theorem bijective_sumElim_compl_comp (hg : Function.Injective g) :
    Function.Bijective (Sum.elim
      (fun i : {i // i ∉ Set.range g} =>
        (⟨i.1, fun ⟨x, hx⟩ => i.2 ⟨f₀ x, hx⟩⟩ : {i // i ∉ Set.range (g ∘ f₀)}))
      (fun l : {l // l ∉ Set.range f₀} =>
        (⟨g l.1, fun ⟨x, hx⟩ => l.2 ⟨x, hg hx⟩⟩ : {i // i ∉ Set.range (g ∘ f₀)}))) := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h
    · simp only [Sum.elim_inl, Subtype.mk.injEq] at h
      subst h
      rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
      exact absurd ⟨b, h.symm⟩ ha
    · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
      exact absurd ⟨a, h⟩ hb
    · simp only [Sum.elim_inr, Subtype.mk.injEq] at h
      have := hg h
      subst this
      rfl
  · rintro ⟨i, hi⟩
    by_cases h : i ∈ Set.range g
    · obtain ⟨l, rfl⟩ := h
      exact ⟨Sum.inr ⟨l, fun ⟨x, hx⟩ => hi ⟨x, by rw [Function.comp_apply, hx]⟩⟩, rfl⟩
    · exact ⟨Sum.inl ⟨i, h⟩, rfl⟩

/-- The variables outside the image of `g ∘ f₀`: the disjoint union of those outside the image
of `g` and of the images of those outside the image of `f₀`. -/
noncomputable def complCompEquiv (hg : Function.Injective g) :
    {i // i ∉ Set.range g} ⊕ {l // l ∉ Set.range f₀} ≃ {i // i ∉ Set.range (g ∘ f₀)} :=
  Equiv.ofBijective _ (bijective_sumElim_compl_comp g f₀ hg)

/-- The monomials in the variables outside the image of `g ∘ f₀` are the products of a monomial
in the variables outside the image of `g` and a monomial in the variables outside the image of
`f₀`. -/
noncomputable def complCompMonomialEquiv (hg : Function.Injective g) :
    ({i // i ∉ Set.range (g ∘ f₀)} →₀ ℕ) ≃
      ({i // i ∉ Set.range g} →₀ ℕ) × ({l // l ∉ Set.range f₀} →₀ ℕ) :=
  (Finsupp.domCongr (complCompEquiv g f₀ hg).symm).toEquiv.trans
    Finsupp.sumFinsuppEquivProdFinsupp

/-- The product of a monomial in the variables outside the image of `g` and of the image under
`g` of a monomial in the variables outside the image of `f₀`, as a monomial in the variables
outside the image of `g ∘ f₀`. -/
theorem mapDomain_complCompMonomialEquiv_symm (hg : Function.Injective g)
    (m₁ : {i // i ∉ Set.range g} →₀ ℕ) (m₂ : {l // l ∉ Set.range f₀} →₀ ℕ) :
    ((complCompMonomialEquiv g f₀ hg).symm (m₁, m₂)).mapDomain Subtype.val =
      m₁.mapDomain Subtype.val + (m₂.mapDomain Subtype.val).mapDomain g := by
  have h : (complCompMonomialEquiv g f₀ hg).symm (m₁, m₂) =
      (m₁.sumElim m₂).mapDomain (complCompEquiv g f₀ hg) := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    rfl
  rw [h, Finsupp.sumElim_eq_add, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- The identity of a module over the polynomial ring in the variables `ι`, from its restriction
along `g ∘ f₀` to its restriction in two stages. -/
noncomputable def restrictCompLinearMap (N : Type) [AddCommGroup N]
    [Module (MvPolynomial ι ℚ) N] :
    RestrictVariables (g ∘ f₀) N →ₗ[MvPolynomial κ ℚ]
      RestrictVariables f₀ (RestrictVariables g N) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' p x := by
    have h : ∀ y : N, MvPolynomial.rename (g ∘ f₀) p • y =
        MvPolynomial.rename g (MvPolynomial.rename f₀ p) • y := fun y => by
      rw [MvPolynomial.rename_rename]
    exact h x

variable {g f₀}

/-- An element of the basis of a restriction in two stages is an element of the basis of the
restriction along the composite. -/
theorem restrictBasis_restrictBasis (hg : Function.Injective g) (hf₀ : Function.Injective f₀)
    {N G : Type} [AddCommGroup N] [Module (MvPolynomial ι ℚ) N]
    (c : Module.Basis G (MvPolynomial ι ℚ) N) (a : G)
    (m₁ : {i // i ∉ Set.range g} →₀ ℕ) (m₂ : {l // l ∉ Set.range f₀} →₀ ℕ) :
    restrictBasis hf₀ (restrictBasis hg c) ((a, m₁), m₂) =
      restrictCompLinearMap g f₀ N (restrictBasis (hg.comp hf₀) c
        (a, (complCompMonomialEquiv g f₀ hg).symm (m₁, m₂))) := by
  rw [restrictBasis_apply, restrictBasis_apply, restrictBasis_apply,
    splitVariables_symm_monomial_one, splitVariables_symm_monomial_one,
    splitVariables_symm_monomial_one, mapDomain_complCompMonomialEquiv_symm]
  have h : ∀ y : N, MvPolynomial.rename g
      (MvPolynomial.monomial (m₂.mapDomain Subtype.val) (1 : ℚ)) •
        MvPolynomial.monomial (m₁.mapDomain Subtype.val) (1 : ℚ) • y =
      MvPolynomial.monomial
        (m₁.mapDomain Subtype.val + (m₂.mapDomain Subtype.val).mapDomain g) (1 : ℚ) • y :=
    fun y => by
      rw [MvPolynomial.rename_monomial, smul_smul, MvPolynomial.monomial_mul, mul_one, add_comm]
  exact h (c a)

/-- The total degree of the product of two monomials in complementary sets of variables. -/
theorem degree_complCompMonomialEquiv (hg : Function.Injective g)
    (m : {i // i ∉ Set.range (g ∘ f₀)} →₀ ℕ) :
    Finsupp.degree (complCompMonomialEquiv g f₀ hg m).1 +
      Finsupp.degree (complCompMonomialEquiv g f₀ hg m).2 = Finsupp.degree m := by
  have h := congrArg Finsupp.degree (mapDomain_complCompMonomialEquiv_symm g f₀ hg
    (complCompMonomialEquiv g f₀ hg m).1 (complCompMonomialEquiv g f₀ hg m).2)
  rw [Prod.mk.eta, Equiv.symm_apply_apply, map_add, Finsupp.degree_mapDomain,
    Finsupp.degree_mapDomain, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain] at h
  exact h.symm

/-- **Restriction in stages**, for one graded factorization: the restriction along a composite
`g ∘ f₀` of two injections is isomorphic to the restriction along `g` followed by the
restriction along `f₀`, by the identity of the underlying module. -/
noncomputable def GradedFactorization.restrictCompIso (hg : Function.Injective g)
    (hf₀ : Function.Injective f₀) {w : MvPolynomial κ ℚ}
    (M : GradedFactorization ι n (MvPolynomial.rename g (MvPolynomial.rename f₀ w))) :
    (M.ofEq (MvPolynomial.rename_rename f₀ g w)).restrict (g ∘ f₀) (hg.comp hf₀) ≅
      (M.restrict g hg).restrict f₀ hf₀ :=
  GradedFactorization.isoOfBasisEquiv (restrictCompLinearMap g f₀ M.carrier)
    ((Equiv.prodCongr (Equiv.refl M.Gen) (complCompMonomialEquiv g f₀ hg)).trans
      (Equiv.prodAssoc _ _ _).symm)
    (fun x => by
      have h := restrictBasis_restrictBasis hg hf₀ M.basis x.1
        (complCompMonomialEquiv g f₀ hg x.2).1 (complCompMonomialEquiv g f₀ hg x.2).2
      rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
      exact h.symm)
    (fun _ => rfl)
    (fun x => by
      have h := degree_complCompMonomialEquiv hg x.2
      show M.deg x.1 + 2 * ((Finsupp.degree (complCompMonomialEquiv g f₀ hg x.2).1 : ℕ) : ℤ) +
        2 * ((Finsupp.degree (complCompMonomialEquiv g f₀ hg x.2).2 : ℕ) : ℤ) =
        M.deg x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)
      rw [← h]
      push_cast
      ring)
    (fun _ => rfl)

/-- The isomorphism of the restriction in stages is the identity of the underlying module. -/
theorem GradedFactorization.restrictCompIso_hom_apply (hg : Function.Injective g)
    (hf₀ : Function.Injective f₀) {w : MvPolynomial κ ℚ}
    (M : GradedFactorization ι n (MvPolynomial.rename g (MvPolynomial.rename f₀ w)))
    (x : M.carrier) : (M.restrictCompIso hg hf₀).hom.1 x = x := by
  unfold GradedFactorization.restrictCompIso
  exact LinearMap.congr_fun (GradedFactorization.isoOfBasisEquiv_hom_val
    (M := (M.ofEq (MvPolynomial.rename_rename f₀ g w)).restrict (g ∘ f₀) (hg.comp hf₀))
    (N := (M.restrict g hg).restrict f₀ hf₀) (restrictCompLinearMap g f₀ M.carrier)
    _ _ _ _ _) x

end Stages

/-! ### Renaming by a bijection, then restricting -/

section RenameEquiv

variable {ι' : Type} (e : ι ≃ ι') (f : κ → ι)

/-- A bijection `e` of the variables carries the variables outside the image of `f` onto the
variables outside the image of `e ∘ f`. -/
def complEquivOfEquiv : {i // i ∉ Set.range f} ≃ {i // i ∉ Set.range (e ∘ f)} :=
  e.subtypeEquiv fun i => by rw [Set.range_comp, e.injective.mem_set_image]

/-- A monomial in the variables outside the image of `f`, renamed along a bijection `e`, is the
monomial in the corresponding variables outside the image of `e ∘ f`. -/
theorem mapDomain_domCongr_complEquivOfEquiv (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (Finsupp.domCongr (complEquivOfEquiv e f) m).mapDomain Subtype.val =
      (m.mapDomain Subtype.val).mapDomain e := by
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  rfl

variable {N G : Type} [AddCommGroup N] [Module (MvPolynomial ι ℚ) N]

/-- The coordinates after the renaming of the variables along a bijection `e`, as a linear map
from the restriction along `f` of a free module to the restriction along `e ∘ f` of the module
of the coordinates. -/
noncomputable def restrictRenameLinearMap (c : Module.Basis G (MvPolynomial ι ℚ) N) :
    RestrictVariables f N →ₗ[MvPolynomial κ ℚ]
      RestrictVariables (e ∘ f) (G →₀ MvPolynomial ι' ℚ) where
  toFun x := baseChangeCoordinates (MvPolynomial.rename e) c x
  map_add' x y := (baseChangeCoordinates (MvPolynomial.rename e) c).map_add x y
  map_smul' p x := by
    have h : ∀ y : N, baseChangeCoordinates (MvPolynomial.rename e) c
        (MvPolynomial.rename f p • y) =
          MvPolynomial.rename (e ∘ f) p • baseChangeCoordinates (MvPolynomial.rename e) c y :=
      fun y => by rw [baseChangeCoordinates_smul, MvPolynomial.rename_rename]
    exact h x

variable {f}

/-- The coordinates after the renaming along a bijection take the basis of the restriction to
the basis of the restriction. -/
theorem restrictRenameLinearMap_restrictBasis (hf : Function.Injective f)
    (c : Module.Basis G (MvPolynomial ι ℚ) N) (a : G) (m : {i // i ∉ Set.range f} →₀ ℕ) :
    restrictRenameLinearMap e f c (restrictBasis hf c (a, m)) =
      restrictBasis (e.injective.comp hf)
        (Finsupp.basisSingleOne (R := MvPolynomial ι' ℚ) (ι := G))
        (a, Finsupp.domCongr (complEquivOfEquiv e f) m) := by
  rw [restrictBasis_apply, restrictBasis_apply, splitVariables_symm_monomial_one,
    splitVariables_symm_monomial_one, mapDomain_domCongr_complEquivOfEquiv,
    Finsupp.coe_basisSingleOne]
  have h : ∀ y : N, baseChangeCoordinates (MvPolynomial.rename e) c
      (MvPolynomial.monomial (m.mapDomain Subtype.val) (1 : ℚ) • y) =
        MvPolynomial.monomial ((m.mapDomain Subtype.val).mapDomain e) (1 : ℚ) •
          baseChangeCoordinates (MvPolynomial.rename e) c y :=
    fun y => by rw [baseChangeCoordinates_smul, MvPolynomial.rename_monomial]
  exact (h (c a)).trans (by rw [baseChangeCoordinates_basis])

/-- **Renaming by a bijection, then restricting**, for one graded factorization: the restriction
along `f` is isomorphic to the restriction along `e ∘ f` of the factorization with its variables
renamed along the bijection `e`, by the passage to the renamed coordinates. -/
noncomputable def GradedFactorization.restrictRenameIso (hf : Function.Injective f)
    {w : MvPolynomial κ ℚ} (M : GradedFactorization ι n (MvPolynomial.rename f w)) :
    M.restrict f hf ≅
      ((M.baseChange (MvPolynomial.rename e) (hasDegree_rename_X e)).ofEq
        (MvPolynomial.rename_rename f e w)).restrict (e ∘ f) (e.injective.comp hf) :=
  GradedFactorization.isoOfBasisEquiv (M := M.restrict f hf)
    (N := ((M.baseChange (MvPolynomial.rename e) (hasDegree_rename_X e)).ofEq
      (MvPolynomial.rename_rename f e w)).restrict (e ∘ f) (e.injective.comp hf))
    (restrictRenameLinearMap (N := M.carrier) e f M.basis)
    (Equiv.prodCongr (Equiv.refl M.Gen) (Finsupp.domCongr (complEquivOfEquiv e f)).toEquiv)
    (fun x => restrictRenameLinearMap_restrictBasis e hf M.basis x.1 x.2)
    (fun _ => rfl)
    (fun x => by
      have h : Finsupp.degree (Finsupp.domCongr (complEquivOfEquiv e f) x.2) =
          Finsupp.degree x.2 := by
        rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
          Finsupp.degree_mapDomain]
      show M.deg x.1 + 2 * ((Finsupp.degree (Finsupp.domCongr (complEquivOfEquiv e f) x.2) : ℕ)
        : ℤ) = M.deg x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)
      rw [h])
    (fun x => (GradedFactorization.baseChange_d_coordinates (MvPolynomial.rename e)
      (hasDegree_rename_X e) M x).symm)

/-- The isomorphism of the renaming by a bijection is the passage to the renamed coordinates. -/
theorem GradedFactorization.restrictRenameIso_hom_apply (hf : Function.Injective f)
    {w : MvPolynomial κ ℚ} (M : GradedFactorization ι n (MvPolynomial.rename f w))
    (x : M.carrier) :
    (M.restrictRenameIso e hf).hom.1 x =
      baseChangeCoordinates (MvPolynomial.rename e) M.basis x := by
  unfold GradedFactorization.restrictRenameIso
  exact LinearMap.congr_fun (GradedFactorization.isoOfBasisEquiv_hom_val
    (M := M.restrict f hf)
    (N := ((M.baseChange (MvPolynomial.rename e) (hasDegree_rename_X e)).ofEq
      (MvPolynomial.rename_rename f e w)).restrict (e ∘ f) (e.injective.comp hf))
    (restrictRenameLinearMap (N := M.carrier) e f M.basis) _ _ _ _ _) x

end RenameEquiv

/-- Restriction of the variables along a composite of two injections is the composite of the
restrictions. -/
theorem nonempty_iso_restrictFunctor_comp {lam : Type} (g : lam → ι) (hg : Function.Injective g)
    (f₀ : κ → lam) (hf₀ : Function.Injective f₀) (w : MvPolynomial κ ℚ) :
    Nonempty (ofEqFunctor (MvPolynomial.rename_rename f₀ g w) ⋙
        restrictFunctor (g ∘ f₀) (hg.comp hf₀) n w ≅
      restrictFunctor g hg n (MvPolynomial.rename f₀ w) ⋙ restrictFunctor f₀ hf₀ n w) :=
  ⟨NatIso.ofComponents (fun M => M.restrictCompIso hg hf₀) fun {M N} φ =>
    Subtype.ext (LinearMap.ext fun x =>
      (N.restrictCompIso_hom_apply hg hf₀ (φ.1 x)).trans
        (congrArg φ.1 (M.restrictCompIso_hom_apply hg hf₀ x)).symm)⟩

/-- Renaming the variables by a bijection and restricting along the renamed boundary is
restricting along the boundary. -/
theorem nonempty_iso_renameFunctor_restrictFunctor_equiv {ι' : Type} (e : ι ≃ ι') (f : κ → ι)
    (hf : Function.Injective f) (w : MvPolynomial κ ℚ) :
    Nonempty (renameFunctor e n (MvPolynomial.rename f w) ⋙
        ofEqFunctor (MvPolynomial.rename_rename f e w) ⋙
        restrictFunctor (e ∘ f) (e.injective.comp hf) n w ≅
      restrictFunctor f hf n w) :=
  ⟨(NatIso.ofComponents (fun M => M.restrictRenameIso e hf) fun {M N} φ => by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    have h : ∀ y : M.carrier, (N.restrictRenameIso e hf).hom.1 (φ.1 y) =
        baseChangeLinearMap (MvPolynomial.rename e) M.basis N.basis φ.1
          ((M.restrictRenameIso e hf).hom.1 y) := fun y => by
      rw [GradedFactorization.restrictRenameIso_hom_apply,
        GradedFactorization.restrictRenameIso_hom_apply]
      exact (baseChangeLinearMap_coordinates φ.1 y).symm
    exact h x).symm⟩

end MatrixFactorization
