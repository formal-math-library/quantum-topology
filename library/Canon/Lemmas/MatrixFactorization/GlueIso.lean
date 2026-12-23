import Canon.Lemmas.MatrixFactorization.BasisIso
import Canon.Lemmas.MatrixFactorization.Rename
import Canon.Lemmas.MatrixFactorization.Substitution
import Canon.MatrixFactorization.Tensor

/-!
# The projection formula over a pushout of variable sets

Let the set of variables `ι` be the pushout `ν ⊔_μ lam` of the local variables `ν` and the
outside variables `lam` over the interface variables `μ`.  For a graded factorization `M₁` over
the local variables whose potential lies in the interface variables, and a graded factorization
`M₀` over the outside variables, the tensor product over all variables of the base changes of
`M₁` and `M₀`, seen over the outside variables, is isomorphic to the tensor product over the
outside variables of `M₀` with the base change to the outside variables of `M₁` seen over the
interface:

  `restrict (M₁ ⊗_{ℚ[ν]} ℚ[ι]) ⊗_{ℚ[ι]} (M₀ ⊗_{ℚ[lam]} ℚ[ι]) ≅ (restrict M₁ ⊗_{ℚ[μ]} ℚ[lam]) ⊗ M₀`.

The isomorphism is natural in both factors.  Its inverse takes `u ⊗ y` to the tensor product
of the element in which the monomials in the local variables outside the interface, which
belong to the basis of the restriction of `M₁`, are carried out in `ℚ[ι]`, and of the image of
`y`; it takes the basis of the one side bijectively to the basis of the other, because the
local variables outside the interface are exactly the variables outside the image of the
outside variables.

## Main definitions

* `MatrixFactorization.complEquivOfPushout`: the bijection between the two sets of extra
  variables.
* `MatrixFactorization.glueCoordinates`: the comparison of coordinates, a map semilinear along
  the inclusion of the outside variables.
* `MatrixFactorization.glueIso`: the projection formula.

## Main results

* `MatrixFactorization.glueCoordinates_mapRange_splitCoordinates`: the key identity.
* `MatrixFactorization.glueIso_hom_naturality_left`, `glueIso_hom_naturality_right`:
  naturality in the local and in the outside factor.
-/

open CategoryTheory TensorProduct

namespace MatrixFactorization

variable {ι : Type} {n : ℕ} {ν μ lam : Type}

section Pushout

variable (jν : μ → ν) (iν : ν → ι) (g : lam → ι) (k : μ → lam)

/-- In a pushout of variable sets `ι = ν ⊔_μ lam`, the local variables outside the interface
correspond bijectively, along `iν`, to the variables outside the image of the outside
variables. -/
noncomputable def complEquivOfPushout (hiν : Function.Injective iν)
    (hsq : ∀ x, iν (jν x) = g (k x)) (hcov : ∀ x, x ∈ Set.range iν ∨ x ∈ Set.range g)
    (hint : ∀ x y, iν x = g y → x ∈ Set.range jν) :
    {x : ν // x ∉ Set.range jν} ≃ {i : ι // i ∉ Set.range g} :=
  Equiv.ofBijective (fun x => ⟨iν x.1, fun ⟨y, hy⟩ => x.2 (hint x.1 y hy.symm)⟩)
    ⟨fun x y hxy => Subtype.ext (hiν (congrArg Subtype.val hxy)), fun i => by
      obtain ⟨x, hx⟩ := (hcov i.1).resolve_right i.2
      refine ⟨⟨x, fun ⟨z, hz⟩ => i.2 ⟨k z, ?_⟩⟩, Subtype.ext hx⟩
      rw [← hsq, hz, hx]⟩

/-- The bijection of the complements is induced by `iν`. -/
theorem complEquivOfPushout_apply (hiν : Function.Injective iν)
    (hsq : ∀ x, iν (jν x) = g (k x)) (hcov : ∀ x, x ∈ Set.range iν ∨ x ∈ Set.range g)
    (hint : ∀ x y, iν x = g y → x ∈ Set.range jν) (x : {x : ν // x ∉ Set.range jν}) :
    (complEquivOfPushout jν iν g k hiν hsq hcov hint x : ι) = iν x :=
  rfl

end Pushout

section Coordinates

variable (jν : μ → ν) (iν : ν → ι) (g : lam → ι) {k : μ → lam}
  {M M' : Type} [AddCommGroup M] [Module (MvPolynomial ν ℚ) M] [AddCommGroup M']
  [Module (MvPolynomial ν ℚ) M'] {G G' : Type}

/-- The comparison of coordinates behind the projection formula: an element of the free module
over the outside variables on the monomials in the local variables outside the interface times
the elements of a basis goes to the element of the free module over all variables in which
every such monomial is carried out.  It is semilinear along the inclusion of the outside
variables. -/
noncomputable def glueCoordinates (G : Type) :
    (G × ({x // x ∉ Set.range jν} →₀ ℕ) →₀ MvPolynomial lam ℚ)
      →ₛₗ[(MvPolynomial.rename g : MvPolynomial lam ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom]
      (G →₀ MvPolynomial ι ℚ) :=
  (Finsupp.linearCombination (MvPolynomial ι ℚ)
    fun x : G × ({x // x ∉ Set.range jν} →₀ ℕ) =>
      MvPolynomial.monomial (x.2.mapDomain fun y => iν y.1) (1 : ℚ) •
        Finsupp.single x.1 (1 : MvPolynomial ι ℚ)).comp
    (baseChangeCoordinates (MvPolynomial.rename g) Finsupp.basisSingleOne)

/-- The comparison of coordinates on a basis element. -/
theorem glueCoordinates_single (a : G) (m : {x // x ∉ Set.range jν} →₀ ℕ) :
    glueCoordinates jν iν g G (Finsupp.single (a, m) 1)
      = MvPolynomial.monomial (m.mapDomain fun y => iν y.1) (1 : ℚ) •
        Finsupp.single a (1 : MvPolynomial ι ℚ) := by
  have h := baseChangeCoordinates_basis (MvPolynomial.rename g)
    (Finsupp.basisSingleOne (R := MvPolynomial lam ℚ)
      (ι := G × ({x // x ∉ Set.range jν} →₀ ℕ))) (a, m)
  rw [Finsupp.coe_basisSingleOne] at h
  rw [glueCoordinates, LinearMap.comp_apply, h, Finsupp.linearCombination_single, one_smul]

/-- The comparison of coordinates of a multiple by a polynomial in the outside variables. -/
theorem glueCoordinates_smul (p : MvPolynomial lam ℚ)
    (u : G × ({x // x ∉ Set.range jν} →₀ ℕ) →₀ MvPolynomial lam ℚ) :
    glueCoordinates jν iν g G (p • u) = MvPolynomial.rename g p • glueCoordinates jν iν g G u :=
  (glueCoordinates jν iν g G).map_smulₛₗ p u

variable {jν iν g}

/-- The key identity of the projection formula: the coordinates of an element in the basis of
the restriction to the interface, moved to the outside variables and compared, are its
coordinates in the original basis, moved to all variables. -/
theorem glueCoordinates_mapRange_splitCoordinates (hjν : Function.Injective jν)
    (hsq : ∀ x, iν (jν x) = g (k x)) (b : Module.Basis G (MvPolynomial ν ℚ) M) (x : M) :
    glueCoordinates jν iν g G
        ((splitCoordinates jν hjν b x).mapRange (MvPolynomial.rename k) (map_zero _))
      = baseChangeCoordinates (MvPolynomial.rename iν) b x := by
  obtain ⟨v, rfl⟩ := (splitCoordinates jν hjν b).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  induction v using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapRange_zero, map_zero, map_zero, map_zero]
  | add v₁ v₂ h₁ h₂ =>
    rw [Finsupp.mapRange_add (map_add _), map_add, map_add, map_add, h₁, h₂]
  | single x p =>
    obtain ⟨a, m⟩ := x
    have e1 : (splitCoordinates jν hjν b).symm (Finsupp.single (a, m) p)
        = MvPolynomial.rename jν p •
          (MvPolynomial.monomial (m.mapDomain Subtype.val) (1 : ℚ) • b a) := by
      rw [AddEquiv.symm_apply_eq, splitCoordinates_smul,
        ← splitVariables_symm_monomial_one jν hjν, ← splitCoordinates_symm_single,
        AddEquiv.apply_symm_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
    have e2 : Finsupp.single (a, m) (MvPolynomial.rename k p)
        = MvPolynomial.rename k p • Finsupp.single (a, m) (1 : MvPolynomial lam ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have e3 : MvPolynomial.rename g (MvPolynomial.rename k p)
        = MvPolynomial.rename iν (MvPolynomial.rename jν p) := by
      rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
      congr 2
      funext x
      exact (hsq x).symm
    rw [e1, Finsupp.mapRange_single, baseChangeCoordinates_smul, baseChangeCoordinates_smul,
      baseChangeCoordinates_basis, MvPolynomial.rename_monomial, ← Finsupp.mapDomain_comp, e2,
      glueCoordinates_smul, glueCoordinates_single, e3]
    rfl

/-- The comparison of coordinates intertwines the base changes of a linear map: the one of its
restriction to the interface, along the interface, and its own, along the local variables. -/
theorem glueCoordinates_baseChangeLinearMap (hjν : Function.Injective jν)
    (hsq : ∀ x, iν (jν x) = g (k x)) (b : Module.Basis G (MvPolynomial ν ℚ) M)
    (b' : Module.Basis G' (MvPolynomial ν ℚ) M') (h : M →ₗ[MvPolynomial ν ℚ] M')
    (u : G × ({x // x ∉ Set.range jν} →₀ ℕ) →₀ MvPolynomial lam ℚ) :
    glueCoordinates jν iν g G'
        (baseChangeLinearMap (MvPolynomial.rename k) (restrictBasis hjν b) (restrictBasis hjν b')
          (restrictLinearMap jν h) u)
      = baseChangeLinearMap (MvPolynomial.rename iν) b b' h (glueCoordinates jν iν g G u) := by
  have key : (glueCoordinates jν iν g G').comp
        (baseChangeLinearMap (MvPolynomial.rename k) (restrictBasis hjν b) (restrictBasis hjν b')
          (restrictLinearMap jν h))
      = (baseChangeLinearMap (MvPolynomial.rename iν) b b' h).comp
        (glueCoordinates jν iν g G) := by
    refine Finsupp.basisSingleOne.ext fun x => ?_
    obtain ⟨a, m⟩ := x
    have e : baseChangeCoordinates (MvPolynomial.rename k) (restrictBasis hjν b')
          (restrictLinearMap jν h (restrictBasis hjν b (a, m)))
        = (splitCoordinates jν hjν b'
            (MvPolynomial.monomial (m.mapDomain Subtype.val) (1 : ℚ) • h (b a))).mapRange
          (MvPolynomial.rename k) (map_zero _) := by
      have e' : restrictLinearMap jν h (restrictBasis hjν b (a, m))
          = MvPolynomial.monomial (m.mapDomain Subtype.val) (1 : ℚ) • h (b a) := by
        rw [restrictBasis_apply, splitVariables_symm_monomial_one]
        exact h.map_smul _ _
      rw [e']
      rfl
    rw [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, LinearMap.comp_apply,
      baseChangeLinearMap_single, glueCoordinates_single, map_smul, baseChangeLinearMap_single,
      e, glueCoordinates_mapRange_splitCoordinates hjν hsq, baseChangeCoordinates_smul,
      MvPolynomial.rename_monomial, ← Finsupp.mapDomain_comp]
    rfl
  exact LinearMap.congr_fun key u

/-- The comparison of coordinates intertwines the parity operators: the one that gives a
monomial times a basis element the sign of the basis element, and the one of the basis. -/
theorem glueCoordinates_constr_paritySign (p : G → ZMod 2)
    (u : G × ({x // x ∉ Set.range jν} →₀ ℕ) →₀ MvPolynomial lam ℚ) :
    glueCoordinates jν iν g G
        ((Finsupp.basisSingleOne (R := MvPolynomial lam ℚ)).constr ℤ
          (fun x : G × ({x // x ∉ Set.range jν} →₀ ℕ) =>
            paritySign (p x.1) • Finsupp.basisSingleOne (R := MvPolynomial lam ℚ) x) u)
      = (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)).constr ℤ
          (fun a : G => paritySign (p a) • Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) a)
          (glueCoordinates jν iν g G u) := by
  have key : (glueCoordinates jν iν g G).comp
        ((Finsupp.basisSingleOne (R := MvPolynomial lam ℚ)).constr ℤ
          (fun x : G × ({x // x ∉ Set.range jν} →₀ ℕ) =>
            paritySign (p x.1) • Finsupp.basisSingleOne (R := MvPolynomial lam ℚ) x))
      = ((Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)).constr ℤ
          (fun a : G => paritySign (p a) • Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) a)).comp
        (glueCoordinates jν iν g G) := by
    refine Finsupp.basisSingleOne.ext fun x => ?_
    obtain ⟨a, m⟩ := x
    have hs : (Finsupp.single a 1 : G →₀ MvPolynomial ι ℚ) = Finsupp.basisSingleOne a := by
      rw [Finsupp.coe_basisSingleOne]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.Basis.constr_basis,
      Finsupp.coe_basisSingleOne, map_zsmul, glueCoordinates_single, map_smul, hs,
      Module.Basis.constr_basis, smul_comm]
  exact LinearMap.congr_fun key u

end Coordinates

section Tensor

variable (jν : μ → ν) (iν : ν → ι) (g : lam → ι) {k : μ → lam}
  {P P' : Type} [AddCommGroup P] [Module (MvPolynomial lam ℚ) P] [AddCommGroup P']
  [Module (MvPolynomial lam ℚ) P'] {G G' H H' : Type}

/-- The comparison map of the projection formula, as an additive map: on the tensor product
over the outside variables, `u ⊗ y` goes to the tensor product over all variables of the
compared coordinates of `u` and the coordinates of `y` moved to all variables. -/
noncomputable def glueAddHom (G : Type) (c : Module.Basis H (MvPolynomial lam ℚ) P) :
    (G × ({x // x ∉ Set.range jν} →₀ ℕ) →₀ MvPolynomial lam ℚ) ⊗[MvPolynomial lam ℚ] P →+
      (G →₀ MvPolynomial ι ℚ) ⊗[MvPolynomial ι ℚ] (H →₀ MvPolynomial ι ℚ) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun u => AddMonoidHom.mk'
        (fun y => glueCoordinates jν iν g G u ⊗ₜ[MvPolynomial ι ℚ]
          baseChangeCoordinates (MvPolynomial.rename g) c y)
        fun y y' => by rw [map_add, TensorProduct.tmul_add])
      fun u u' => AddMonoidHom.ext fun y => by
        show glueCoordinates jν iν g G (u + u') ⊗ₜ[MvPolynomial ι ℚ]
            baseChangeCoordinates (MvPolynomial.rename g) c y
          = glueCoordinates jν iν g G u ⊗ₜ[MvPolynomial ι ℚ]
              baseChangeCoordinates (MvPolynomial.rename g) c y
            + glueCoordinates jν iν g G u' ⊗ₜ[MvPolynomial ι ℚ]
              baseChangeCoordinates (MvPolynomial.rename g) c y
        rw [map_add, TensorProduct.add_tmul])
    fun p u y => by
      show glueCoordinates jν iν g G (p • u) ⊗ₜ[MvPolynomial ι ℚ]
          baseChangeCoordinates (MvPolynomial.rename g) c y
        = glueCoordinates jν iν g G u ⊗ₜ[MvPolynomial ι ℚ]
          baseChangeCoordinates (MvPolynomial.rename g) c (p • y)
      rw [glueCoordinates_smul, baseChangeCoordinates_smul, TensorProduct.smul_tmul]

variable {jν iν g}

/-- The comparison map on a pure tensor. -/
theorem glueAddHom_tmul (c : Module.Basis H (MvPolynomial lam ℚ) P)
    (u : G × ({x // x ∉ Set.range jν} →₀ ℕ) →₀ MvPolynomial lam ℚ) (y : P) :
    glueAddHom jν iν g G c (u ⊗ₜ[MvPolynomial lam ℚ] y)
      = glueCoordinates jν iν g G u ⊗ₜ[MvPolynomial ι ℚ]
        baseChangeCoordinates (MvPolynomial.rename g) c y :=
  rfl

/-- The comparison map is semilinear along the inclusion of the outside variables. -/
theorem glueAddHom_smul (c : Module.Basis H (MvPolynomial lam ℚ) P) (p : MvPolynomial lam ℚ)
    (z : (G × ({x // x ∉ Set.range jν} →₀ ℕ) →₀ MvPolynomial lam ℚ) ⊗[MvPolynomial lam ℚ] P) :
    glueAddHom jν iν g G c (p • z) = MvPolynomial.rename g p • glueAddHom jν iν g G c z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul u y =>
    rw [TensorProduct.smul_tmul', glueAddHom_tmul, glueAddHom_tmul, glueCoordinates_smul,
      TensorProduct.smul_tmul']
  | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', smul_add]

/-- The comparison map carries the tensor product of two linear maps to the tensor product of
a map intertwined with the first by the comparison of coordinates and the base change of the
second. -/
theorem glueAddHom_map (c : Module.Basis H (MvPolynomial lam ℚ) P)
    (c' : Module.Basis H' (MvPolynomial lam ℚ) P')
    (A : (G × ({x // x ∉ Set.range jν} →₀ ℕ) →₀ MvPolynomial lam ℚ) →ₗ[MvPolynomial lam ℚ]
      (G' × ({x // x ∉ Set.range jν} →₀ ℕ) →₀ MvPolynomial lam ℚ))
    (A' : (G →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (G' →₀ MvPolynomial ι ℚ))
    (hA : ∀ u, glueCoordinates jν iν g G' (A u) = A' (glueCoordinates jν iν g G u))
    (f : P →ₗ[MvPolynomial lam ℚ] P')
    (z : (G × ({x // x ∉ Set.range jν} →₀ ℕ) →₀ MvPolynomial lam ℚ) ⊗[MvPolynomial lam ℚ] P) :
    glueAddHom jν iν g G' c' (TensorProduct.map A f z)
      = TensorProduct.map A' (baseChangeLinearMap (MvPolynomial.rename g) c c' f)
        (glueAddHom jν iν g G c z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul u y =>
    rw [TensorProduct.map_tmul, glueAddHom_tmul, glueAddHom_tmul, TensorProduct.map_tmul, hA,
      baseChangeLinearMap_coordinates]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]

/-- The comparison map takes the tensor product of a basis element of the free module with a
basis element to a monomial in the variables outside the image of the outside variables times
the tensor product of two basis elements. -/
theorem glueAddHom_basis (hg : Function.Injective g)
    (e : {x // x ∉ Set.range jν} ≃ {i // i ∉ Set.range g}) (he : ∀ x, (e x : ι) = iν x)
    (c : Module.Basis H (MvPolynomial lam ℚ) P) (a : G) (m : {x // x ∉ Set.range jν} →₀ ℕ)
    (y : H) :
    glueAddHom jν iν g G c
        (Finsupp.single (a, m) (1 : MvPolynomial lam ℚ) ⊗ₜ[MvPolynomial lam ℚ] c y)
      = (splitVariables g hg).symm (MvPolynomial.monomial (m.mapDomain e) 1) •
        (Finsupp.single a (1 : MvPolynomial ι ℚ) ⊗ₜ[MvPolynomial ι ℚ]
          Finsupp.single y (1 : MvPolynomial ι ℚ)) := by
  have hm : (fun y : {x // x ∉ Set.range jν} => iν y.1) = Subtype.val ∘ e :=
    funext fun x => (he x).symm
  rw [glueAddHom_tmul, glueCoordinates_single, baseChangeCoordinates_basis,
    splitVariables_symm_monomial_one, ← Finsupp.mapDomain_comp, TensorProduct.smul_tmul', hm]

/-- The comparison map of the projection formula as a linear map over the outside variables. -/
noncomputable def glueLinearMap (G : Type) (c : Module.Basis H (MvPolynomial lam ℚ) P) :
    (G × ({x // x ∉ Set.range jν} →₀ ℕ) →₀ MvPolynomial lam ℚ) ⊗[MvPolynomial lam ℚ] P
      →ₗ[MvPolynomial lam ℚ]
      RestrictVariables g
        ((G →₀ MvPolynomial ι ℚ) ⊗[MvPolynomial ι ℚ] (H →₀ MvPolynomial ι ℚ)) where
  toFun z := glueAddHom jν iν g G c z
  map_add' z z' := map_add (glueAddHom jν iν g G c) z z'
  map_smul' p z := glueAddHom_smul c p z

/-- The correspondence of the generators in the projection formula: a monomial in the first
set of variables, attached to the first factor, becomes the corresponding monomial in the second
set of variables, attached to the tensor product. -/
noncomputable def glueGenEquiv {A B : Type} (e : A ≃ B) (G H : Type) :
    (G × (A →₀ ℕ)) × H ≃ (G × H) × (B →₀ ℕ) where
  toFun x := ((x.1.1, x.2), x.1.2.mapDomain e)
  invFun y := ((y.1.1, y.2.mapDomain e.symm), y.1.2)
  left_inv x := by
    simp only [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
  right_inv y := by
    simp only [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]

/-- The comparison map of the projection formula takes the basis of the tensor product over the
outside variables to the basis of the tensor product over all variables, seen over the outside
variables, along the correspondence of the generators. -/
theorem glueLinearMap_basis (hg : Function.Injective g)
    (e : {x // x ∉ Set.range jν} ≃ {i // i ∉ Set.range g}) (he : ∀ x, (e x : ι) = iν x)
    (c : Module.Basis H (MvPolynomial lam ℚ) P)
    (x : (G × ({x // x ∉ Set.range jν} →₀ ℕ)) × H) :
    glueLinearMap (jν := jν) (iν := iν) (g := g) G c
        ((Finsupp.basisSingleOne.tensorProduct c) x)
      = restrictBasis hg ((Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := G)).tensorProduct
          (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := H))) (glueGenEquiv e G H x) := by
  obtain ⟨⟨a, m⟩, y⟩ := x
  have h1 : (Finsupp.basisSingleOne.tensorProduct c) ((a, m), y)
      = Finsupp.single (a, m) (1 : MvPolynomial lam ℚ) ⊗ₜ[MvPolynomial lam ℚ] c y := by
    rw [Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne]
  have h2 := restrictBasis_apply
    (N := (G →₀ MvPolynomial ι ℚ) ⊗[MvPolynomial ι ℚ] (H →₀ MvPolynomial ι ℚ)) hg
    (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne) (a, y) (m.mapDomain e)
  rw [Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne,
    Finsupp.coe_basisSingleOne] at h2
  rw [h1]
  exact (glueAddHom_basis hg e he c a m y).trans h2.symm

end Tensor

section Glue

variable {jν : μ → ν} {iν : ν → ι} {g : lam → ι} {k : μ → lam}

/-- The comparison map of the projection formula commutes with the differentials. -/
theorem glueAddHom_d (hjν : Function.Injective jν) (hsq : ∀ x, iν (jν x) = g (k x))
    {w₁ : MvPolynomial μ ℚ} {u₀ : MvPolynomial lam ℚ}
    (M₁ : GradedFactorization ν n (MvPolynomial.rename jν w₁))
    (M₀ : GradedFactorization lam n u₀)
    (z : (((renameFunctor k n w₁).obj (M₁.restrict jν hjν)).tensor M₀).carrier) :
    glueAddHom jν iν g M₁.Gen M₀.basis
        ((((renameFunctor k n w₁).obj (M₁.restrict jν hjν)).tensor M₀).d z)
      = (((renameFunctor iν n _).obj M₁).tensor ((renameFunctor g n u₀).obj M₀)).d
        (glueAddHom jν iν g M₁.Gen M₀.basis z) := by
  have h1 := glueAddHom_map M₀.basis M₀.basis _ _
    (glueCoordinates_baseChangeLinearMap hjν hsq M₁.basis M₁.basis M₁.d) LinearMap.id z
  have h2 := glueAddHom_map M₀.basis M₀.basis _ _
    (glueCoordinates_constr_paritySign (jν := jν) (iν := iν) (g := g) M₁.parity) M₀.d z
  rw [baseChangeLinearMap_id] at h1
  exact (map_add _ _ _).trans (congrArg₂ (· + ·) h1 h2)

/-- **The projection formula over a pushout of variable sets.**  For a factorization `M₁` over
the local variables `ν`, whose potential lies in the interface variables `μ`, and a
factorization `M₀` over the outside variables `lam`: the tensor product over all variables
`ι = ν ⊔_μ lam` of the two base changes, seen over the outside variables, is the tensor product
over the outside variables of `M₀` with the base change to the outside variables of `M₁` seen
over the interface. -/
noncomputable def glueIso (jν : μ → ν) (iν : ν → ι) (g : lam → ι) (k : μ → lam)
    (hjν : Function.Injective jν) (hiν : Function.Injective iν) (hg : Function.Injective g)
    (hsq : ∀ x, iν (jν x) = g (k x)) (hcov : ∀ x, x ∈ Set.range iν ∨ x ∈ Set.range g)
    (hint : ∀ x y, iν x = g y → x ∈ Set.range jν)
    {w₁ : MvPolynomial μ ℚ} {u₀ : MvPolynomial lam ℚ}
    (h : MvPolynomial.rename iν (MvPolynomial.rename jν w₁) + MvPolynomial.rename g u₀ =
      MvPolynomial.rename g (MvPolynomial.rename k w₁ + u₀))
    (M₁ : GradedFactorization ν n (MvPolynomial.rename jν w₁))
    (M₀ : GradedFactorization lam n u₀) :
    ((ofEqFunctor h).obj (((renameFunctor iν n _).obj M₁).tensor
        ((renameFunctor g n u₀).obj M₀))).restrict g hg ≅
      ((renameFunctor k n w₁).obj (M₁.restrict jν hjν)).tensor M₀ :=
  (GradedFactorization.isoOfBasisEquiv
    (M := ((renameFunctor k n w₁).obj (M₁.restrict jν hjν)).tensor M₀)
    (N := ((ofEqFunctor h).obj (((renameFunctor iν n _).obj M₁).tensor
        ((renameFunctor g n u₀).obj M₀))).restrict g hg)
    (glueLinearMap (jν := jν) (iν := iν) (g := g) M₁.Gen M₀.basis)
    (glueGenEquiv (complEquivOfPushout jν iν g k hiν hsq hcov hint) M₁.Gen M₀.Gen)
    (glueLinearMap_basis hg _ (complEquivOfPushout_apply jν iν g k hiν hsq hcov hint) M₀.basis)
    (fun _ => rfl)
    (fun x => by
      show (M₁.deg x.1.1 + M₀.deg x.2) + 2 * ((Finsupp.degree (x.1.2.mapDomain _) : ℕ) : ℤ)
        = (M₁.deg x.1.1 + 2 * ((Finsupp.degree x.1.2 : ℕ) : ℤ)) + M₀.deg x.2
      rw [Finsupp.degree_mapDomain]
      ring)
    (glueAddHom_d hjν hsq M₁ M₀)).symm

/-- The projection formula is natural in the local factor. -/
theorem glueIso_hom_naturality_left (jν : μ → ν) (iν : ν → ι) (g : lam → ι) (k : μ → lam)
    (hjν : Function.Injective jν) (hiν : Function.Injective iν) (hg : Function.Injective g)
    (hsq : ∀ x, iν (jν x) = g (k x)) (hcov : ∀ x, x ∈ Set.range iν ∨ x ∈ Set.range g)
    (hint : ∀ x y, iν x = g y → x ∈ Set.range jν)
    {w₁ : MvPolynomial μ ℚ} {u₀ : MvPolynomial lam ℚ}
    (h : MvPolynomial.rename iν (MvPolynomial.rename jν w₁) + MvPolynomial.rename g u₀ =
      MvPolynomial.rename g (MvPolynomial.rename k w₁ + u₀))
    {M₁ M₁' : GradedFactorization ν n (MvPolynomial.rename jν w₁)}
    (φ : M₁ ⟶ M₁') (M₀ : GradedFactorization lam n u₀) :
    (restrictFunctor g hg n _).map ((ofEqFunctor h).map
        (GradedFactorization.tensorMap ((renameFunctor iν n _).map φ)
          (𝟙 ((renameFunctor g n u₀).obj M₀)))) ≫
        (glueIso jν iν g k hjν hiν hg hsq hcov hint h M₁' M₀).hom =
      (glueIso jν iν g k hjν hiν hg hsq hcov hint h M₁ M₀).hom ≫
        GradedFactorization.tensorMap
          ((renameFunctor k n w₁).map ((restrictFunctor jν hjν n w₁).map φ)) (𝟙 M₀) := by
  have key : (glueIso jν iν g k hjν hiν hg hsq hcov hint h M₁ M₀).inv ≫
        (restrictFunctor g hg n _).map ((ofEqFunctor h).map
          (GradedFactorization.tensorMap ((renameFunctor iν n _).map φ)
            (𝟙 ((renameFunctor g n u₀).obj M₀)))) =
      GradedFactorization.tensorMap
          ((renameFunctor k n w₁).map ((restrictFunctor jν hjν n w₁).map φ)) (𝟙 M₀) ≫
        (glueIso jν iν g k hjν hiν hg hsq hcov hint h M₁' M₀).inv :=
    GradedFactorization.hom_ext_apply fun z => by
      have h1 := glueAddHom_map M₀.basis M₀.basis _ _
        (glueCoordinates_baseChangeLinearMap (iν := iν) (g := g) hjν hsq M₁.basis M₁'.basis φ.1)
        LinearMap.id z
      rw [baseChangeLinearMap_id] at h1
      exact h1.symm
  exact (Iso.inv_comp_eq _).1 ((Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv _).1 key))

/-- The projection formula is natural in the outside factor. -/
theorem glueIso_hom_naturality_right (jν : μ → ν) (iν : ν → ι) (g : lam → ι) (k : μ → lam)
    (hjν : Function.Injective jν) (hiν : Function.Injective iν) (hg : Function.Injective g)
    (hsq : ∀ x, iν (jν x) = g (k x)) (hcov : ∀ x, x ∈ Set.range iν ∨ x ∈ Set.range g)
    (hint : ∀ x y, iν x = g y → x ∈ Set.range jν)
    {w₁ : MvPolynomial μ ℚ} {u₀ : MvPolynomial lam ℚ}
    (h : MvPolynomial.rename iν (MvPolynomial.rename jν w₁) + MvPolynomial.rename g u₀ =
      MvPolynomial.rename g (MvPolynomial.rename k w₁ + u₀))
    (M₁ : GradedFactorization ν n (MvPolynomial.rename jν w₁))
    {M₀ M₀' : GradedFactorization lam n u₀} (ψ : M₀ ⟶ M₀') :
    (restrictFunctor g hg n _).map ((ofEqFunctor h).map
        (GradedFactorization.tensorMap (𝟙 ((renameFunctor iν n _).obj M₁))
          ((renameFunctor g n u₀).map ψ))) ≫
        (glueIso jν iν g k hjν hiν hg hsq hcov hint h M₁ M₀').hom =
      (glueIso jν iν g k hjν hiν hg hsq hcov hint h M₁ M₀).hom ≫
        GradedFactorization.tensorMap (𝟙 ((renameFunctor k n w₁).obj (M₁.restrict jν hjν))) ψ := by
  have key : (glueIso jν iν g k hjν hiν hg hsq hcov hint h M₁ M₀).inv ≫
        (restrictFunctor g hg n _).map ((ofEqFunctor h).map
          (GradedFactorization.tensorMap (𝟙 ((renameFunctor iν n _).obj M₁))
            ((renameFunctor g n u₀).map ψ))) =
      GradedFactorization.tensorMap (𝟙 ((renameFunctor k n w₁).obj (M₁.restrict jν hjν))) ψ ≫
        (glueIso jν iν g k hjν hiν hg hsq hcov hint h M₁ M₀').inv :=
    GradedFactorization.hom_ext_apply fun z =>
      (glueAddHom_map (jν := jν) (iν := iν) (g := g) (G := M₁.Gen) M₀.basis M₀'.basis
        LinearMap.id LinearMap.id (fun _ => rfl) ψ.1 z).symm
  exact (Iso.inv_comp_eq _).1 ((Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv _).1 key))

end Glue

end MatrixFactorization
