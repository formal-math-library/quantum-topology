/-
The unit of the tensor product of graded factorizations.
-/
import Canon.Lemmas.MatrixFactorization.TensorIso

/-!
# The unit of the tensor product of graded factorizations

The polynomial ring, in even parity and degree `0` and with zero differential, is a unit for the
tensor product of graded factorizations, on either side and up to natural isomorphisms.

## Main definitions

* `MatrixFactorization.GradedFactorization.tensorUnit`: the unit, a factorization of `0`.
* `MatrixFactorization.GradedFactorization.tensorLeftUnitor`, with
  `tensorLeftUnitor_hom_naturality`.
* `MatrixFactorization.GradedFactorization.tensorRightUnitor`, with
  `tensorRightUnitor_hom_naturality`.
-/

open CategoryTheory TensorProduct

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w w₁ : MvPolynomial ι ℚ}

variable (ι n) in
/-- The unit of the tensor product of graded factorizations: the polynomial ring in even parity
and degree `0`, with zero differential, a factorization of the zero potential. -/
noncomputable abbrev tensorUnit : GradedFactorization ι n 0 :=
  zeroDifferential ι n Unit (fun _ => 0) fun _ => 0

/-- The parity operator of the unit is the identity. -/
theorem sign_tensorUnit (x : (tensorUnit ι n).carrier) : (tensorUnit ι n).sign x = x := by
  have key : (tensorUnit ι n).sign = LinearMap.id := by
    refine (tensorUnit ι n).basis.ext fun g => ?_
    rw [sign_basis]
    show paritySign 0 • (tensorUnit ι n).basis g = (tensorUnit ι n).basis g
    rw [show paritySign 0 = 1 from rfl, one_smul]
  rw [key]
  rfl

variable (ι n) in
/-- The coefficient of an element of the unit factorization, a polynomial. -/
noncomputable def unitCoeff : (tensorUnit ι n).carrier →ₗ[MvPolynomial ι ℚ] MvPolynomial ι ℚ :=
  Finsupp.lapply ()

variable (ι n) in
/-- The generator of the unit factorization. -/
noncomputable def unitOne : (tensorUnit ι n).carrier :=
  Finsupp.single () 1

/-- The generator of the unit factorization has coefficient `1`. -/
theorem unitCoeff_unitOne : unitCoeff ι n (unitOne ι n) = 1 :=
  Finsupp.single_eq_same

/-- An element of the unit factorization is its coefficient times the generator. -/
theorem unitCoeff_smul_unitOne (f : (tensorUnit ι n).carrier) :
    unitCoeff ι n f • unitOne ι n = f := by
  have key : ∀ f : Unit →₀ MvPolynomial ι ℚ,
      f () • Finsupp.single () (1 : MvPolynomial ι ℚ) = f := by
    intro f
    ext u
    simp
  exact key f

/-- The basis vector of the unit factorization is its generator. -/
theorem tensorUnit_basis (u : (tensorUnit ι n).Gen) : (tensorUnit ι n).basis u = unitOne ι n :=
  congrFun (Finsupp.coe_basisSingleOne (R := MvPolynomial ι ℚ)) u

/-- The differential of the unit factorization vanishes. -/
theorem tensorUnit_d (f : (tensorUnit ι n).carrier) : (tensorUnit ι n).d f = 0 :=
  rfl

/-- The linear equivalence `R ⊗ M ≃ M` underlying the left unitor, `f ⊗ m ↦ f • m`. -/
noncomputable def leftUnitorEquiv (M : GradedFactorization ι n w₁) :
    (tensorUnit ι n).carrier ⊗[MvPolynomial ι ℚ] M.carrier ≃ₗ[MvPolynomial ι ℚ] M.carrier :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.lsmul (MvPolynomial ι ℚ) M.carrier ∘ₗ unitCoeff ι n))
    (TensorProduct.mk (MvPolynomial ι ℚ) (tensorUnit ι n).carrier M.carrier (unitOne ι n))
    (LinearMap.ext fun m => by
      show unitCoeff ι n (unitOne ι n) • m = m
      rw [unitCoeff_unitOne, one_smul])
    (TensorProduct.ext' fun f m => by
      show unitOne ι n ⊗ₜ[MvPolynomial ι ℚ] (unitCoeff ι n f • m) = f ⊗ₜ[MvPolynomial ι ℚ] m
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', unitCoeff_smul_unitOne])

/-- The left unitor on a pure tensor. -/
theorem leftUnitorEquiv_tmul (M : GradedFactorization ι n w₁) (f : (tensorUnit ι n).carrier)
    (m : M.carrier) : leftUnitorEquiv M (f ⊗ₜ[MvPolynomial ι ℚ] m) = unitCoeff ι n f • m :=
  rfl

/-- The left unitor `R ⊗ M ≅ M` of the tensor product of graded factorizations.  Both sides are
seen as factorizations of a potential `w` equal to `0 + w₁` and to `w₁`. -/
noncomputable def tensorLeftUnitor (M : GradedFactorization ι n w₁) (h : 0 + w₁ = w)
    (h' : w₁ = w) :
    (ofEqFunctor h).obj ((tensorUnit ι n).tensor M) ≅ (ofEqFunctor h').obj M :=
  isoOfLinearEquiv (M := ((tensorUnit ι n).tensor M).ofEq h) (N := M.ofEq h') (leftUnitorEquiv M)
    (isGradedMap_of_apply_basis (b := ((tensorUnit ι n).tensor M).basis) (c := M.basis)
      (fun x => x.2)
      (fun x => by
        obtain ⟨u, g⟩ := x
        rw [tensor_basis, tensorUnit_basis]
        refine (leftUnitorEquiv_tmul M _ _).trans ?_
        rw [unitCoeff_unitOne, one_smul])
      (fun x => (zero_add _).symm) (fun x => (zero_add _).symm))
    (isGradedMap_of_apply_basis (b := M.basis) (c := ((tensorUnit ι n).tensor M).basis)
      (fun g => ((), g))
      (fun g => ((tensor_basis (tensorUnit ι n) M () g).trans
        (congrArg (fun x => x ⊗ₜ[MvPolynomial ι ℚ] M.basis g) (tensorUnit_basis ()))).symm)
      (fun x => zero_add _) (fun x => zero_add _))
    (fun t => by
      have key : (leftUnitorEquiv M).toLinearMap ∘ₗ ((tensorUnit ι n).tensor M).d
          = M.d ∘ₗ (leftUnitorEquiv M).toLinearMap := by
        refine TensorProduct.ext' fun f m => ?_
        show leftUnitorEquiv M (((tensorUnit ι n).tensor M).d (f ⊗ₜ[MvPolynomial ι ℚ] m))
          = M.d (leftUnitorEquiv M (f ⊗ₜ[MvPolynomial ι ℚ] m))
        have e1 : (tensorUnit ι n).d f ⊗ₜ[MvPolynomial ι ℚ] m
            + (tensorUnit ι n).sign f ⊗ₜ[MvPolynomial ι ℚ] M.d m
            = f ⊗ₜ[MvPolynomial ι ℚ] M.d m := by
          rw [sign_tensorUnit, tensorUnit_d, TensorProduct.zero_tmul, zero_add]
        have h1 : ((tensorUnit ι n).tensor M).d (f ⊗ₜ[MvPolynomial ι ℚ] m)
            = f ⊗ₜ[MvPolynomial ι ℚ] M.d m :=
          (tensor_d_tmul (tensorUnit ι n) M f m).trans e1
        rw [h1, leftUnitorEquiv_tmul, leftUnitorEquiv_tmul, map_smul]
      exact LinearMap.congr_fun key t)

/-- The left unitor is natural. -/
@[reassoc]
theorem tensorLeftUnitor_hom_naturality {M M' : GradedFactorization ι n w₁} (f : M ⟶ M')
    (h : 0 + w₁ = w) (h' : w₁ = w) :
    (ofEqFunctor h).map (tensorMap (𝟙 (tensorUnit ι n)) f) ≫ (tensorLeftUnitor M' h h').hom
      = (tensorLeftUnitor M h h').hom ≫ (ofEqFunctor h').map f := by
  refine Subtype.ext (TensorProduct.ext' fun x y => ?_)
  exact (map_smul f.1 (unitCoeff ι n x) y).symm

/-- The right unitor `M ⊗ R ≅ M` of the tensor product of graded factorizations: the braiding
followed by the left unitor.  Both sides are seen as factorizations of a potential `w` equal to
`w₁ + 0` and to `w₁`. -/
noncomputable def tensorRightUnitor (M : GradedFactorization ι n w₁) (h : w₁ + 0 = w)
    (h' : w₁ = w) :
    (ofEqFunctor h).obj (M.tensor (tensorUnit ι n)) ≅ (ofEqFunctor h').obj M :=
  tensorBraiding M (tensorUnit ι n) h ((zero_add w₁).trans h') ≪≫
    tensorLeftUnitor M ((zero_add w₁).trans h') h'

/-- The right unitor is natural. -/
@[reassoc]
theorem tensorRightUnitor_hom_naturality {M M' : GradedFactorization ι n w₁} (f : M ⟶ M')
    (h : w₁ + 0 = w) (h' : w₁ = w) :
    (ofEqFunctor h).map (tensorMap f (𝟙 (tensorUnit ι n))) ≫ (tensorRightUnitor M' h h').hom
      = (tensorRightUnitor M h h').hom ≫ (ofEqFunctor h').map f := by
  rw [tensorRightUnitor, tensorRightUnitor, Iso.trans_hom, Iso.trans_hom,
    tensorBraiding_hom_naturality_assoc, tensorLeftUnitor_hom_naturality, Category.assoc]

end GradedFactorization

end MatrixFactorization
