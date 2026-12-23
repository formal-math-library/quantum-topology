/-
Shapiro's lemma for the coefficients `R[π/S][t^{±1}]` of the twisted Alexander modules.
-/
import Canon.Lemmas.Links3.TwistedHomology.Shapiro
import Canon.TwistedAlexander.Basic

/-!
# Chains with coefficients in the Laurent polynomials on the cosets of a subgroup

Let `π` be a group, `S` a subgroup, `φ` a homomorphism from `π` to the integers and `R` a
commutative ring.  The map from the chains of a simplicial `π`-set with the action of `S` and
coefficients in `R[t^{±1}]`, on which `s` acts by `t^{φ(s)}`, to its chains with coefficients in
`R[π/S][t^{±1}]` that sends the class of `x ⊗ p` to the class of `x ⊗ p S` is an isomorphism. -/

open CategoryTheory Opposite Simplicial
open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace Published3.TwistedHomology

variable {π : Type} [Group π] (S : Subgroup π) (φ : π →* Multiplicative ℤ) (R : Type) [CommRing R]

/-- The Laurent polynomials over `R`, on which an element `s` of the subgroup `S` acts by
`t^{φ(s)}`. -/
abbrev subgroupCoefficients : Rep.{0} R[T;T⁻¹] S :=
  Rep.of (TwistedAlexanderB.coefficientRep (φ.comp S.subtype) (Representation.trivial R S R))

/-- The module `R[π/S][t^{±1}]`, on which `g` acts by `p ⊗ c ↦ t^{φ(g)} p ⊗ g c`. -/
abbrev cosetCoefficients : Rep.{0} R[T;T⁻¹] π :=
  Rep.of (TwistedAlexanderB.coefficientRep φ (Representation.ofMulAction R π (π ⧸ S)))

/-- The representation `α ⊗ φ` on pure tensors: `g (p ⊗ v) = t^{φ(g)} p ⊗ g v`. -/
theorem coefficientRep_tmul {V : Type} [AddCommGroup V] [Module R V] (α : Representation R π V)
    (g : π) (p : R[T;T⁻¹]) (v : V) :
    TwistedAlexanderB.coefficientRep φ α g (p ⊗ₜ[R] v) =
      ((LaurentPolynomial.T (φ g).toAdd : R[T;T⁻¹]) * p) ⊗ₜ[R] α g v :=
  rfl

/-- The inclusion of the Laurent polynomials as the multiples of the coset `S`. -/
def cosetInclusion :
    subgroupCoefficients S φ R ⟶ Rep.res S.subtype (cosetCoefficients S φ R) :=
  Rep.ofHom ⟨(MonoidAlgebra.lsingle (R := R) ((1 : π) : π ⧸ S)).baseChange R[T;T⁻¹], fun s => by
    refine TensorProduct.AlgebraTensorModule.ext fun p r => ?_
    have h : (s : π) • ((1 : π) : π ⧸ S) = ((1 : π) : π ⧸ S) := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq]
      simp
    change _ = TwistedAlexanderB.coefficientRep φ (Representation.ofMulAction R π (π ⧸ S)) s
      (p ⊗ₜ[R] MonoidAlgebra.single ((1 : π) : π ⧸ S) r)
    rw [coefficientRep_tmul, Representation.ofMulAction_single, h]
    rfl⟩

/-- The basis of `R[π/S][t^{±1}]` over the Laurent polynomials that consists of the cosets. -/
def cosetBasis : Module.Basis (π ⧸ S) R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] MonoidAlgebra R (π ⧸ S)) :=
  (Module.Basis.ofRepr (MonoidAlgebra.coeffLinearEquiv R)).baseChange R[T;T⁻¹]

/-- The basis element of a coset `c` is `1 ⊗ c`. -/
theorem cosetBasis_apply (c : π ⧸ S) :
    cosetBasis S R c = (1 : R[T;T⁻¹]) ⊗ₜ[R] MonoidAlgebra.single c (1 : R) := by
  rw [cosetBasis, Module.Basis.baseChange_apply]
  rfl

variable (L : SimplicialObject (Action Type π))

/-- The inverse of the map from the chains of `L` with the action of `S` to the chains with
coefficients in the cosets: the class of `x ⊗ g S` goes to the class of `g⁻¹ x ⊗ t^{-φ(g)}`. -/
def cosetInverse (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) :
    R[T;T⁻¹] ⊗[R] MonoidAlgebra R (π ⧸ S) →ₗ[R[T;T⁻¹]]
      (twistedChains (subgroupCoefficients S φ R) (L ⋙ Action.res Type S.subtype)).X n :=
  (cosetBasis S R).constr R[T;T⁻¹] fun c =>
    (LaurentPolynomial.T (-(φ c.out).toAdd) : R[T;T⁻¹]) •
      twistedChain (subgroupCoefficients S φ R) (L ⋙ Action.res Type S.subtype) n
        ((L.obj (op ⦋n⦌)).ρ c.out⁻¹ x) (1 ⊗ₜ[R] 1)

/-- In the chains of `L` with the action of `S` the class of `s⁻¹ x ⊗ 1` is the class of
`x ⊗ t^{φ(s)}`. -/
theorem twistedChain_subgroup_inv_smul (n : ℕ) (s : S) (x : (L.obj (op ⦋n⦌)).V) :
    twistedChain (subgroupCoefficients S φ R) (L ⋙ Action.res Type S.subtype) n
        ((L.obj (op ⦋n⦌)).ρ (s : π)⁻¹ x) (1 ⊗ₜ[R] 1) =
      (LaurentPolynomial.T (φ s).toAdd : R[T;T⁻¹]) •
        twistedChain (subgroupCoefficients S φ R) (L ⋙ Action.res Type S.subtype) n x
          (1 ⊗ₜ[R] 1) := by
  rw [← map_smul]
  refine (twistedChain_smul (A := subgroupCoefficients S φ R)
    (L := L ⋙ Action.res Type S.subtype) s _ _).symm.trans ?_
  exact congrArg (fun y => twistedChain (subgroupCoefficients S φ R)
    (L ⋙ Action.res Type S.subtype) n y _) (Action.ρ_self_inv_apply (s : π) x)

/-- The value of the inverse map on a coset, for any representative of it. -/
theorem cosetInverse_apply (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (g : π) :
    cosetInverse S φ R L n x (1 ⊗ₜ[R] MonoidAlgebra.single (g : π ⧸ S) 1) =
      (LaurentPolynomial.T (-(φ g).toAdd) : R[T;T⁻¹]) •
        twistedChain (subgroupCoefficients S φ R) (L ⋙ Action.res Type S.subtype) n
          ((L.obj (op ⦋n⦌)).ρ g⁻¹ x) (1 ⊗ₜ[R] 1) := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul S g
  have hx : (L.obj (op ⦋n⦌)).ρ (g * s)⁻¹ x =
      (L.obj (op ⦋n⦌)).ρ (s : π)⁻¹ ((L.obj (op ⦋n⦌)).ρ g⁻¹ x) := by
    rw [mul_inv_rev, map_mul]
    rfl
  rw [← cosetBasis_apply, cosetInverse, Module.Basis.constr_basis, hs, hx,
    twistedChain_subgroup_inv_smul, smul_smul, ← LaurentPolynomial.T_add, map_mul, toAdd_mul]
  rw [show -((φ g).toAdd + (φ (s : π)).toAdd) + (φ (s : π)).toAdd = -(φ g).toAdd by ring]

/-- The value of the inverse map does not change when `h` acts on the simplex and on the
coefficient. -/
theorem cosetInverse_smul (n : ℕ) (h : π) (x : (L.obj (op ⦋n⦌)).V)
    (v : R[T;T⁻¹] ⊗[R] MonoidAlgebra R (π ⧸ S)) :
    cosetInverse S φ R L n ((L.obj (op ⦋n⦌)).ρ h x) ((cosetCoefficients S φ R).ρ h v) =
      cosetInverse S φ R L n x v := by
  refine LinearMap.congr_fun (f := cosetInverse S φ R L n ((L.obj (op ⦋n⦌)).ρ h x) ∘ₗ
    (cosetCoefficients S φ R).ρ h) (g := cosetInverse S φ R L n x) ?_ v
  refine (cosetBasis S R).ext fun c => ?_
  induction c using QuotientGroup.induction_on with
  | H g =>
  have h1 : (cosetCoefficients S φ R).ρ h (1 ⊗ₜ[R] MonoidAlgebra.single (g : π ⧸ S) 1) =
      (LaurentPolynomial.T (φ h).toAdd : R[T;T⁻¹]) •
        (1 ⊗ₜ[R] MonoidAlgebra.single ((h * g : π) : π ⧸ S) 1) := by
    refine (coefficientRep_tmul φ R (Representation.ofMulAction R π (π ⧸ S)) h 1 _).trans ?_
    rw [Representation.ofMulAction_single]
    rfl
  have h2 : (L.obj (op ⦋n⦌)).ρ (h * g)⁻¹ ((L.obj (op ⦋n⦌)).ρ h x) =
      (L.obj (op ⦋n⦌)).ρ g⁻¹ x := by
    rw [mul_inv_rev, map_mul]
    exact congrArg ((L.obj (op ⦋n⦌)).ρ g⁻¹) (Action.ρ_inv_self_apply h x)
  rw [LinearMap.comp_apply, cosetBasis_apply, cosetInverse_apply, h1, map_smul, cosetInverse_apply,
    h2, smul_smul, ← LaurentPolynomial.T_add, map_mul, toAdd_mul]
  rw [show (φ h).toAdd + -((φ h).toAdd + (φ g).toAdd) = -(φ g).toAdd by ring]

/-- Every element of `R[t^{±1}] ⊗ R` is a multiple of `1 ⊗ 1`. -/
theorem exists_eq_smul_one_tmul_one (v : R[T;T⁻¹] ⊗[R] R) :
    ∃ p : R[T;T⁻¹], v = p • ((1 : R[T;T⁻¹]) ⊗ₜ[R] (1 : R)) := by
  refine ⟨TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹] v, ?_⟩
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact ((TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]).symm_apply_apply v).symm

/-- The inclusion of the coefficients sends `p (1 ⊗ 1)` to `p` times the coset `S`. -/
theorem cosetInclusion_hom_smul (p : R[T;T⁻¹]) :
    (cosetInclusion S φ R).hom (p • ((1 : R[T;T⁻¹]) ⊗ₜ[R] (1 : R))) =
      p • ((1 : R[T;T⁻¹]) ⊗ₜ[R] MonoidAlgebra.single ((1 : π) : π ⧸ S) (1 : R)) :=
  rfl

/-- The inverse map at the image of a coefficient is the class with that coefficient. -/
theorem cosetInverse_cosetInclusion (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (v : R[T;T⁻¹] ⊗[R] R) :
    cosetInverse S φ R L n x ((cosetInclusion S φ R).hom v) =
      twistedChain (subgroupCoefficients S φ R) (L ⋙ Action.res Type S.subtype) n x v := by
  obtain ⟨p, rfl⟩ := exists_eq_smul_one_tmul_one R v
  have hx : (L.obj (op ⦋n⦌)).ρ 1 x = x := by
    rw [map_one]
    rfl
  rw [cosetInclusion_hom_smul, map_smul, map_smul, cosetInverse_apply, inv_one, hx, φ.map_one,
    toAdd_one, neg_zero, LaurentPolynomial.T_zero, one_smul]

/-- The class of `g⁻¹ x ⊗ t^{-φ(g)} S` is the class of `x ⊗ g S`. -/
theorem twistedChain_coset_inv_smul (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (g : π) :
    (LaurentPolynomial.T (-(φ g).toAdd) : R[T;T⁻¹]) •
        twistedChain (cosetCoefficients S φ R) L n ((L.obj (op ⦋n⦌)).ρ g⁻¹ x)
          (1 ⊗ₜ[R] MonoidAlgebra.single ((1 : π) : π ⧸ S) 1) =
      twistedChain (cosetCoefficients S φ R) L n x
        (1 ⊗ₜ[R] MonoidAlgebra.single (g : π ⧸ S) 1) := by
  rw [← twistedChain_smul g⁻¹ x, ← map_smul]
  congr 1
  refine Eq.trans ?_ (coefficientRep_tmul φ R (Representation.ofMulAction R π (π ⧸ S)) g⁻¹ 1
    (MonoidAlgebra.single (g : π ⧸ S) 1)).symm
  rw [Representation.ofMulAction_single, TensorProduct.smul_tmul', map_inv, toAdd_inv, smul_eq_mul,
    MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel]

/-- **Shapiro's lemma** for the coefficients `R[π/S][t^{±1}]`: the map from the chains of `L` with
the action of `S` and coefficients in the Laurent polynomials to the chains of `L` with coefficients
in `R[π/S][t^{±1}]` is an isomorphism. -/
theorem isIso_twistedChainsMap_cosetInclusion :
    IsIso (twistedChainsMap S.subtype (𝟙 (L ⋙ Action.res Type S.subtype))
      (cosetInclusion S φ R)) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => ?_
  refine isIso_of_twistedChain_inverse _
    (twistedChainsLift (cosetInverse S φ R L n) (cosetInverse_smul S φ R L n)) (fun x v => ?_)
    (fun x v => ?_)
  · refine (congrArg _ (twistedChainsMap_f_twistedChain _ _ _ n x v)).trans ?_
    exact (twistedChainsLift_twistedChain _ _ _ _).trans (cosetInverse_cosetInclusion S φ R L n x v)
  · rw [twistedChainsLift_twistedChain]
    refine LinearMap.congr_fun (f := ((twistedChainsMap S.subtype
      (𝟙 (L ⋙ Action.res Type S.subtype)) (cosetInclusion S φ R)).f n).hom ∘ₗ
      cosetInverse S φ R L n x) (g := twistedChain (cosetCoefficients S φ R) L n x) ?_ v
    refine (cosetBasis S R).ext fun c => ?_
    induction c using QuotientGroup.induction_on with
    | H g =>
    rw [LinearMap.comp_apply, cosetBasis_apply, cosetInverse_apply, map_smul,
      ← twistedChain_coset_inv_smul]
    exact congrArg (fun z => (LaurentPolynomial.T (-(φ g).toAdd) : R[T;T⁻¹]) • z)
      (twistedChainsMap_f_twistedChain _ _ _ n _ _)

end Published3.TwistedHomology

end
