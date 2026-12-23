import Canon.Lemmas.MatrixFactorization.DirectSumFunctor
import Canon.Lemmas.MatrixFactorization.Glue

/-!
# Gluing commutes with the parity shift

The shift `⟨1⟩` of graded factorizations commutes with base change, with the restriction of the
variables, with the change of the potential along an equality, and with the tensor product in
its first factor: in each case the identity of the underlying modules is an isomorphism, natural
in the factorization.  Hence the gluing of a complex of factorizations over the interface
variables to a complex over the outside variables commutes with the shift, up to equivalence of
complexes.

## Main definitions and results

* `MatrixFactorization.GradedFactorization.shiftTensorIso`: `(M ⊗ N)⟨1⟩ ≅ M⟨1⟩ ⊗ N`.
* `MatrixFactorization.shiftFunctorCompBaseChangeFunctorIso`,
  `MatrixFactorization.shiftFunctorCompOfEqFunctorCompRestrictFunctorIso`: the shift commutes
  with base change, and with the change of the potential followed by restriction.
* `MatrixFactorization.complexEquiv_glueComplex_shift`: gluing commutes with the shift.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι κ : Type} {n : ℕ}

/-- The map induced after a change of variables by the negative of a linear map is the negative
of the induced map. -/
theorem baseChangeLinearMap_neg {ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ} {M N : Type}
    [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] [AddCommGroup N] [Module (MvPolynomial ι ℚ) N]
    {G H : Type} {b : Module.Basis G (MvPolynomial ι ℚ) M}
    {c : Module.Basis H (MvPolynomial ι ℚ) N} (h : M →ₗ[MvPolynomial ι ℚ] N) :
    baseChangeLinearMap ψ b c (-h) = -baseChangeLinearMap ψ b c h := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    LinearMap.neg_apply]
  rw [baseChangeLinearMap_single, baseChangeLinearMap_single, LinearMap.neg_apply, map_neg]

namespace GradedFactorization

section

variable {w w₁ w₂ : MvPolynomial ι ℚ}

/-- The parity operator of the shift of a factorization is the negative of its parity
operator. -/
theorem sign_shift (M : GradedFactorization ι n w) (x : M.carrier) :
    M.shift.sign x = -M.sign x := by
  have h : M.shift.sign = -M.sign := by
    refine M.basis.ext fun g => ?_
    refine (sign_basis M.shift g).trans ?_
    show paritySign (M.parity g + 1) • M.basis g = -(M.sign (M.basis g))
    rw [sign_basis, paritySign_add_one, neg_smul]
  exact LinearMap.congr_fun h x

/-- The differential of the tensor product with the first factor shifted is the negative of the
differential of the tensor product. -/
theorem shift_tensor_d_apply (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    (x : (M.tensor N).carrier) : (M.shift.tensor N).d x = -(M.tensor N).d x := by
  have h : (M.shift.tensor N).d = -(M.tensor N).d := by
    refine TensorProduct.ext' fun (x : M.carrier) (y : N.carrier) => ?_
    have key : ∀ s : M.carrier, s = -M.sign x →
        (-M.d x) ⊗ₜ[MvPolynomial ι ℚ] y + s ⊗ₜ[MvPolynomial ι ℚ] N.d y
          = -(M.d x ⊗ₜ[MvPolynomial ι ℚ] y + M.sign x ⊗ₜ[MvPolynomial ι ℚ] N.d y) := by
      rintro s rfl
      rw [TensorProduct.neg_tmul, TensorProduct.neg_tmul, neg_add]
    exact key _ (sign_shift M x)
  exact LinearMap.congr_fun h x

/-- The shift of a tensor product is the tensor product with the first factor shifted: the
isomorphism is the identity of the underlying modules. -/
noncomputable def shiftTensorIso (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) : (M.tensor N).shift ≅ M.shift.tensor N :=
  isoOfBasisEquiv (M := (M.tensor N).shift) (N := M.shift.tensor N) LinearMap.id (Equiv.refl _)
    (fun _ => rfl) (fun _ => add_right_comm _ _ _) (fun _ => rfl)
    (fun x => (shift_tensor_d_apply M N x).symm)

/-- Base change commutes with the shift: the isomorphism is the identity of the underlying
modules. -/
noncomputable def shiftBaseChangeIso (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
    (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2) (M : GradedFactorization ι n w) :
    M.shift.baseChange ψ hψ ≅ (M.baseChange ψ hψ).shift :=
  isoOfBasisEquiv (M := M.shift.baseChange ψ hψ) (N := (M.baseChange ψ hψ).shift) LinearMap.id
    (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => LinearMap.congr_fun (baseChangeLinearMap_neg M.d) x)

end

/-- Restriction of the variables commutes with the shift: the isomorphism is the identity of the
underlying modules. -/
noncomputable def shiftRestrictIso (f : κ → ι) (hf : Function.Injective f) {w : MvPolynomial κ ℚ}
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) :
    M.shift.restrict f hf ≅ (M.restrict f hf).shift :=
  isoOfBasisEquiv (M := M.shift.restrict f hf) (N := (M.restrict f hf).shift) LinearMap.id
    (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end GradedFactorization

open GradedFactorization

/-- The shift commutes with base change, naturally in the factorization. -/
noncomputable def shiftFunctorCompBaseChangeFunctorIso
    (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ) (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2)
    (n : ℕ) (w : MvPolynomial ι ℚ) :
    shiftFunctor ι n w ⋙ baseChangeFunctor ψ hψ n w ≅
      baseChangeFunctor ψ hψ n w ⋙ shiftFunctor κ n (ψ w) :=
  NatIso.ofComponents (fun M => M.shiftBaseChangeIso ψ hψ)
    (fun _ => hom_ext_apply fun _ => rfl)

/-- The shift commutes with the change of the potential along an equality followed by the
restriction of the variables, naturally in the factorization. -/
noncomputable def shiftFunctorCompOfEqFunctorCompRestrictFunctorIso {lam : Type} (f : κ → lam)
    (hf : Function.Injective f) {u : MvPolynomial lam ℚ} {w : MvPolynomial κ ℚ}
    (h : u = MvPolynomial.rename f w) :
    shiftFunctor lam n u ⋙ ofEqFunctor h ⋙ restrictFunctor f hf n w ≅
      (ofEqFunctor h ⋙ restrictFunctor f hf n w) ⋙ shiftFunctor κ n w :=
  NatIso.ofComponents (fun M => (M.ofEq h).shiftRestrictIso f hf)
    (fun _ => hom_ext_apply fun _ => rfl)

/-- The change of the potential followed by the restriction of the variables commutes with the
parity shift of complexes. -/
theorem complexEquiv_ofEq_restrict_shift {lam : Type} {f : κ → lam} (hf : Function.Injective f)
    {u : MvPolynomial lam ℚ} {w : MvPolynomial κ ℚ} (h : u = MvPolynomial.rename f w)
    (Z : CochainComplex (GradedFactorization lam n u) ℤ) :
    ComplexEquiv
      (((ofEqFunctor h ⋙ restrictFunctor f hf n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((shiftFunctor lam n u).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z))
      (((shiftFunctor κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ofEqFunctor h ⋙ restrictFunctor f hf n w).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj Z)) :=
  ComplexEquiv.of_iso
    ((NatIso.mapHomologicalComplex (shiftFunctorCompOfEqFunctorCompRestrictFunctorIso f hf h)
      (ComplexShape.up ℤ)).app Z)

/-- Renaming the variables commutes with the parity shift of complexes. -/
theorem complexEquiv_rename_shift {lam : Type} (k : κ → lam) {w : MvPolynomial κ ℚ}
    (Y : CochainComplex (GradedFactorization κ n w) ℤ) :
    ComplexEquiv
      (((renameFunctor k n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((shiftFunctor κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y))
      (((shiftFunctor lam n _).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((renameFunctor k n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)) :=
  ComplexEquiv.of_iso ((NatIso.mapHomologicalComplex
    (shiftFunctorCompBaseChangeFunctorIso (MvPolynomial.rename k) (hasDegree_rename_X k) n w)
    (ComplexShape.up ℤ)).app Y)

/-- The tensor product of complexes with the first factor shifted is the shifted tensor
product. -/
theorem complexEquiv_tensorComplex_shift {w₁ w₂ : MvPolynomial ι ℚ}
    (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) :
    ComplexEquiv
      (tensorComplex (((shiftFunctor ι n w₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) Y)
      (((shiftFunctor ι n (w₁ + w₂)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (tensorComplex X Y)) := by
  obtain ⟨e⟩ := nonempty_iso_map_tensorComplex (shiftFunctor ι n (w₁ + w₂))
    (preservesDirectSums_shiftFunctor _) X Y
    (((shiftFunctor ι n w₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) Y
    (fun i j => shiftTensorIso _ _) (fun i j => hom_ext_apply fun _ => rfl)
    (fun i j => hom_ext_apply fun _ => rfl)
  exact ComplexEquiv.of_iso e.symm

/-- Gluing commutes with the parity shift, up to isomorphism. -/
theorem complexEquiv_glueComplex_shift {μ lam : Type} (k : μ → lam) (f₀ : κ → lam)
    (hf₀ : Function.Injective f₀) {w₁ : MvPolynomial μ ℚ} {u₀ : MvPolynomial lam ℚ}
    {w : MvPolynomial κ ℚ} (X₀ : CochainComplex (GradedFactorization lam n u₀) ℤ)
    (hB : MvPolynomial.rename k w₁ + u₀ = MvPolynomial.rename f₀ w)
    (Y : CochainComplex (GradedFactorization μ n w₁) ℤ) :
    ComplexEquiv
      (glueComplex k f₀ hf₀ X₀ hB
        (((shiftFunctor μ n w₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y))
      (((shiftFunctor κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (glueComplex k f₀ hf₀ X₀ hB Y)) := by
  unfold glueComplex
  refine (ComplexEquiv.ofEq_restrict hf₀ hB ?_).trans
    (complexEquiv_ofEq_restrict_shift hf₀ hB _)
  refine ComplexEquiv.trans ?_ (complexEquiv_tensorComplex_shift _ X₀)
  exact (complexEquiv_rename_shift k Y).tensorComplex (ComplexEquiv.refl X₀)

end MatrixFactorization
