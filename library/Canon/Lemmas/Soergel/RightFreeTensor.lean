import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Canon.Lemmas.Soergel.RightFree
import Canon.Lemmas.Soergel.Bridge

/-!
# Tensor products of complexes that are free on the right

If a complex `M` of graded bimodules over `R = k[x_1, …, x_n]` is free as a right module, with
underlying module `W[y_1, …, y_n]`, then for every complex `N` the tensor product `M ⊗ N` over
`R` is `W ⊗ N` as a right module: the element `(w y ^ α) ⊗ x` corresponds to `w ⊗ x ^ α x`.
Hence the tensor product of two complexes that are free on the right is free on the right.

## Main results

* `Soergel.BimoduleComplex.rightFreeTensorEquiv`: the isomorphism `M ⊗ N ≅ W ⊗ N` of modules
  over the ground ring, for `M` free on the right with coefficients `W`, and
  `Soergel.BimoduleComplex.rightFreeTensorEquiv_xr`: it commutes with the right multiplications.
* `Soergel.BimoduleComplex.RightFree.tensor`: the tensor product of two complexes that are free
  on the right is free on the right.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The left action of a polynomial commutes with the right multiplication by a variable. -/
theorem lact_xr (N : BimoduleComplex k n) (p : MvPolynomial (Fin n) k) (q : Fin n)
    (x : N.carrier) : lact N p (N.xr q x) = N.xr q (lact N p x) := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C c => rw [lact_C, lact_C, map_smul]
  | add p p' hp hp' =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hp']
  | mul_X p i hp => rw [lact_mul_X, lact_mul_X, N.xl_xr_comm_apply, hp]

section RightFreeBasis

variable {W : Type} [AddCommGroup W] [Module k W] (M : BimoduleComplex k n)
  (e : M.carrier ≃ₗ[k] ((Fin n →₀ ℕ) →₀ W))
  (he : ∀ q x, e (M.xr q x) = Finsupp.lmapDomain W k (fun α => α + Finsupp.single q 1) (e x))

include he in
/-- In a complex that is free on the right, the right action of a power of a variable raises the
exponent of this variable. -/
theorem RightFree.apply_xr_pow (q : Fin n) (b : ℕ) (x : M.carrier) :
    e ((M.xr q ^ b) x) = Finsupp.lmapDomain W k (fun α => α + Finsupp.single q b) (e x) := by
  induction b with
  | zero =>
    rw [pow_zero, Module.End.one_apply, Finsupp.lmapDomain_apply]
    simp only [Finsupp.single_zero, add_zero]
    exact Finsupp.mapDomain_id.symm
  | succ b ih =>
    rw [pow_succ', Module.End.mul_apply, he, ih, Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    congr 1
    funext α
    simp [Finsupp.single_add, add_assoc]

include he in
/-- In a complex that is free on the right, the right action of a monomial raises the
exponents by those of the monomial. -/
theorem RightFree.apply_ract_monomial (α : Fin n →₀ ℕ) (x : M.carrier) :
    e (ract M (MvPolynomial.monomial α 1) x) =
      Finsupp.lmapDomain W k (fun β => β + α) (e x) := by
  induction α using Finsupp.induction generalizing x with
  | zero =>
    have h : (MvPolynomial.monomial (0 : Fin n →₀ ℕ)) (1 : k) = 1 := rfl
    rw [h, map_one, Module.End.one_apply, Finsupp.lmapDomain_apply]
    simp only [add_zero]
    exact Finsupp.mapDomain_id.symm
  | single_add a b f _ _ ih =>
    have h : (MvPolynomial.monomial (Finsupp.single a b + f)) (1 : k) =
        MvPolynomial.X a ^ b * MvPolynomial.monomial f 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    have hX : ract M (MvPolynomial.X a) = M.xr a := polyAct_X M.xr M.xr_comm a
    rw [h, map_mul, map_pow, hX, Module.End.mul_apply, RightFree.apply_xr_pow M e he, ih,
      Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
      ← Finsupp.mapDomain_comp]
    congr 1
    funext β
    show β + f + Finsupp.single a b = β + (Finsupp.single a b + f)
    abel

end RightFreeBasis

section TensorBasis

variable {W : Type} [AddCommGroup W] [Module k W] (M N : BimoduleComplex k n)
  (e : M.carrier ≃ₗ[k] ((Fin n →₀ ℕ) →₀ W))

/-- The bilinear map `(w y ^ α, x) ↦ w ⊗ x ^ α x` from polynomials with coefficients in `W` and a
complex `N` to `W ⊗ N`. -/
def rightFreeTensorAux :
    ((Fin n →₀ ℕ) →₀ W) →ₗ[k] N.carrier →ₗ[k] W ⊗[k] N.carrier :=
  Finsupp.lsum k fun α =>
    (TensorProduct.mk k W N.carrier).compl₂ (lact N (MvPolynomial.monomial α 1))

/-- The value of the bilinear map on a monomial. -/
theorem rightFreeTensorAux_single (α : Fin n →₀ ℕ) (w : W) (x : N.carrier) :
    rightFreeTensorAux N (Finsupp.single α w) x = w ⊗ₜ[k] lact N (MvPolynomial.monomial α 1) x := by
  simp [rightFreeTensorAux]

/-- Raising the exponent of a variable in the first argument is the left multiplication by this
variable in the second argument. -/
theorem rightFreeTensorAux_lmapDomain (q : Fin n) (p : (Fin n →₀ ℕ) →₀ W) (x : N.carrier) :
    rightFreeTensorAux N (Finsupp.lmapDomain W k (fun α => α + Finsupp.single q 1) p) x =
      rightFreeTensorAux N p (N.xl q x) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p p' hp hp' => simp only [map_add, LinearMap.add_apply, hp, hp']
  | single α w =>
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, rightFreeTensorAux_single,
      rightFreeTensorAux_single, MvPolynomial.monomial_add_single, pow_one, lact_mul_X]

/-- The right multiplication by a variable on the second argument passes to `W ⊗ N`. -/
theorem rightFreeTensorAux_xr (q : Fin n) (p : (Fin n →₀ ℕ) →₀ W) (x : N.carrier) :
    rightFreeTensorAux N p (N.xr q x) =
      LinearMap.lTensor W (N.xr q) (rightFreeTensorAux N p x) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p p' hp hp' => simp only [map_add, LinearMap.add_apply, hp, hp']
  | single α w =>
    rw [rightFreeTensorAux_single, rightFreeTensorAux_single, lact_xr, LinearMap.lTensor_tmul]

variable (he : ∀ q x, e (M.xr q x) =
  Finsupp.lmapDomain W k (fun α => α + Finsupp.single q 1) (e x))

include he in
/-- The bilinear map `(m, x) ↦ rightFreeTensorAux N (e m) x` is balanced for the variables. -/
theorem rightFreeTensorAux_balanced (i : Fin n) (m : M.carrier) (x : N.carrier) :
    (rightFreeTensorAux N).comp e.toLinearMap (M.xr i m) x =
      (rightFreeTensorAux N).comp e.toLinearMap m (N.xl i x) := by
  show rightFreeTensorAux N (e (M.xr i m)) x = rightFreeTensorAux N (e m) (N.xl i x)
  rw [he, rightFreeTensorAux_lmapDomain]

/-- For a complex `M` that is free on the right with coefficients `W`, the map
`M ⊗ N → W ⊗ N` over the polynomial ring that sends `(w y ^ α) ⊗ x` to `w ⊗ x ^ α x`. -/
def rightFreeTensorHom : (M.tensor N).carrier →ₗ[k] W ⊗[k] N.carrier :=
  tensorLift M N ((rightFreeTensorAux N).comp e.toLinearMap)
    (rightFreeTensorAux_balanced M N e he)

/-- The value of the comparison map on a pure tensor. -/
theorem rightFreeTensorHom_tmul (m : M.carrier) (x : N.carrier) :
    rightFreeTensorHom M N e he (tmul M N m x) = rightFreeTensorAux N (e m) x :=
  rfl

/-- The inverse comparison map `W ⊗ N → M ⊗ N`, sending `w ⊗ x` to `w ⊗ x`. -/
def rightFreeTensorInv : W ⊗[k] N.carrier →ₗ[k] (M.tensor N).carrier :=
  TensorProduct.lift ((tmulₗ M N).comp (e.symm.toLinearMap.comp (Finsupp.lsingle 0)))

/-- The value of the inverse comparison map on a pure tensor. -/
theorem rightFreeTensorInv_tmul (w : W) (x : N.carrier) :
    rightFreeTensorInv M N e (w ⊗ₜ[k] x) = tmul M N (e.symm (Finsupp.single 0 w)) x :=
  rfl

/-- For a complex `M` that is free on the right with coefficients `W`, the tensor product
`M ⊗ N` over the polynomial ring is `W ⊗ N`. -/
def rightFreeTensorEquiv : (M.tensor N).carrier ≃ₗ[k] W ⊗[k] N.carrier :=
  LinearEquiv.ofLinearMap (rightFreeTensorHom M N e he) (rightFreeTensorInv M N e)
    (TensorProduct.ext' fun w x => by
      rw [LinearMap.comp_apply, rightFreeTensorInv_tmul, rightFreeTensorHom_tmul,
        LinearEquiv.apply_symm_apply, rightFreeTensorAux_single]
      have h : (MvPolynomial.monomial (0 : Fin n →₀ ℕ)) (1 : k) = 1 := rfl
      rw [h, map_one]
      rfl)
    (tensor_ext M N fun m x => by
      rw [LinearMap.comp_apply, rightFreeTensorHom_tmul, LinearMap.id_apply]
      obtain ⟨p, rfl⟩ := e.symm.surjective m
      rw [LinearEquiv.apply_symm_apply]
      induction p using Finsupp.induction_linear with
      | zero => simp [zero_tmul]
      | add p p' hp hp' => simp only [map_add, LinearMap.add_apply, hp, hp', add_tmul]
      | single α w =>
        rw [rightFreeTensorAux_single, rightFreeTensorInv_tmul, ← ract_tmul]
        congr 1
        apply e.injective
        rw [RightFree.apply_ract_monomial M e he, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
          zero_add])

/-- The comparison isomorphism `M ⊗ N ≅ W ⊗ N` carries the right multiplication by a variable
to the right multiplication on the factor `N`. -/
theorem rightFreeTensorEquiv_xr (q : Fin n) (t : (M.tensor N).carrier) :
    rightFreeTensorEquiv M N e he ((M.tensor N).xr q t) =
      LinearMap.lTensor W (N.xr q) (rightFreeTensorEquiv M N e he t) := by
  induction t using tensor_induction with
  | tmul m x =>
    rw [tensor_xr_tmul]
    exact rightFreeTensorAux_xr N q (e m) x
  | add t t' ht ht' => rw [map_add, map_add, map_add, map_add, ht, ht']

end TensorBasis

/-- The isomorphism `W ⊗ (ι →₀ W') ≅ ι →₀ W ⊗ W'` carries a change of the index on the second
factor to the same change of the index. -/
theorem finsuppRight_lTensor_lmapDomain {W W' ι : Type} [AddCommGroup W] [Module k W]
    [AddCommGroup W'] [Module k W'] [DecidableEq ι] (f : ι → ι) (t : W ⊗[k] (ι →₀ W')) :
    TensorProduct.finsuppRight k k W W' ι (LinearMap.lTensor W (Finsupp.lmapDomain W' k f) t) =
      Finsupp.lmapDomain (W ⊗[k] W') k f (TensorProduct.finsuppRight k k W W' ι t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul w p =>
    induction p using Finsupp.induction_linear with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add p p' hp hp' => simp only [TensorProduct.tmul_add, map_add, hp, hp']
    | single a w' =>
      simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The tensor product of two complexes that are free on the right is free on the right. -/
theorem RightFree.tensor {M N : BimoduleComplex k n} (hM : M.RightFree) (hN : N.RightFree) :
    (M.tensor N).RightFree := by
  classical
  obtain ⟨W, _, _, e, he⟩ := hM
  obtain ⟨W', _, _, e', he'⟩ := hN
  refine ⟨W ⊗[k] W', inferInstance, inferInstance,
    (rightFreeTensorEquiv M N e he).trans
      ((TensorProduct.congr (LinearEquiv.refl k W) e').trans
        (TensorProduct.finsuppRight k k W W' (Fin n →₀ ℕ))), fun q t => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, rightFreeTensorEquiv_xr,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← finsuppRight_lTensor_lmapDomain]
  congr 1
  generalize rightFreeTensorEquiv M N e he t = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, hu, hu']
  | tmul w x =>
    rw [LinearMap.lTensor_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
      LinearMap.lTensor_tmul, LinearEquiv.refl_apply, he']

end BimoduleComplex

end Soergel
