import Canon.Lemmas.Links3.Proofs.Soergel.RouquierModel
import Canon.Lemmas.Soergel.Cartan.Tensor
import Canon.Published3.Soergel.Demazure
import Canon.Published3.Soergel.ReflectionMorphisms

/-!
# Tensoring with the Rouquier complexes of a simple reflection

Let `s` be a simple reflection of a Cartan datum, over a field of characteristic zero.  The proofs
write the tensor products of a complex `X` of graded bimodules with Soergel's bimodule `B_s` and
with the Rouquier complexes of `s` and its inverse on pairs and triples of elements of `X`.  These
models are isomorphic to the official tensor products, and the isomorphism takes the maps between
`X` and the model of `B_s ⊗ X` to the official ones.

## Main results

* `isomorphic_CBfun`, `isomorphic_CFp`, `isomorphic_CFm`: the three models.
* `multiplicationMorphism_reflectionTensorEquiv`, `reflectionTensorEquiv_cfmMap`: the maps.
* `oddPartₗ_eq`: the coefficient of the root is the Demazure operator.
-/

noncomputable section

open MvPolynomial TensorProduct
open Soergel BimoduleComplex Published3.Soergel Published3.Links.RouquierModel

namespace Published3.Links.CartanModel

variable (k : Type) [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))
  (i : Fin n) (X : BimoduleComplex k n)

/-- **The coefficient of the root** in a polynomial is given by the official Demazure operator. -/
theorem oddPartₗ_eq (f : MvPolynomial (Fin n) k) :
    oddPartₗ k C i f = demazure k (C.rootRealization k) i f := by
  refine two_mul_rootPoly_cancel k (C.rootRealization k) i ?_
  have h : (2 : MvPolynomial (Fin n) k) * evenPart k C i f =
      f + rootReflection k (C.rootRealization k) i f := by
    change 2 * ((2⁻¹ : k) • (f + rootReflection k (C.rootRealization k) i f)) = _
    rw [mul_smul_comm, two_mul, ← two_smul k, inv_smul_smul₀ two_ne_zero]
  rw [two_mul_rootPoly_mul_demazure, rootPoly_rootRealization]
  change 2 * X i * oddPart k C i f = _
  linear_combination 2 * evenPart_add_X_mul_oddPart k C i f - h

/-- **The model of `B_s ⊗ X`** is isomorphic to the tensor product of the official bimodule of the
simple reflection with `X`. -/
theorem isomorphic_CBfun :
    Isomorphic (CBfun C i X) ((reflectionBimodule k (C.rootRealization k) i).tensor X) :=
  ⟨reflectionTensorEquiv k C i X, reflectionTensorEquiv_isBimodHom k C i X,
    reflectionTensorEquiv_d k C i X⟩

variable {X} in
omit [CharZero k] in
/-- The Rouquier complex of a single letter is that of the letter with a unit, which can be left
out. -/
private theorem isomorphic_tensor_regular (F : BimoduleComplex k n) :
    Isomorphic ((F.tensor (regular k n)).tensor X) (F.tensor X) :=
  Isomorphic.trans ⟨_, assocEquiv_isBimodHom F _ X, assocEquiv_d F _ X⟩
    (Isomorphic.tensor F ⟨(leftUnitEquiv X).symm, IsBimodHom.symm _ (leftUnitEquiv_isBimodHom X),
      fun m => by rw [LinearEquiv.symm_apply_eq, leftUnitEquiv_d, LinearEquiv.apply_symm_apply]⟩)

/-- **The model of `F_s ⊗ X`** is isomorphic to the tensor product of the official Rouquier complex
of the simple reflection with `X`. -/
theorem isomorphic_CFp :
    Isomorphic ((rouquierCartan k (C.rootRealization k) [(i, true)]).tensor X) (CFp C i X) := by
  refine (isomorphic_tensor_regular k (cartanPositive k (C.rootRealization k) i)).trans ?_
  refine isomorphic_cone_tensor _ _ _ (cfpMap C i X)
    (reflectionTensorEquiv k C i X).symm (shiftRegularTensorEquiv X (-1) 1)
    (IsBimodHom.symm _ (reflectionTensorEquiv_isBimodHom k C i X))
    (shiftRegularTensorEquiv_isBimodHom X (-1) 1) (fun m => ?_) (shiftRegularTensorEquiv_d X (-1) 1)
    fun t x => ?_
  · rw [LinearEquiv.symm_apply_eq, reflectionTensorEquiv_d, LinearEquiv.apply_symm_apply]
  · obtain ⟨t, rfl⟩ := (ofReflectionTensor k C i).surjective t
    refine Eq.trans ?_ (congrArg (shiftRegularTensorEquiv X (-1) 1)
      (show tmul ((regular k n).shift (-1) 1) X ((unshift (regular k n) (-1) 1).symm
        (ofPoly (reflectionMul k (C.rootRealization k) i t))) x = _ from rfl))
    rw [reflectionTensorEquiv_symm_tmul, shiftRegularTensorEquiv_tmul, reflectionMul_eq_cartanKappa]
    simp only [cfpMap, map_add, LinearMap.comp_apply, LinearMap.add_apply, CBfun.fst_inl,
      CBfun.fst_inr, CBfun.snd_inl, CBfun.snd_inr, map_zero, add_zero, zero_add, lact_X_mul]
    rfl

/-- **The model of `F_s⁻¹ ⊗ X`** is isomorphic to the tensor product of the official Rouquier
complex of the inverse letter with `X`. -/
theorem isomorphic_CFm :
    Isomorphic ((rouquierCartan k (C.rootRealization k) [(i, false)]).tensor X) (CFm C i X) := by
  refine (isomorphic_tensor_regular k (cartanNegative k (C.rootRealization k) i)).trans ?_
  refine isomorphic_cone_tensor _ _ _ (cfmMap C i X)
    (shiftRegularTensorEquiv X 1 (-1)) (reflectionTensorEquiv k C i X).symm
    (shiftRegularTensorEquiv_isBimodHom X 1 (-1))
    (IsBimodHom.symm _ (reflectionTensorEquiv_isBimodHom k C i X))
    (shiftRegularTensorEquiv_d X 1 (-1)) (fun m => ?_) fun r x => ?_
  · rw [LinearEquiv.symm_apply_eq, reflectionTensorEquiv_d, LinearEquiv.apply_symm_apply]
  · obtain ⟨r, rfl⟩ := (unshift (regular k n) 1 (-1)).symm.surjective r
    obtain ⟨r, rfl⟩ := (ofPoly (k := k) (n := n)).surjective r
    refine Eq.trans ?_ (congrArg (reflectionTensorEquiv k C i X).symm
      (show tmul (reflectionBimodule k (C.rootRealization k) i) X
        (ofReflectionTensor k C i (reflectionUnit k (C.rootRealization k) i r)) x = _ from rfl))
    rw [reflectionTensorEquiv_symm_tmul, shiftRegularTensorEquiv_tmul,
      cartanKappaZero_reflectionUnit, cartanKappaOne_reflectionUnit, lact_X_mul]
    rfl

/-- **The map from the model of `B_s ⊗ X` to `X`** is the official multiplication morphism. -/
theorem multiplicationMorphism_reflectionTensorEquiv (u : (CBfun C i X).carrier) :
    multiplicationMorphism k (C.rootRealization k) i X (reflectionTensorEquiv k C i X u) =
      shiftOut (-1) 1 X ((cfpMap C i X).toFun u) := by
  have h (t : MvPolynomial (Fin n) k ⊗[cartanFixed k C i] MvPolynomial (Fin n) k) (x : X.carrier) :
      multiplicationMorphism k (C.rootRealization k) i X
        (tmul (reflectionBimodule k (C.rootRealization k) i) X (ofReflectionTensor k C i t) x) =
      lact X (reflectionMul k (C.rootRealization k) i t) x := rfl
  rw [reflectionTensorEquiv_apply, map_add, h, h, reflectionMul_eq_cartanKappa,
    reflectionMul_eq_cartanKappa, cartanKappaZero_one, cartanKappaOne_one, cartanKappaZero_root,
    cartanKappaOne_root, mul_zero, add_zero, zero_add, lact_X_mul, map_one]
  rfl

/-- **The map from `X` to the model of `B_s ⊗ X`** is the official adjoint of the multiplication
morphism. -/
theorem reflectionTensorEquiv_cfmMap (x : X.carrier) :
    reflectionTensorEquiv k C i X ((cfmMap C i X).toFun (shiftIn 1 (-1) X x)) =
      adjointMorphism k (C.rootRealization k) i X x := by
  have h : adjointMorphism k (C.rootRealization k) i X x =
      tmul (reflectionBimodule k (C.rootRealization k) i) X
        (ofReflectionTensor k C i (reflectionUnit k (C.rootRealization k) i 1)) x := rfl
  rw [h, ← LinearEquiv.eq_symm_apply, reflectionTensorEquiv_symm_tmul,
    cartanKappaZero_reflectionUnit, cartanKappaOne_reflectionUnit, lact_X_mul, map_one]
  rfl

end Published3.Links.CartanModel
