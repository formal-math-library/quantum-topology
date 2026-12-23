/-
Invariance under an auxiliary strand, turned on a strand of the vector itself.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Group

/-!
# Turning an invariance equation on a strand of the invariant vector

Let `ε : P ⊗ V → k` be a pairing inducing a surjection of `P` on the dual of the
finite-dimensional space `V` (the evaluation of `V*` on `V`), `Z` and `M` spaces and `w` a vector
of `(Z ⊗ V) ⊗ M`. An operator on `(P ⊗ V) ⊗ (Z ⊗ M)`, given by an element `Y` of
`(End P ⊗ End V) ⊗ (End Z ⊗ End M)`, is seen after the pairing only through the contraction
`(ε ⊗ id) Y`. If the auxiliary strand `P` goes around all of `w` and `M` without effect (`μ`
being its loop with `M`), the contraction turns this into an equation for the strand `V` of `w`: this is the relation of the closed torus in a representation of an elliptic braid
group on invariants.

* `QuantumDModule.contractPair`: the contraction `(ε ⊗ id) Y`.
* `QuantumDModule.turn_invariant`: the turned equation.
-/

open TensorProduct

set_option maxSynthPendingDepth 4

namespace QuantumDModule

variable {k P V Z M T : Type*} [Field k] [AddCommGroup P] [Module k P] [AddCommGroup V]
  [Module k V] [AddCommGroup Z] [Module k Z] [AddCommGroup M] [Module k M] [Ring T] [Algebra k T]

variable (ε : P ⊗[k] V →ₗ[k] k)

/-- The contraction `(f ⊗ g) ⊗ t ↦ (ε ∘ (f ⊗ g)) ⊗ t`. -/
noncomputable def contractPair (T : Type*) [Ring T] [Algebra k T] :
    (Module.End k (P) ⊗[k] Module.End k V) ⊗[k] T →ₗ[k]
      (P ⊗[k] V →ₗ[k] k) ⊗[k] T :=
  (LinearMap.llcomp k (P ⊗[k] V) (P ⊗[k] V) k (ε) ∘ₗ
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := P)
      (N := V)).toLinearMap).rTensor T

/-- `contractPair` on a pure tensor. -/
theorem contractPair_tmul (e : Module.End k (P) ⊗[k] Module.End k V) (t : T) :
    contractPair ε T (e ⊗ₜ[k] t) =
      (ε ∘ₗ Module.endTensorEndAlgHom (R := k) (S := k) (A := k) e) ⊗ₜ[k] t := rfl

variable {ε} in
/-- Tensors with equal contractions keep them after multiplication on the right. -/
theorem contractPair_mul_right
    {X X' : (Module.End k (P) ⊗[k] Module.End k V) ⊗[k] T}
    (h : contractPair ε T X = contractPair ε T X')
    (Y : (Module.End k (P) ⊗[k] Module.End k V) ⊗[k] T) :
    contractPair ε T (X * Y) = contractPair ε T (X' * Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  | tmul e t =>
    set Φ : (P ⊗[k] V →ₗ[k] k) ⊗[k] T →ₗ[k]
        (P ⊗[k] V →ₗ[k] k) ⊗[k] T :=
      TensorProduct.map (LinearMap.lcomp k k (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) e))
        (LinearMap.mulRight k t)
    have key : ∀ W, contractPair ε T (W * (e ⊗ₜ[k] t)) = Φ (contractPair ε T W) := by
      intro W
      induction W using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [add_mul, map_add, hp, hq]
      | tmul f u =>
        simp [Φ, contractPair_tmul, map_mul, Module.End.mul_eq_comp]
        rfl
    rw [key, key, h]

variable (k P V Z M) in
/-- The identification `V* ⊗ ((Z ⊗ V) ⊗ M) ≃ (V* ⊗ V) ⊗ (Z ⊗ M)`. -/
noncomputable def pairEquiv :
    P ⊗[k] ((Z ⊗[k] V) ⊗[k] M) ≃ₗ[k] (P ⊗[k] V) ⊗[k] (Z ⊗[k] M) :=
  (TensorProduct.congr (LinearEquiv.refl k (P))
      ((TensorProduct.comm k Z V).rTensor M ≪≫ₗ TensorProduct.assoc k V Z M)) ≪≫ₗ
    (TensorProduct.assoc k (P) V (Z ⊗[k] M)).symm

variable (k P V Z M) in
/-- The algebra of operators on `(V* ⊗ V) ⊗ (Z ⊗ M)` given leg by leg, as operators on
`V* ⊗ ((Z ⊗ V) ⊗ M)`. -/
noncomputable def pairSite :
    (Module.End k (P) ⊗[k] Module.End k V) ⊗[k]
        (Module.End k Z ⊗[k] Module.End k M) →ₐ[k]
      Module.End k (P ⊗[k] ((Z ⊗[k] V) ⊗[k] M)) :=
  ((pairEquiv k P V Z M).symm.conjAlgEquiv k).toAlgHom.comp
    ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
      (Algebra.TensorProduct.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k))
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k))))

/-- The pairing of the auxiliary strand with the strand `V`. -/
noncomputable def pairEval (Z M : Type*) [AddCommGroup Z] [Module k Z] [AddCommGroup M]
    [Module k M] :
    P ⊗[k] ((Z ⊗[k] V) ⊗[k] M) →ₗ[k] Z ⊗[k] M :=
  (TensorProduct.lid k (Z ⊗[k] M)).toLinearMap ∘ₗ (ε).rTensor (Z ⊗[k] M) ∘ₗ
    (pairEquiv k P V Z M).toLinearMap

variable {ε} in
/-- Operators with equal contractions agree after evaluation. -/
theorem pairEval_pairSite_congr
    {Y Y' : (Module.End k (P) ⊗[k] Module.End k V) ⊗[k]
      (Module.End k Z ⊗[k] Module.End k M)}
    (h : contractPair ε _ Y = contractPair ε _ Y')
    (b : P ⊗[k] ((Z ⊗[k] V) ⊗[k] M)) :
    pairEval ε Z M (pairSite k P V Z M Y b) = pairEval ε Z M (pairSite k P V Z M Y' b) := by
  have key : ∀ W, pairEval ε Z M (pairSite k P V Z M W b) =
      TensorProduct.lid k (Z ⊗[k] M) (TensorProduct.homTensorHomMap (RingHom.id k)
        (P ⊗[k] V) (Z ⊗[k] M) k (Z ⊗[k] M)
        ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := Z) (N := M)).toLinearMap.lTensor
          _ (contractPair ε _ W)) (pairEquiv k P V Z M b)) := by
    intro W
    induction W using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | tmul e t =>
      simp only [pairSite, pairEval, AlgHom.comp_apply, contractPair_tmul]
      simp [LinearEquiv.conjAlgEquiv_apply, Module.endTensorEndAlgHom_apply]
      generalize pairEquiv k P V Z M b = c
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul p q => simp
  rw [key, key, h]

variable (k P V Z M) in
/-- An operator on the legs `V`, `Z`, `M`, as one with the auxiliary strand idle. -/
noncomputable def idleSite :
    Module.End k V ⊗[k] (Module.End k Z ⊗[k] Module.End k M) →ₐ[k]
      (Module.End k (P) ⊗[k] Module.End k V) ⊗[k]
        (Module.End k Z ⊗[k] Module.End k M) :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k _)

variable (k V Z M) in
/-- An operator on the legs `V`, `Z`, `M`, on `(Z ⊗ V) ⊗ M`. -/
noncomputable def vectorSite :
    Module.End k V ⊗[k] (Module.End k Z ⊗[k] Module.End k M) →ₐ[k]
      Module.End k ((Z ⊗[k] V) ⊗[k] M) :=
  (((TensorProduct.comm k Z V).rTensor M ≪≫ₗ TensorProduct.assoc k V Z M).symm.conjAlgEquiv
    k).toAlgHom.comp
      ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
        (Algebra.TensorProduct.map (AlgHom.id k _)
          (Module.endTensorEndAlgHom (R := k) (S := k) (A := k))))

/-- An idle operator acts on the vector alone. -/
theorem pairSite_idleSite (G : Module.End k V ⊗[k] (Module.End k Z ⊗[k] Module.End k M))
    (e : P) (w : (Z ⊗[k] V) ⊗[k] M) :
    pairSite k P V Z M (idleSite k P V Z M G) (e ⊗ₜ[k] w) = e ⊗ₜ[k] vectorSite k V Z M G w := by
  induction G using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, hp, hq]
  | tmul g t =>
    simp only [pairSite, idleSite, vectorSite, AlgHom.comp_apply]
    simp [LinearEquiv.conjAlgEquiv_apply, pairEquiv, Module.endTensorEndAlgHom_apply]
    generalize Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := Z) (N := M) t = t'
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, hp, hq]
    | tmul zv m =>
      induction zv using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hp, hq]
      | tmul z v => simp

/-- The pairings with `P` separate the vectors of `(Z ⊗ V) ⊗ M`. -/
theorem pairEval_tmul_injective [Module.Finite k V]
    (hε : Function.Surjective (TensorProduct.curry ε)) {u u' : (Z ⊗[k] V) ⊗[k] M}
    (h : ∀ e : P, pairEval ε Z M (e ⊗ₜ[k] u) = pairEval ε Z M (e ⊗ₜ[k] u')) :
    u = u' := by
  classical
  set b := Module.finBasis k V
  set η := ((TensorProduct.comm k Z V).rTensor M ≪≫ₗ TensorProduct.assoc k V Z M)
  apply η.injective
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
  obtain ⟨e, he⟩ := hε (b.coord i)
  have key : ∀ c : (Z ⊗[k] V) ⊗[k] M, pairEval ε Z M (e ⊗ₜ[k] c) =
      TensorProduct.lid k (Z ⊗[k] M) ((b.coord i).rTensor _ (η c)) := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, hp, hq]
    | tmul zv m =>
      induction zv using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq =>
        simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hp, hq]
      | tmul z v => simp [η, pairEval, pairEquiv, ← he]
  rw [← key, ← key, h]

/-- **Turning an invariance equation.** Let `sZ sV m rV rZ` fix `e ⊗ w` for every `e`, the word
of an auxiliary strand `V*` going around `Z`, `V` and `M`. If, after contraction, `rV⁻¹ m rV`
undoes `idle mv`, `(sV rV)⁻¹` is `idle n`, and `rZ`, `sZ⁻¹` are `idle x`, `idle y`, where
`idle mv` commutes with `rZ` and `idle n` with `sZ`, then `x mv⁻¹` and `y n` agree on `w`. -/
theorem turn_invariant [Module.Finite k V] (hε : Function.Surjective (TensorProduct.curry ε))
    (sZ sV m rV rZ : ((Module.End k (P) ⊗[k] Module.End k V) ⊗[k]
      (Module.End k Z ⊗[k] Module.End k M))ˣ)
    (mv : (Module.End k V ⊗[k] (Module.End k Z ⊗[k] Module.End k M))ˣ)
    (n x y : Module.End k V ⊗[k] (Module.End k Z ⊗[k] Module.End k M))
    {w : (Z ⊗[k] V) ⊗[k] M}
    (hinv : ∀ e : P, pairSite k P V Z M (↑(sZ * sV * m * rV * rZ)) (e ⊗ₜ[k] w) =
      e ⊗ₜ[k] w)
    (hfus : contractPair ε (Module.End k Z ⊗[k] Module.End k M)
      (↑(rV⁻¹ * m * rV) * idleSite k P V Z M ↑mv) =
        contractPair ε (Module.End k Z ⊗[k] Module.End k M) 1)
    (hmono : contractPair ε (Module.End k Z ⊗[k] Module.End k M) ↑(sV * rV)⁻¹ =
      contractPair ε (Module.End k Z ⊗[k] Module.End k M) (idleSite k P V Z M n))
    (hrZ : contractPair ε _ ↑rZ = contractPair ε _ (idleSite k P V Z M x))
    (hsZ : contractPair ε _ ↑sZ⁻¹ = contractPair ε _ (idleSite k P V Z M y))
    (hmrZ : Commute (idleSite k P V Z M ↑mv) ↑rZ) (hnsZ : Commute (idleSite k P V Z M n) ↑sZ) :
    vectorSite k V Z M (x * ↑mv⁻¹) w = vectorSite k V Z M (y * n) w := by
  refine pairEval_tmul_injective ε hε fun e => ?_
  have h1 : contractPair ε _ (idleSite k P V Z M (x * ↑mv⁻¹)) =
      contractPair ε _ ↑(rV⁻¹ * m * rV * rZ) := by
    have f := contractPair_mul_right hfus (idleSite k P V Z M ↑mv⁻¹)
    rw [mul_assoc _ (idleSite k P V Z M ↑mv) _, ← map_mul, Units.mul_inv, map_one, mul_one,
      one_mul] at f
    have g := contractPair_mul_right f ↑rZ
    have hc : idleSite k P V Z M ↑mv⁻¹ * ↑rZ = ↑rZ * idleSite k P V Z M ↑mv⁻¹ :=
      (Commute.units_inv_left (u := Units.map (idleSite k P V Z M).toMonoidHom mv) hmrZ).eq
    rw [hc, contractPair_mul_right hrZ, ← map_mul] at g
    rw [← g, ← Units.val_mul]
  have h2 : contractPair ε _ (idleSite k P V Z M (y * n)) =
      contractPair ε _ ↑((sV * rV)⁻¹ * sZ⁻¹) := by
    have g := contractPair_mul_right hmono ↑sZ⁻¹
    rw [(hnsZ.units_inv_right).eq, contractPair_mul_right hsZ, ← map_mul] at g
    rw [← g, ← Units.val_mul]
  have h3 : pairSite k P V Z M ↑(rV⁻¹ * m * rV * rZ) (e ⊗ₜ[k] w) =
      pairSite k P V Z M ↑((sV * rV)⁻¹ * sZ⁻¹) (e ⊗ₜ[k] w) := by
    conv_rhs => rw [← hinv e]
    have hu : (sV * rV)⁻¹ * sZ⁻¹ * (sZ * sV * m * rV * rZ) = rV⁻¹ * m * rV * rZ := by group
    rw [← Module.End.mul_apply, ← map_mul, ← Units.val_mul, hu]
  rw [← pairSite_idleSite, ← pairSite_idleSite, pairEval_pairSite_congr h1,
    pairEval_pairSite_congr h2, h3]

end QuantumDModule
