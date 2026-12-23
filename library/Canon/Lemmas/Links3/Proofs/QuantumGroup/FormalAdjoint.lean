import Canon.Lemmas.Checks.HadicAdjoint
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalElements

/-!
# The adjoint action of the formal quantum group

`Canon.FormalQuantumGroup` of a Cartan datum is the official quantum group at `q = e^{ℏ / 2}`
(`Published3.Links.FormalQuantumGroup.equiv`), and its adjoint action on itself is the official
adjoint action `Hadic.adjoint` for the coproduct and the antipode of this algebra.

## Main results

* `Published3.Links.FormalQuantumGroup.equiv_adjoint`: the two actions agree.
-/

noncomputable section

open PowerSeries TensorProduct QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

namespace Published3.Links.FormalQuantumGroup

section Action

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- The endomorphisms of a separated module form a separated module. -/
theorem isHausdorff_end {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) M] :
    IsHausdorff (Ideal.span {(X : k⟦X⟧)}) (Module.End k⟦X⟧ M) where
  haus' f hf := LinearMap.ext fun x => IsHausdorff.haus' (I := Ideal.span {(X : k⟦X⟧)}) (f x)
    fun n => by
      have hn := Submodule.mem_map_of_mem (f := LinearMap.applyₗ x) (SModEq.zero.1 (hf n))
      rw [Submodule.map_smul''] at hn
      exact SModEq.zero.2 (Submodule.smul_mono le_rfl le_top hn)

variable (S) in
/-- The linear map `a ⊗ b ↦ a y S(b)` on the completed tensor square. -/
def sandwich (y : A) : Hadic.completedTensor k A A →ₗ[k⟦X⟧] A :=
  Hadic.completionLinearLift k
    (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ y) S))

/-- The value on a tensor product. -/
theorem sandwich_tmul (y a b : A) : sandwich S y (Hadic.tmul k a b) = a * y * S b :=
  Hadic.completionLinearLift_lift_tmul k _ a b

/-- The adjoint action of a topological Hopf algebra on itself, as a homomorphism to the algebra of
its endomorphisms. -/
def adjointHom (h : Hadic.IsAntipode k Δ ε S) : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ A :=
  AlgHom.ofLinearMap
    (LinearMap.mk₂ k⟦X⟧ (Hadic.adjoint k Δ S)
      (fun x x' y => by simp [Hadic.adjoint]) (fun c x y => by simp [Hadic.adjoint])
      (fun x y y' => LinearMap.congr_fun (Hadic.completedTensor_linearMap_ext k
        (g₁ := sandwich S (y + y')) (g₂ := sandwich S y + sandwich S y') fun a b => by
          simp [sandwich_tmul, mul_add, add_mul]) (Δ x))
      fun c x y => LinearMap.congr_fun (Hadic.completedTensor_linearMap_ext k
        (g₁ := sandwich S (c • y)) (g₂ := c • sandwich S y) fun a b => by
          simp [sandwich_tmul]) (Δ x))
    (LinearMap.ext fun y => Checks.HadicAdjoint.adjoint_one h y)
    fun x x' => LinearMap.ext fun y => Checks.HadicAdjoint.adjoint_mul h x x' y

end Action

variable {I : Type*} {C : CartanDatum I} {k : Type*} [CommRing k] [Algebra ℚ k] {d : I → kˣ}
  {w : List I} (h : IsStandardData C.toOther d w)

/-- **The adjoint action** of the formal quantum group on itself is the official one. -/
theorem equiv_adjoint (x y : Canon.FormalQuantumGroup C.toOther.a d) :
    equiv C d h.coe_scaling (h.adjoint x y) =
      Hadic.adjoint k (UhB.comul k C (halfParameter k)) (UhB.antipode k C (halfParameter k))
        (equiv C d h.coe_scaling x) (equiv C d h.coe_scaling y) := by
  let e := equiv C d h.coe_scaling
  have : IsHausdorff (Ideal.span {(X : k⟦X⟧)}) (Module.End k⟦X⟧ (UhB k C (halfParameter k))) :=
    isHausdorff_end
  suffices H : ((e.toLinearEquiv.conjAlgEquiv k⟦X⟧).toAlgHom.comp h.adjoint).comp
      e.symm.toAlgHom = adjointHom (UhB.isAntipode_antipode k C (halfParameter k)) by
    have := LinearMap.congr_fun (DFunLike.congr_fun H (e x)) (e y)
    refine Eq.trans ?_ this
    change _ = e (h.adjoint (e.symm (e x)) (e.symm (e y)))
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have key : ∀ u v, e u = v → (∀ y, e (h.adjoint u y) = sandwich
      (UhB.antipode k C (halfParameter k)) (e y) (UhB.comul k C (halfParameter k) v)) →
      ((e.toLinearEquiv.conjAlgEquiv k⟦X⟧).toAlgHom.comp h.adjoint).comp e.symm.toAlgHom v =
        adjointHom (UhB.isAntipode_antipode k C (halfParameter k)) v := by
    rintro u _ rfl hu
    refine LinearMap.ext fun y => ?_
    obtain ⟨y, rfl⟩ := e.surjective y
    refine Eq.trans ?_ (hu y)
    change e (h.adjoint (e.symm (e u)) (e.symm (e y))) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  refine UhB.hom_ext (fun i => key _ _ (equiv_E h.coe_scaling i) fun y => ?_)
    (fun i => key _ _ (equiv_F h.coe_scaling i) fun y => ?_)
    fun i => key _ _ (equiv_H h.coe_scaling i) fun y => ?_
  · have hS := (equiv_antipode h (E C.toOther.a d i)).trans (congrArg _ (equiv_E h.coe_scaling i))
    rw [h.adjoint_E, UhB.comul_E, map_add, map_add, sandwich_tmul, sandwich_tmul, map_mul, map_mul,
      map_mul, UhB.antipode_one, mul_one, show e _ = _ from equiv_E h.coe_scaling i,
      show e _ = _ from equiv_kSeries h.coe_scaling i, show e _ = _ from hS]
  · have hS := (equiv_antipode h (F C.toOther.a d i)).trans (congrArg _ (equiv_F h.coe_scaling i))
    rw [h.adjoint_F, UhB.comul_F, map_add, map_add, sandwich_tmul, sandwich_tmul, map_mul, map_mul,
      map_mul, UhB.antipode_K_inv, one_mul, show e _ = _ from equiv_F h.coe_scaling i,
      show e _ = _ from equiv_kSeries h.coe_scaling i, show e _ = _ from hS]
  · rw [h.adjoint_H, UhB.comul_H, map_sub, map_add, sandwich_tmul, sandwich_tmul, map_mul, map_mul,
      UhB.antipode_one, UhB.antipode_H, mul_one, one_mul, mul_neg, sub_eq_add_neg,
      show e _ = _ from equiv_H h.coe_scaling i]

end Published3.Links.FormalQuantumGroup
