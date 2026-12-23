/-
Families of elements of a group that acts on an affine scheme.
-/
import Canon.Lemmas.MainEquivalence.Irregular.ActionFields
import Canon.Lemmas.MainEquivalence.Irregular.ActionPullback

/-!
# Actions of families of group elements

Let a group `G` act on an affine scheme `Z`, and let `g` be a family of elements of `G` over an
affine scheme `T`. The map from `Z × T` to `Z` that applies `g` is flat. Let a vector field on `T`
move the family by a vector of the Lie algebra. Then it lifts the field of this vector on `Z`.

## Main results

* `RightComodule.IsAlgebraCoaction.flat_map_comp_algHom`
* `RightComodule.IsAlgebraCoaction.exists_iterate_field_eq_zero`: fields of nilpotent vectors.
* `RightComodule.IsAlgebraCoaction.onSecondFactor_map_algHom`: lifts.
-/

open scoped TensorProduct
open HopfAlgebra
open HopfAlgebra.PointDerivation (leftInvariant toForm)

/-- Locally nilpotent maps of the second factor of a tensor product. -/
theorem LinearMap.exists_iterate_lTensor_eq_zero {k M N : Type*} [CommRing k] [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] {f : N →ₗ[k] N} (hf : ∀ x, ∃ n, f^[n] x = 0)
    (z : M ⊗[k] N) : ∃ n, (f.lTensor M)^[n] z = 0 := by
  obtain ⟨n, hn⟩ := exists_iterate_rTensor_eq_zero hf (TensorProduct.comm k M N z)
  have h : Function.Semiconj (TensorProduct.comm k M N) (f.lTensor M) (f.rTensor M) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  exact ⟨n, (TensorProduct.comm k M N).injective
    ((h.iterate_right n z).trans (hn.trans (map_zero _).symm))⟩

namespace RightComodule.IsAlgebraCoaction

variable {k H R T : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {P : RightComodule k H R} (hP : P.IsAlgebraCoaction) [CommRing T] [Algebra k T] (γ : H →ₐ[k] T)

/-- **The action along a family of group elements** is flat. -/
theorem flat_map_comp_algHom :
    ((Algebra.TensorProduct.map (AlgHom.id k R) γ).comp hP.algHom).toRingHom.Flat := by
  obtain ⟨e, he⟩ := hP.exists_equiv
  let _ : Algebra H T := γ.toRingHom.toAlgebra
  have : IsScalarTower k H T := .of_algebraMap_eq fun c => (γ.commutes c).symm
  let c := Algebra.TensorProduct.cancelBaseChange k H T T R
  let i := Algebra.TensorProduct.comm k R T
  let e' : R ⊗[k] T ≃ₐ[k] R ⊗[k] T := i.trans ((((c.symm.trans
    ((Algebra.TensorProduct.congr .refl e).trans c))).restrictScalars k).trans i.symm)
  have h1 (z : H ⊗[k] R) : i.symm (c (1 ⊗ₜ[H] z)) =
      Algebra.TensorProduct.map (AlgHom.id k R) γ (TensorProduct.comm k H R z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul h r => simp [c, i, Algebra.smul_def]; rfl
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  have h2 (r : R) : e' (r ⊗ₜ 1) = Algebra.TensorProduct.map (AlgHom.id k R) γ (hP.algHom r) := by
    refine (congrArg (fun z => i.symm (c (1 ⊗ₜ[H] z))) (he r)).trans ((h1 _).trans ?_)
    exact congrArg _ ((TensorProduct.comm k R H).symm_apply_apply (P.coact r))
  have h3 : (algebraMap R (R ⊗[k] T)).Flat :=
    RingHom.flat_algebraMap_iff.2 inferInstance
  have h4 := h3.comp (RingHom.Flat.of_bijective (f := e'.toRingEquiv.toRingHom) e'.bijective)
  exact (congrArg RingHom.Flat (RingHom.ext h2)).mp h4

/-- **Fields of nilpotent vectors** are locally nilpotent. -/
theorem exists_iterate_field_eq_zero {ξ : PointDerivation k H}
    (hξ : ∀ h, ∃ n, (leftInvariant ξ)^[n] h = 0) (r : R) : ∃ n, (hP.field ξ)^[n] r = 0 := by
  obtain ⟨n, hn⟩ := LinearMap.exists_iterate_rTensor_eq_zero (L := R)
    (f := (leftInvariant ξ).toLinearMap) hξ (hP.pull r)
  have h : Function.Semiconj hP.pull (hP.field ξ) ((leftInvariant ξ).toLinearMap.rTensor R) :=
    hP.pull_field ξ
  refine ⟨n, ?_⟩
  rw [← hP.counit_pull ((hP.field ξ)^[n] r), (h.iterate_right n r).trans hn, map_zero, map_zero]

/-- Fields of the action and fields of a family of group elements. -/
theorem onSecondFactor_map_algHom {ξ : PointDerivation k H} {δ : Derivation k T T}
    (hδ : ∀ h, δ (γ h) = γ (leftInvariant ξ h)) (r : R) :
    δ.onSecondFactor (Algebra.TensorProduct.map (AlgHom.id k R) γ (hP.algHom r)) =
      Algebra.TensorProduct.map (AlgHom.id k R) γ (hP.algHom (hP.field ξ r)) := by
  have h : hP.algHom (hP.field ξ r) = (leftInvariant ξ).toLinearMap.lTensor R (hP.algHom r) :=
    P.coact_convAction (WithConv.toConv (toForm k H ξ)) r
  rw [h]
  induction hP.algHom r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r h => exact congrArg (r ⊗ₜ[k] ·) (hδ h)
  | add x y hx hy => simp only [map_add, hx, hy]

end RightComodule.IsAlgebraCoaction
