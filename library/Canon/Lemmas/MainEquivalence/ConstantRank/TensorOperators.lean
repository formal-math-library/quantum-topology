import Canon.Comodule.Forgetful
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.HomComodule
import Canon.Lemmas.Comodule.Tannaka.MonoidalEndomorphism

/-!
# Natural operators on tensor products of representations

Let `G` be an affine group scheme over a field `k`.  A natural family of operators on the spaces of
the representations of `G` that obeys the Leibniz rule for tensor products is the action of exactly
one vector of the Lie algebra.  Let `V` be a representation of a connected group in characteristic
zero.  A family of operators on the representations `V ⊗ W`, natural in `W` and additive for tensor
products of such `W`, comes from exactly one map from `V` to the tensor product of `V` with the
adjoint representation.

## Main definitions and results

* `SatakeTheory.MainEquivalence.existsUnique_lieAction_eq`: natural derivations.
* `SatakeTheory.MainEquivalence.existsUnique_lTensor_lieAction_eq`: natural derivations with
  coefficients in a space of finite dimension.
* `SatakeTheory.MainEquivalence.adjointAction`: the action of the Lie algebra as a map of
  representations.
* `SatakeTheory.MainEquivalence.existsUnique_hom_adjointComodule`: natural operators on `V ⊗ W`.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory FDComod HopfAlgebra MonoidalCategory

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakeTheory.MainEquivalence

section Derivations

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [HopfAlgebra k A]

/-- **Natural derivations.**  A natural family of operators that obeys the Leibniz rule for tensor
products is the action of exactly one vector of the Lie algebra. -/
theorem existsUnique_lieAction_eq (η : ∀ M : FDComod k A, M →ₗ[k] M)
    (hη : ∀ {M N : FDComod k A} (f : M ⟶ N),
      Hom.toLinearMap f ∘ₗ η M = η N ∘ₗ Hom.toLinearMap f)
    (hη' : ∀ (M N : FDComod k A) (v : M) (w : N),
      η (M.tensorObj N) (v ⊗ₜ[k] w) = η M v ⊗ₜ[k] w + v ⊗ₜ[k] η N w) :
    ∃! ξ : PointDerivation k A, ∀ M, η M = M.lieAction ξ := by
  obtain ⟨φ, hφ⟩ := exists_act_eq η hη
  have hφ' (M : FDComod k A) (ζ : M →ₗ[k] k) (v : M) : φ (coeffMap M ζ v) = ζ (η M v) := by
    rw [hφ, apply_act]
  have hmul (a b : A) : φ (a * b) = Coalgebra.counit (R := k) a * φ b +
      φ a * Coalgebra.counit (R := k) b := by
    obtain ⟨x, hx⟩ := exists_regularSubIncl_eq (orbitSpan a)
      (fun φ _ hw ↦ regAct_mem_orbitSpan (k := k) a φ hw) (self_mem_orbitSpan a)
    obtain ⟨y, hy⟩ := exists_regularSubIncl_eq (orbitSpan b)
      (fun φ _ hw ↦ regAct_mem_orbitSpan (k := k) b φ hw) (self_mem_orbitSpan b)
    rw [← hx, ← hy]
    simp only [← coeffMap_counit_comp]
    rw [← coeffMap_tensor, hφ', hφ', hφ', hη', counit_coeffMap, counit_coeffMap, map_add, add_comm]
    rfl
  refine ⟨PointDerivation.mk φ hmul, hφ, fun ξ hξ ↦ PointDerivation.ext fun a ↦ ?_⟩
  exact LinearMap.congr_fun (act_injective fun M ↦ (hξ M).symm.trans (hφ M)) a

variable {E : Type*} [AddCommGroup E] [Module k E]

/-- The coordinates of a tensor with respect to a basis of the first factor. -/
def tensorCoord {ι : Type*} (b : Module.Basis ι k E) (i : ι) (X : Type*) [AddCommGroup X]
    [Module k X] : E ⊗[k] X →ₗ[k] X :=
  (TensorProduct.lid k X).toLinearMap ∘ₗ (b.coord i).rTensor X

section Coordinates

variable {ι : Type*} (b : Module.Basis ι k E) {X Y : Type*} [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y]

/-- The coordinates are natural. -/
theorem tensorCoord_lTensor (i : ι) (f : X →ₗ[k] Y) (z : E ⊗[k] X) :
    tensorCoord b i Y (f.lTensor E z) = f (tensorCoord b i X z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul e x => simp [tensorCoord]
  | add z w hz hw => simp only [map_add, hz, hw]

/-- A tensor is the sum of its coordinates. -/
theorem sum_tmul_tensorCoord [Fintype ι] (z : E ⊗[k] X) :
    ∑ i, b i ⊗ₜ[k] tensorCoord b i X z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero, Finset.sum_const_zero]
  | tmul e x =>
    simp only [tensorCoord, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [← TensorProduct.sum_tmul]
    exact congrArg (· ⊗ₜ[k] x) (b.sum_repr e)
  | add z w hz hw => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hz, hw]

/-- The coordinates of a tensor with a vector on the right. -/
theorem tensorCoord_assoc (i : ι) (z : E ⊗[k] X) (y : Y) :
    tensorCoord b i (X ⊗[k] Y) (TensorProduct.assoc k E X Y (z ⊗ₜ[k] y)) =
      tensorCoord b i X z ⊗ₜ[k] y := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | tmul e x => simp [tensorCoord, TensorProduct.smul_tmul']
  | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, hz, hw]

/-- The coordinates of a tensor with a vector in the middle. -/
theorem tensorCoord_leftComm (i : ι) (x : X) (z : E ⊗[k] Y) :
    tensorCoord b i (X ⊗[k] Y) (TensorProduct.leftComm k X E Y (x ⊗ₜ[k] z)) =
      x ⊗ₜ[k] tensorCoord b i Y z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero]
  | tmul e y => simp [tensorCoord]
  | add z w hz hw => simp only [map_add, TensorProduct.tmul_add, hz, hw]

end Coordinates

/-- Moving a vector past the second factor of a tensor. -/
theorem map_comm_assoc {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (z : E ⊗[k] Y) (x : X) :
    TensorProduct.map LinearMap.id (TensorProduct.comm k Y X).toLinearMap
        (TensorProduct.assoc k E Y X (z ⊗ₜ[k] x)) =
      TensorProduct.leftComm k X E Y (x ⊗ₜ[k] z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
  | tmul e y => rfl
  | add z w hz hw => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hz, hw]

/-- Applying a bilinear map to the last two factors of a tensor. -/
theorem map_lift_assoc {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] (a : X →ₗ[k] Y →ₗ[k] Z) (z : E ⊗[k] X) (y : Y) :
    TensorProduct.map LinearMap.id (TensorProduct.lift a)
        (TensorProduct.assoc k E X Y (z ⊗ₜ[k] y)) = (LinearMap.applyₗ y ∘ₗ a).lTensor E z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | tmul e x => rfl
  | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, hz, hw]

/-- The action of the Lie algebra on a vector. -/
def lieOrbit (M : FDComod k A) (v : M) : PointDerivation k A →ₗ[k] M :=
  LinearMap.applyₗ v ∘ₗ M.lieAction.toLinearMap

/-- A tensor with the Lie algebra is known through the actions of its second factor. -/
theorem eq_of_lTensor_lieOrbit_eq [Module.Finite k E] {z z' : E ⊗[k] PointDerivation k A}
    (h : ∀ (M : FDComod k A) (v : M), (lieOrbit M v).lTensor E z = (lieOrbit M v).lTensor E z') :
    z = z' := by
  rw [← sum_tmul_tensorCoord (Module.finBasis k E) z,
    ← sum_tmul_tensorCoord (Module.finBasis k E) z']
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (_ ⊗ₜ[k] ·) (PointDerivation.ext fun a ↦
    LinearMap.congr_fun (act_injective fun M ↦ LinearMap.ext fun v ↦ ?_) a)
  have h₁ := congrArg (tensorCoord (Module.finBasis k E) i M) (h M v)
  rwa [tensorCoord_lTensor, tensorCoord_lTensor] at h₁

/-- **Natural derivations with coefficients.**  Let `E` be a space of finite dimension.  A natural
family of maps `M → E ⊗ M` that obeys the Leibniz rule for tensor products comes from exactly one
element of the tensor product of `E` with the Lie algebra. -/
theorem existsUnique_lTensor_lieAction_eq [Module.Finite k E]
    (θ : ∀ M : FDComod k A, M →ₗ[k] E ⊗[k] M)
    (hθ : ∀ {M N : FDComod k A} (f : M ⟶ N),
      (Hom.toLinearMap f).lTensor E ∘ₗ θ M = θ N ∘ₗ Hom.toLinearMap f)
    (hθ' : ∀ (M N : FDComod k A) (v : M) (w : N), θ (M.tensorObj N) (v ⊗ₜ[k] w) =
      TensorProduct.assoc k E M N (θ M v ⊗ₜ[k] w) +
        TensorProduct.leftComm k M E N (v ⊗ₜ[k] θ N w)) :
    ∃! z : E ⊗[k] PointDerivation k A, ∀ M v, θ M v = (lieOrbit M v).lTensor E z := by
  let b := Module.finBasis k E
  have h₁ (i) : ∃! ξ : PointDerivation k A,
      ∀ M : FDComod k A, tensorCoord b i M ∘ₗ θ M = M.lieAction ξ := by
    refine existsUnique_lieAction_eq (fun M ↦ tensorCoord b i M ∘ₗ θ M) (fun {M N} f ↦ ?_)
      fun M N v w ↦ ?_
    · refine LinearMap.ext fun v ↦ ?_
      have h := congrArg (tensorCoord b i N) (LinearMap.congr_fun (hθ f) v)
      rwa [LinearMap.comp_apply, tensorCoord_lTensor] at h
    · rw [LinearMap.comp_apply, hθ', map_add, tensorCoord_assoc, tensorCoord_leftComm]
      rfl
  choose ξ hξ _ using h₁
  have h₂ (M : FDComod k A) (v : M) : θ M v = (lieOrbit M v).lTensor E (∑ i, b i ⊗ₜ[k] ξ i) := by
    rw [← sum_tmul_tensorCoord b (θ M v), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (b i ⊗ₜ[k] ·) (LinearMap.congr_fun (hξ i M) v)
  exact ⟨_, h₂, fun z hz ↦ eq_of_lTensor_lieOrbit_eq fun M v ↦ (hz M v).symm.trans (h₂ M v)⟩

end Derivations

section Leibniz

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [HopfAlgebra k A]

/-- A bracket acts by a commutator. -/
theorem lieAction_lie_apply (W : FDComod k A) (ξ η : PointDerivation k A) (w : W) :
    W.lieAction ⁅ξ, η⁆ w = W.lieAction ξ (W.lieAction η w) - W.lieAction η (W.lieAction ξ w) :=
  LinearMap.congr_fun (W.lieAction.map_lie ξ η) w

/-- The action of the Lie algebra on the tensor product of a representation with the Lie algebra
itself. -/
def lieTensor (V : FDComod k A) (ξ : PointDerivation k A) :
    V ⊗[k] PointDerivation k A →ₗ[k] V ⊗[k] PointDerivation k A :=
  (V.lieAction ξ).rTensor (PointDerivation k A) +
    (LieAlgebra.ad k (PointDerivation k A) ξ).lTensor V

/-- The Leibniz rule for the action on a vector. -/
theorem lTensor_lieOrbit_lieTensor (V W : FDComod k A) (ξ : PointDerivation k A) (w : W)
    (z : V ⊗[k] PointDerivation k A) :
    (lieOrbit W w).lTensor V (lieTensor V ξ z) =
      (V.tensorObj W).lieAction ξ ((lieOrbit W w).lTensor V z) -
        (lieOrbit W (W.lieAction ξ w)).lTensor V z := by
  rw [lieAction_tensorObj]
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, sub_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | tmul v η =>
    simp only [lieTensor, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      map_add]
    change V.lieAction ξ v ⊗ₜ[k] W.lieAction η w + v ⊗ₜ[k] W.lieAction ⁅ξ, η⁆ w =
      V.lieAction ξ v ⊗ₜ[k] W.lieAction η w + v ⊗ₜ[k] W.lieAction ξ (W.lieAction η w) -
        v ⊗ₜ[k] W.lieAction η (W.lieAction ξ w)
    rw [lieAction_lie_apply, TensorProduct.tmul_sub, add_sub_assoc]

/-- The Leibniz rule for the action of the Lie algebra. -/
theorem lift_lieAction_apply (W : FDComod k A) (ξ : PointDerivation k A)
    (z : PointDerivation k A ⊗[k] W) :
    TensorProduct.lift W.lieAction.toLinearMap
        (((LieAlgebra.ad k (PointDerivation k A) ξ).rTensor W +
          (W.lieAction ξ).lTensor (PointDerivation k A)) z) =
      W.lieAction ξ (TensorProduct.lift W.lieAction.toLinearMap z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul η w =>
    simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
      TensorProduct.lift.tmul]
    exact (congrArg (· + _) (lieAction_lie_apply W ξ η w)).trans (sub_add_cancel _ _)

end Leibniz

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- The Lie algebra acts on the adjoint representation by the bracket. -/
theorem lieAction_adjointComodule_eq_ad (ξ : PointDerivation k A) :
    ((adjointComodule k A).lieAction ξ : PointDerivation k A →ₗ[k] PointDerivation k A) =
      LieAlgebra.ad k (PointDerivation k A) ξ :=
  LinearMap.ext fun η ↦ lieAction_adjointComodule ξ η

/-- The Lie algebra acts on a tensor product with the adjoint representation. -/
theorem lieAction_tensorObj_adjointComodule (V : FDComod k A) (ξ : PointDerivation k A) :
    ((V.tensorObj (adjointComodule k A)).lieAction ξ :
        V ⊗[k] PointDerivation k A →ₗ[k] V ⊗[k] PointDerivation k A) = lieTensor V ξ :=
  (lieAction_tensorObj V (adjointComodule k A) ξ).trans
    (congrArg (fun f : PointDerivation k A →ₗ[k] PointDerivation k A ↦
      (V.lieAction ξ).rTensor (PointDerivation k A) + f.lTensor V)
        (lieAction_adjointComodule_eq_ad ξ))

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum A)]

/-- The action of the Lie algebra of a connected group on a representation, as a map of
representations. -/
def adjointAction (W : FDComod k A) : adjointComodule k A ⊗ W ⟶ W :=
  ofHom (TensorProduct.lift W.lieAction.toLinearMap) (mem_homSubmodule_of_forall_lieAction
    fun ξ z ↦ by
      refine (congrArg _ (LinearMap.congr_fun (lieAction_tensorObj (adjointComodule k A) W ξ)
        z)).trans ?_
      refine Eq.trans ?_ (lift_lieAction_apply W ξ z)
      exact congrArg (fun f : PointDerivation k A →ₗ[k] PointDerivation k A ↦
        TensorProduct.lift W.lieAction.toLinearMap
          ((f.rTensor W + (W.lieAction ξ).lTensor (PointDerivation k A)) z))
          (lieAction_adjointComodule_eq_ad ξ))

/-- The action on the last two factors of a tensor product. -/
theorem whiskerLeft_adjointAction_apply (V W : FDComod k A) (z : V ⊗[k] PointDerivation k A)
    (w : W) : Hom.toLinearMap ((α_ V (adjointComodule k A) W).hom ≫ V ◁ adjointAction W)
        (z ⊗ₜ[k] w : (V ⊗[k] PointDerivation k A) ⊗[k] W) = (lieOrbit W w).lTensor V z :=
  map_lift_assoc W.lieAction.toLinearMap z w

/-- **Natural operators on tensor products.**  Operators on the representations `V ⊗ W` of a
connected group that are natural in `W` and additive for tensor products of such `W` come from
exactly one map from `V` to the tensor product of `V` with the adjoint representation. -/
theorem existsUnique_hom_adjointComodule {V : FDComod k A} (ω : ∀ W : FDComod k A, V ⊗ W ⟶ V ⊗ W)
    (hω : ∀ {W W' : FDComod k A} (f : W ⟶ W'), ω W ≫ V ◁ f = V ◁ f ≫ ω W')
    (hω' : ∀ W W' : FDComod k A, ω (W ⊗ W') = (α_ V W W').inv ≫ ω W ▷ W' ≫ (α_ V W W').hom +
      V ◁ (β_ W W').hom ≫ (α_ V W' W).inv ≫ ω W' ▷ W ≫ (α_ V W' W).hom ≫ V ◁ (β_ W' W).hom) :
    ∃! t : V ⟶ V ⊗ adjointComodule k A,
      ∀ W, ω W = t ▷ W ≫ (α_ V (adjointComodule k A) W).hom ≫ V ◁ adjointAction W := by
  have h₁ (v : V) : ∃! z : V ⊗[k] PointDerivation k A, ∀ (W : FDComod k A) (w : W),
      Hom.toLinearMap (ω W) (v ⊗ₜ[k] w) = (lieOrbit W w).lTensor V z := by
    refine existsUnique_lTensor_lieAction_eq
      (fun W ↦ Hom.toLinearMap (ω W) ∘ₗ TensorProduct.mk k V W v) (fun {W W'} f ↦ ?_)
      fun W W' w w' ↦ ?_
    · exact LinearMap.ext fun w ↦ LinearMap.congr_fun (congrArg Hom.toLinearMap (hω f)) (v ⊗ₜ[k] w)
    · exact (LinearMap.congr_fun (congrArg Hom.toLinearMap (hω' W W'))
        (v ⊗ₜ[k] (w ⊗ₜ[k] w'))).trans (congrArg (_ + ·) (map_comm_assoc _ w))
  choose z hz hz' using h₁
  let τ : V →ₗ[k] V ⊗[k] PointDerivation k A :=
    { toFun := z
      map_add' v v' := (hz' (v + v') (z v + z v') fun W w ↦ by
        rw [TensorProduct.add_tmul, map_add, map_add, hz, hz]).symm
      map_smul' c v := (hz' (c • v) (c • z v) fun W w ↦ by
        rw [← TensorProduct.smul_tmul', map_smul, map_smul, hz]).symm }
  have hτ : τ ∈ homSubmodule V (V ⊗ adjointComodule k A) :=
    mem_homSubmodule_of_forall_lieAction fun ξ v ↦ by
      refine Eq.trans ?_ (LinearMap.congr_fun (lieAction_tensorObj_adjointComodule V ξ) (z v)).symm
      refine (hz' (V.lieAction ξ v) (lieTensor V ξ (z v)) fun W w ↦ ?_).symm
      rw [lTensor_lieOrbit_lieTensor, ← hz, ← hz, eq_sub_iff_add_eq, ← map_add]
      exact (congrArg _ (LinearMap.congr_fun (lieAction_tensorObj V W ξ) (v ⊗ₜ[k] w)).symm).trans
        (lieAction_comm_of_mem_homSubmodule _ _ (ω W).2 ξ (v ⊗ₜ[k] w))
  refine ⟨ofHom τ hτ, fun W ↦ hom_ext (TensorProduct.ext' fun v w ↦ ?_), fun t ht ↦ ?_⟩
  · exact (hz v W w).trans (whiskerLeft_adjointAction_apply V W (z v) w).symm
  · refine hom_ext (LinearMap.ext fun v ↦ hz' v _ fun W w ↦ ?_)
    rw [ht W]
    exact whiskerLeft_adjointAction_apply V W _ w

end SatakeTheory.MainEquivalence
