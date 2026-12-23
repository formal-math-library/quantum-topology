import Canon.Comodule.Category
import Canon.Hopf.DualHopfAlgebra
import Canon.Hopf.LocallyFiniteRep
import Canon.Lemmas.Checks.Comodules
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Comodules as representations of the dual bialgebra

A linear form `f` on a bialgebra `A` acts on a comodule by `m ↦ ∑ f (m₁) m₀`.  For a
finite-dimensional `A` this identifies two monoidal categories of the library: the right comodules
over `A`, with the tensor product `Comod.monoidalCategory`, and the locally finite representations
of the dual bialgebra, with the tensor product `Hopf.LocFinRep.monoidalCategory`.

## Main results

* `SharedLemmasB.DualRepresentations.toRep`: the functor, which keeps the vector spaces and the
  linear maps.
* `SharedLemmasB.DualRepresentations.toRepMonoidal`: it is monoidal.
* `SharedLemmasB.DualRepresentations.isEquivalence_toRep`: it is an equivalence of categories.
-/

open CategoryTheory MonoidalCategory TensorProduct Hopf

universe u v

namespace SharedLemmasB.DualRepresentations

variable {k : Type u} [Field k] {A : Type v}

section Contraction

variable [AddCommGroup A] [Module k A] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The contraction of the second factor of `V ⊗ A` with a form on `A`. -/
def contract (f : Dual k A) : V ⊗[k] A →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ (Dual.linearEquiv k A f).lTensor V

/-- The contraction of `v ⊗ a` with `f` is `f a • v`. -/
@[simp]
theorem contract_tmul (f : Dual k A) (v : V) (a : A) : contract f (v ⊗ₜ[k] a) = f a • v :=
  TensorProduct.rid_tmul _ _

/-- Contractions commute with maps of the first factor. -/
theorem contract_comp_rTensor (f : Dual k A) (g : V →ₗ[k] W) :
    contract f ∘ₗ g.rTensor A = g ∘ₗ contract f :=
  TensorProduct.ext' fun v a => by simp

/-- An element of `V ⊗ A` is determined by its contractions. -/
theorem eq_of_contract_eq {s t : V ⊗[k] A} (h : ∀ f : Dual k A, contract f s = contract f t) :
    s = t := by
  classical
  let b := Module.Basis.ofVectorSpace k A
  have h1 : ∀ (u : V ⊗[k] A) i, TensorProduct.equivFinsuppOfBasisRight b u i =
      contract ((Dual.linearEquiv k A).symm (b.coord i)) u := fun u i => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul v a => simp
    | add x y hx hy => simp [hx, hy]
  exact (TensorProduct.equivFinsuppOfBasisRight b).injective
    (Finsupp.ext fun i => by rw [h1, h1, h])

/-- The product of two forms contracts in two steps. -/
theorem contract_mul [Coalgebra k A] (f g : Dual k A) (t : V ⊗[k] A) {s : (V ⊗[k] A) ⊗[k] A}
    (h : TensorProduct.assoc k V A A s = (Coalgebra.comul (R := k) (A := A)).lTensor V t) :
    contract (f * g) t = contract f (contract g s) := by
  let c : V ⊗[k] (A ⊗[k] A) →ₗ[k] V := (TensorProduct.rid k V).toLinearMap ∘ₗ
    (LinearMap.mul' k k ∘ₗ TensorProduct.map (Dual.linearEquiv k A f)
      (Dual.linearEquiv k A g)).lTensor V
  have h1 : contract (V := V) (f * g) = c ∘ₗ (Coalgebra.comul (R := k) (A := A)).lTensor V := by
    rw [LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
    rfl
  have h2 : c ∘ₗ (TensorProduct.assoc k V A A).toLinearMap = contract f ∘ₗ contract g :=
    TensorProduct.ext_threefold fun v a b => by
      simp [c, mul_smul, smul_comm (f a)]
  exact (LinearMap.congr_fun h1 t).trans ((congrArg c h.symm).trans (LinearMap.congr_fun h2 s))

end Contraction

section Coalgebra

variable [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- The representation of the dual algebra on a comodule: a form `f` sends `m` to
`∑ f (m₁) m₀`, where `∑ m₀ ⊗ m₁` is the coaction on `m`. -/
noncomputable def rep (M : Comod.{u, v, u} k A) : Dual k A →ₐ[k] Module.End k M :=
  AlgHom.ofLinearMap
    { toFun f := contract f ∘ₗ M.coact
      map_add' f g := by
        simp only [contract, map_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]
      map_smul' c f := by
        simp only [contract, map_smul, LinearMap.lTensor_smul, LinearMap.smul_comp,
          LinearMap.comp_smul, RingHom.id_apply] }
    (LinearMap.ext fun m => (congrArg (TensorProduct.rid k M) (M.counit_apply m)).trans
      ((TensorProduct.rid_tmul _ _).trans (one_smul k m)))
    (fun f g => LinearMap.ext fun m => (contract_mul f g (M.coact m) (M.coassoc_apply m)).trans
      (congrArg (contract f) (LinearMap.congr_fun (contract_comp_rTensor g M.coact) _)))

/-- A linear map is a map of comodules exactly when it commutes with the forms. -/
theorem comp_coact_iff {M N : Comod.{u, v, u} k A} (g : M →ₗ[k] N) :
    N.coact ∘ₗ g = g.rTensor A ∘ₗ M.coact ↔ IsRepHom (rep M) (rep N) g := by
  refine ⟨fun h f => ?_, fun h => LinearMap.ext fun m => eq_of_contract_eq fun f => ?_⟩
  · calc g ∘ₗ contract f ∘ₗ M.coact = contract f ∘ₗ g.rTensor A ∘ₗ M.coact := by
          rw [← LinearMap.comp_assoc, ← contract_comp_rTensor, LinearMap.comp_assoc]
      _ = contract f ∘ₗ N.coact ∘ₗ g := by rw [h]
  · exact (h.apply f m).symm.trans
      (LinearMap.congr_fun (contract_comp_rTensor f g) (M.coact m)).symm

end Coalgebra

variable [Ring A] [Bialgebra k A] [Module.Finite k A]

/-- The contraction of `(V ⊗ A) ⊗ (W ⊗ A)` with an element of the tensor square of the dual. -/
noncomputable def contractPair {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (t : Dual k A ⊗[k] Dual k A) : (V ⊗[k] A) ⊗[k] (W ⊗[k] A) →ₗ[k] V ⊗[k] W :=
  (TensorProduct.rid k (V ⊗[k] W)).toLinearMap ∘ₗ (Dual.dualDistrib k A t).lTensor (V ⊗[k] W) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k V A W A).toLinearMap

/-- The forms act on a tensor product of comodules through the coproduct of the dual. -/
theorem rep_tensor (M N : Comod.{u, v, u} k A) :
    rep (Comod.tensorObj M N) = tensorRep (rep M) (rep N) := by
  have h1 : ∀ t : Dual k A ⊗[k] Dual k A, Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (rep M) (rep N) t) =
        contractPair t ∘ₗ TensorProduct.map M.coact N.coact := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp [contractPair]
    | tmul f g =>
      have h2 : TensorProduct.map (contract f) (contract g) =
          contractPair (V := M) (W := N) (f ⊗ₜ[k] g) :=
        TensorProduct.ext_fourfold' fun m a n b => by
          simp [contractPair, ← smul_tmul', smul_smul, mul_comm]
      rw [← h2, ← TensorProduct.map_comp]
      rfl
    | add x y hx hy =>
      simp only [map_add, hx, hy, contractPair, LinearMap.lTensor_add, LinearMap.add_comp,
        LinearMap.comp_add]
  refine AlgHom.ext fun f => ?_
  have h2 : contract f ∘ₗ Comod.mulTensor k M N A = contractPair (Dual.comul k A f) :=
    TensorProduct.ext_fourfold' fun m a n b => by
      simp [contractPair, Dual.dualDistrib_comul_tmul]
  rw [tensorRep_apply]
  exact (congrArg (· ∘ₗ TensorProduct.map M.coact N.coact) h2).trans (h1 _).symm

/-- The forms act on the unit comodule through the counit of the dual. -/
theorem rep_unit : rep (Comod.unitObj k A) = trivialRep k (Dual k A) :=
  AlgHom.ext fun f => LinearMap.ext fun c => contract_tmul f c 1

/-- A comodule as a locally finite representation of the dual bialgebra. -/
noncomputable def toRep : Comod.{u, v, u} k A ⥤ LocFinRep.Obj k (Dual k A) where
  obj M := ⟨M, rep M, fun m => ⟨LinearMap.range ((rep M).toLinearMap.flip m), ⟨1, by simp⟩,
    inferInstance, by
      rintro f _ ⟨g, rfl⟩
      exact ⟨f * g, by simp⟩⟩⟩
  map g := ⟨Comod.Hom.toLinearMap g, (comp_coact_iff _).1 g.2⟩

/-- **Tensor products of comodules are tensor products of representations of the dual.** -/
@[instance_reducible]
noncomputable def toRepMonoidal : (toRep (k := k) (A := A)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := LocFinRep.isoOfLinearEquiv (LinearEquiv.refl k k) fun f =>
        congrFun (congrArg DFunLike.coe rep_unit.symm) f
      μIso M N := LocFinRep.isoOfLinearEquiv (LinearEquiv.refl k (M.carrier ⊗[k] N.carrier))
        fun f => congrFun (congrArg DFunLike.coe (rep_tensor M N).symm) f
      μIso_hom_natural_left _ _ := rfl
      μIso_hom_natural_right _ _ := rfl
      associativity _ _ _ := LocFinRep.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality _ := LocFinRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality _ := LocFinRep.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

/-- **The comodules over a finite-dimensional bialgebra are the locally finite representations of
its dual.** -/
theorem isEquivalence_toRep : (toRep (k := k) (A := A)).IsEquivalence where
  faithful := ⟨fun {_ _ f g} h =>
    Comod.hom_ext (congrArg Subtype.val h : (toRep.map f).1 = (toRep.map g).1)⟩
  full := ⟨fun g => ⟨Comod.ofHom g.1 ((comp_coact_iff g.1).2 g.2), rfl⟩⟩
  essSurj := ⟨fun X => by
    obtain ⟨c, ⟨⟨M, e, he⟩, hc⟩, -⟩ := Checks.Comodules.existsUnique_coaction (A := A) X.ρ
    refine ⟨M, ⟨LocFinRep.isoOfLinearEquiv e fun f => LinearMap.ext fun m => ?_⟩⟩
    exact (LinearMap.congr_fun (contract_comp_rTensor f e.toLinearMap) (M.coact m)).symm.trans
      ((congrArg (contract f) (LinearMap.congr_fun he m).symm).trans (hc f (e m)))⟩

end SharedLemmasB.DualRepresentations
