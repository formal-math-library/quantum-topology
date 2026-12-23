import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.Lie.ReductiveDecomposition
import Canon.Lemmas.MainEquivalence.Deformations.UniversalDerivation
import Canon.Lemmas.MainEquivalence.LeviTwist.OppositeRadical

/-!
# Derivations of representations come from the universal one

For a connected group in characteristic zero the actions of the Lie algebra form a natural
derivation of the representations with coefficients in the coadjoint representation.  All natural
derivations come from it.  If the group is reductive, two derivations that reach the commutators and
the centre of the Lie algebra give it back.

## Main results

* `SatakeTheory.MainEquivalence.NaturalDerivation.exists_isUniversal`: the universal derivation.
* `SatakeTheory.MainEquivalence.NaturalDerivation.IsUniversal.exists_comp_eq`: all derivations.
* `SatakeTheory.MainEquivalence.NaturalDerivation.IsUniversal.exists_add_eq`: the universal one from
  two others.
-/

universe u

open CategoryTheory MonoidalCategory HopfAlgebra FDComod
open scoped TensorProduct
open _root_.MainEquivalence.LeviTwist (lieAction_dual_apply)

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakeTheory.MainEquivalence

section Values

variable {k : Type*} [Field k] {E V : Type*} [AddCommGroup E] [Module k E] [AddCommGroup V]
  [Module k V]

/-- The value of a tensor at a vector, as a linear map. -/
theorem rid_lTensor_eval (x : E) (y : V ⊗[k] Module.Dual k E) :
    TensorProduct.rid k V ((Module.Dual.eval k E x).lTensor V y) =
      dualTensorHom k E V (TensorProduct.comm k V (Module.Dual k E) y) x := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul v l => simp
  | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]

/-- A tensor with linear forms is known from its values. -/
theorem eq_of_rid_lTensor_eval_eq [Module.Finite k E] {y y' : V ⊗[k] Module.Dual k E}
    (h : ∀ x : E, TensorProduct.rid k V ((Module.Dual.eval k E x).lTensor V y) =
      TensorProduct.rid k V ((Module.Dual.eval k E x).lTensor V y')) : y = y' := by
  refine (TensorProduct.comm k V (Module.Dual k E)).injective
    ((dualTensorHomEquiv k E V).injective (LinearMap.ext fun x => ?_))
  have h := h x
  rwa [rid_lTensor_eval, rid_lTensor_eval] at h

/-- The values of a tensor on which two operators act. -/
theorem rid_lTensor_eval_add {x x' : E} {f : V →ₗ[k] V} {g : Module.Dual k E →ₗ[k] Module.Dual k E}
    (hg : ∀ l, g l x = -l x') (y : V ⊗[k] Module.Dual k E) :
    TensorProduct.rid k V ((Module.Dual.eval k E x).lTensor V
        ((f.rTensor (Module.Dual k E) + g.lTensor V) y)) =
      f (TensorProduct.rid k V ((Module.Dual.eval k E x).lTensor V y)) -
        TensorProduct.rid k V ((Module.Dual.eval k E x').lTensor V y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, sub_zero]
  | tmul v l => simp [hg, sub_eq_add_neg]
  | add y z hy hz =>
    simp only [map_add, hy, hz]
    abel

end Values

/-- The values of the Leibniz rule at a linear form on the coefficients. -/
theorem rid_lTensor_leibniz {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
    {V M S : FDComod k A} (x : V ⟶ V ⊗ S) (y : M ⟶ M ⊗ S) (φ : Module.Dual k S) (v : V) (m : M) :
    TensorProduct.rid k (V ⊗[k] M) (φ.lTensor (V ⊗[k] M)
        (Hom.toLinearMap (leibniz (𝟙 V) x (𝟙 M) y) (v ⊗ₜ[k] m))) =
      TensorProduct.rid k V (φ.lTensor V (Hom.toLinearMap x v)) ⊗ₜ[k] m +
        v ⊗ₜ[k] TensorProduct.rid k M (φ.lTensor M (Hom.toLinearMap y m)) := by
  have h₁ (z : (V ⊗[k] M) ⊗[k] S) : TensorProduct.rid k _ (φ.lTensor _ z) =
      TensorProduct.lid k _ (φ.rTensor _ (TensorProduct.comm k _ S z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul v s => rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  have h₂ (z : V ⊗[k] S) : TensorProduct.lid k _ (φ.rTensor _ (TensorProduct.assoc k S V M
      (TensorProduct.comm k V S z ⊗ₜ[k] m))) =
        TensorProduct.rid k V (φ.lTensor V z) ⊗ₜ[k] m := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul]
    | tmul v s => simp [TensorProduct.smul_tmul']
    | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, hz, hw]
  have h₃ (z : M ⊗[k] S) : TensorProduct.lid k _ (φ.rTensor _ (TensorProduct.leftComm k V S M
      (v ⊗ₜ[k] TensorProduct.comm k M S z))) =
        v ⊗ₜ[k] TensorProduct.rid k M (φ.lTensor M z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | tmul m s => simp
    | add z w hz hw => simp only [map_add, TensorProduct.tmul_add, hz, hw]
  refine (h₁ _).trans ?_
  refine (congrArg (fun z => TensorProduct.lid k _ (φ.rTensor _ z)) ((map_add
    (TensorProduct.comm k (V ⊗[k] M) S) _ _).trans (congrArg₂ (· + ·) (leibnizLeft_apply x v m)
      (leibnizRight_apply y v m)))).trans ?_
  rw [map_add, map_add, h₂, h₃]

/-- The map of a tensor with the Lie algebra, at a tensor with linear forms. -/
theorem comm_lTensor_formMap {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
    {V S : FDComod k A} (y : V ⊗[k] Module.Dual k (PointDerivation k A))
    (z : S ⊗[k] PointDerivation k A) :
    TensorProduct.comm k V S ((formMap z).lTensor V y) =
      (dualTensorHom k _ V (TensorProduct.comm k V _ y)).lTensor S z := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul v l =>
    rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, formMap_apply]
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul]
    | tmul s ξ => simp [TensorProduct.smul_tmul']
    | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, hz, hw]
  | add y w hy hw => simp only [map_add, hy, hw, LinearMap.lTensor_add, LinearMap.add_apply]

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- The Lie algebra acts on its linear forms by the transposes of the brackets. -/
theorem lieAction_coadjointComodule_apply (η ξ : PointDerivation k A)
    (l : Module.Dual k (PointDerivation k A)) : (show Module.Dual k (PointDerivation k A) from
      (coadjointComodule k A).lieAction η l) ξ = -l ⁅η, ξ⁆ :=
  (lieAction_dual_apply (adjointComodule k A) η l ξ).trans
    (congrArg (fun x => -l x) (lieAction_adjointComodule η ξ))

/-- The actions of the Lie algebra on a vector, as a tensor with linear forms. -/
def lieTensorOrbit (V : FDComod.{u, u} k A) : V →ₗ[k] V ⊗[k] coadjointComodule k A :=
  have : Module.Finite k (PointDerivation k A) := (adjointComodule k A).isFinite
  (TensorProduct.comm k (Module.Dual k (PointDerivation k A)) V).toLinearMap ∘ₗ
    (dualTensorHomEquiv k (PointDerivation k A) V).symm.toLinearMap ∘ₗ
      V.lieAction.toLinearMap.flip

/-- The values are the actions. -/
theorem rid_lTensor_lieTensorOrbit (V : FDComod.{u, u} k A) (ξ : PointDerivation k A) (v : V) :
    TensorProduct.rid k V ((Module.Dual.eval k (PointDerivation k A) ξ).lTensor V
      (lieTensorOrbit V v)) = V.lieAction ξ v := by
  have : Module.Finite k (PointDerivation k A) := (adjointComodule k A).isFinite
  refine (rid_lTensor_eval ξ _).trans ((congrArg (dualTensorHom k (PointDerivation k A) V · ξ)
    ((TensorProduct.comm k (Module.Dual k (PointDerivation k A)) V).symm_apply_apply _)).trans ?_)
  exact LinearMap.congr_fun ((dualTensorHomEquiv k (PointDerivation k A) V).apply_symm_apply
    (V.lieAction.toLinearMap.flip v)) ξ

/-- Linear forms that are killed by the map of a derivation are zero where the derivation
reaches. -/
theorem NaturalDerivation.Reaches.apply_eq_zero
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) (coadjointComodule k A)} (hw : w.IsUniversal)
    {Q : FDComod.{u, u} k A} {θ : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) Q}
    {q : coadjointComodule k A ⟶ Q} (hq : ∀ V, θ.app V = w.app V ≫ V ◁ q)
    {ξ : PointDerivation k A} (hξ : θ.Reaches ξ) {l : Module.Dual k (PointDerivation k A)}
    (hl : Hom.toLinearMap q l = 0) : l ξ = 0 := by
  have : Module.Finite k (PointDerivation k A) := (adjointComodule k A).isFinite
  obtain ⟨φ, hφ⟩ := hξ
  obtain ⟨ξ', hξ'⟩ := (Module.evalEquiv k (PointDerivation k A)).surjective
    (φ ∘ₗ Hom.toLinearMap q)
  obtain rfl : ξ' = ξ := by
    refine PointDerivation.ext fun a => LinearMap.congr_fun (act_injective fun M =>
      LinearMap.ext fun v => ?_) a
    refine (hw M ξ' v).symm.trans (Eq.trans ?_ (hφ M v))
    rw [hq]
    exact congrArg (TensorProduct.rid k M) ((congrArg (fun f : Module.Dual k _ →ₗ[k] k =>
      f.lTensor M (Hom.toLinearMap (w.app M) v)) hξ').trans (LinearMap.lTensor_comp_apply _ _ _ _))
  exact (LinearMap.congr_fun hξ' l).trans ((congrArg φ hl).trans (map_zero φ))

section Connected

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum A)]

/-- The tensors of a vector are a map of representations. -/
theorem lieTensorOrbit_mem (V : FDComod.{u, u} k A) :
    lieTensorOrbit V ∈ homSubmodule V (V ⊗ coadjointComodule k A) := by
  have : Module.Finite k (PointDerivation k A) := (adjointComodule k A).isFinite
  refine mem_homSubmodule_of_forall_lieAction fun η v =>
    eq_of_rid_lTensor_eval_eq fun ξ : PointDerivation k A => ?_
  have h : (TensorProduct.rid k V ((Module.Dual.eval k (PointDerivation k A) ξ).lTensor V
      ((V.tensorObj (coadjointComodule k A)).lieAction η (lieTensorOrbit V v)))) = _ :=
    (congrArg (fun f : V ⊗[k] Module.Dual k (PointDerivation k A) →ₗ[k]
        V ⊗[k] Module.Dual k (PointDerivation k A) => TensorProduct.rid k V
          ((Module.Dual.eval k (PointDerivation k A) ξ).lTensor V (f (lieTensorOrbit V v))))
      (lieAction_tensorObj V (coadjointComodule k A) η)).trans
    (rid_lTensor_eval_add (lieAction_coadjointComodule_apply η ξ) _)
  refine (rid_lTensor_lieTensorOrbit V ξ _).trans (Eq.trans ?_ h.symm)
  rw [rid_lTensor_lieTensorOrbit, rid_lTensor_lieTensorOrbit, lieAction_lie_apply]
  abel

namespace NaturalDerivation

/-- **The universal derivation exists.** -/
theorem exists_isUniversal :
    ∃ w : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) (coadjointComodule k A), w.IsUniversal := by
  have : Module.Finite k (PointDerivation k A) := (adjointComodule k A).isFinite
  let a (V : FDComod.{u, u} k A) : V ⟶ V ⊗ coadjointComodule k A :=
    ofHom (lieTensorOrbit V) (lieTensorOrbit_mem V)
  refine ⟨⟨a, fun {V M} f => ?_, fun V M => ?_⟩, rid_lTensor_lieTensorOrbit⟩
  · refine hom_ext (LinearMap.ext fun v =>
      eq_of_rid_lTensor_eval_eq fun ξ : PointDerivation k A => ?_)
    refine (rid_lTensor_lieTensorOrbit M ξ _).trans
      ((lieAction_comm_of_mem_homSubmodule _ _ f.2 ξ v).symm.trans ?_)
    exact (congrArg (Hom.toLinearMap f) (rid_lTensor_lieTensorOrbit V ξ v).symm).trans
      (rid_lTensor_rTensor (Hom.toLinearMap f) _ _).symm
  · change 𝟙 (V ⊗ M) ≫ _ = _ ≫ 𝟙 (V ⊗ M) ▷ _
    rw [Category.id_comp, id_whiskerRight, Category.comp_id]
    refine hom_ext (TensorProduct.ext' fun v m =>
      eq_of_rid_lTensor_eval_eq fun ξ : PointDerivation k A => ?_)
    refine (rid_lTensor_lieTensorOrbit (V.tensorObj M) ξ _).trans
      (Eq.trans ?_ (rid_lTensor_leibniz (a V) (a M)
        (Module.Dual.eval k (PointDerivation k A) ξ) v m).symm)
    refine (LinearMap.congr_fun (lieAction_tensorObj V M ξ) (v ⊗ₜ[k] m)).trans ?_
    exact congrArg₂ (fun a b => a ⊗ₜ[k] m + v ⊗ₜ[k] b) (rid_lTensor_lieTensorOrbit V ξ v).symm
      (rid_lTensor_lieTensorOrbit M ξ m).symm

/-- **All derivations come from the universal one.** -/
theorem IsUniversal.exists_comp_eq
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) (coadjointComodule k A)} (hw : w.IsUniversal)
    {S : FDComod.{u, u} k A} (θ : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) S) :
    ∃ q : coadjointComodule k A ⟶ S, ∀ V, θ.app V = w.app V ≫ V ◁ q := by
  obtain ⟨z, hz⟩ := exists_lieOrbit_eq θ
  have h₀ (η : PointDerivation k A) : lieTensor S η z = 0 := by
    refine eq_of_lTensor_lieOrbit_eq fun M v => ?_
    rw [lTensor_lieOrbit_lieTensor, map_zero, ← hz, ← hz, sub_eq_zero]
    exact (lieAction_comm_of_mem_homSubmodule _ _ (θ.app M ≫ (β_ M S).hom).2 η v).symm
  have hq : formMap z ∈ homSubmodule (coadjointComodule k A) S := by
    refine mem_homSubmodule_of_forall_lieAction fun η (l : Module.Dual k (PointDerivation k A)) =>
      ?_
    have hl (t : S ⊗[k] PointDerivation k A) : TensorProduct.rid k S (l.lTensor S
        (lieTensor S η t)) = S.lieAction η (formMap t l) -
          formMap t ((coadjointComodule k A).lieAction η l) := by
      have hl' (ξ : PointDerivation k A) := lieAction_coadjointComodule_apply η ξ l
      generalize (coadjointComodule k A).lieAction η l = l' at hl' ⊢
      rw [formMap_apply]
      refine Eq.trans ?_ (congrArg (_ - ·) (formMap_apply t l').symm)
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, sub_zero]
      | tmul s ξ =>
        refine Eq.trans ?_ (congrArg (fun c : k => S.lieAction η (l ξ • s) - c • s) (hl' ξ).symm)
        rw [neg_smul, sub_neg_eq_add, map_smul]
        simp [lieTensor]
      | add t u ht hu =>
        simp only [map_add, ht, hu]
        abel
    have h := hl z
    rw [h₀, map_zero, map_zero] at h
    exact (sub_eq_zero.1 h.symm).symm
  refine ⟨ofHom (formMap z) hq, fun V => hom_ext (LinearMap.ext fun v =>
    (TensorProduct.comm k V S).injective ((hz V v).trans ?_))⟩
  have h₁ : dualTensorHom k _ V (TensorProduct.comm k V _ (Hom.toLinearMap (w.app V) v)) =
      lieOrbit V v := LinearMap.ext fun ξ => (rid_lTensor_eval ξ _).symm.trans (hw V ξ v)
  rw [← h₁]
  exact (comm_lTensor_formMap _ z).symm

/-- **Derivations that reach the commutators and the centre give the universal one.** -/
theorem IsUniversal.exists_add_eq (hA : IsReductive k A)
    [TensorCat.IsSemisimple (FDComod.{u, u} k A)]
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) (coadjointComodule k A)} (hw : w.IsUniversal)
    {Q Q' : FDComod.{u, u} k A} {θ : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) Q}
    {θ' : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) Q'}
    (hθ : ∀ ξ ξ' : PointDerivation k A, θ.Reaches ⁅ξ, ξ'⁆)
    (hθ' : ∀ ξ : PointDerivation k A, (∀ ξ' : PointDerivation k A, ⁅ξ, ξ'⁆ = 0) → θ'.Reaches ξ) :
    ∃ (r : Q ⟶ coadjointComodule k A) (r' : Q' ⟶ coadjointComodule k A),
      ∀ V, w.app V = θ.app V ≫ V ◁ r + θ'.app V ≫ V ◁ r' := by
  obtain ⟨q, hq⟩ := hw.exists_comp_eq θ
  obtain ⟨q', hq'⟩ := hw.exists_comp_eq θ'
  have key {l : Module.Dual k (PointDerivation k A)} (h : Hom.toLinearMap q l = 0)
      (h' : Hom.toLinearMap q' l = 0) : l = 0 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, hz, y, hy, rfl⟩ := (LieSubmodule.mem_sup _ _ x).1
      ((LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center
        hA.radical_eq_center).sup_eq_top ▸ LieSubmodule.mem_top x)
    have h₁ : l z = 0 := (hθ' z fun ξ => by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k _ _ z).1 hz ξ, neg_zero]).apply_eq_zero
        hw hq' h'
    have h₂ : l y = 0 := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
      refine (Submodule.span_le (p := LinearMap.ker l)).2 ?_ hy
      rintro _ ⟨ξ, -, ξ', -, rfl⟩
      exact (hθ ξ ξ').apply_eq_zero hw hq h
    rw [map_add, h₁, h₂, add_zero, LinearMap.zero_apply]
  have : TensorCat.IsLocallyFinite k (FDComod k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k (Limits.biprod.lift q q')
  have h : q ≫ Limits.biprod.inl ≫ g + q' ≫ Limits.biprod.inr ≫ g = 𝟙 _ := by
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, ← Limits.biprod.lift_eq]
    have h₁ : (Limits.biprod.lift q q' ≫ g) ≫ q = q := by
      simpa using hg =≫ Limits.biprod.fst
    have h₂ : (Limits.biprod.lift q q' ≫ g) ≫ q' = q' := by
      simpa using hg =≫ Limits.biprod.snd
    generalize Limits.biprod.lift q q' ≫ g = e at h₁ h₂
    refine hom_ext (LinearMap.ext fun l => sub_eq_zero.1 (key ?_ ?_))
    · exact (map_sub _ _ _).trans (sub_eq_zero.2 (LinearMap.congr_fun
        (congrArg Hom.toLinearMap h₁) l))
    · exact (map_sub _ _ _).trans (sub_eq_zero.2 (LinearMap.congr_fun
        (congrArg Hom.toLinearMap h₂) l))
  refine ⟨Limits.biprod.inl ≫ g, Limits.biprod.inr ≫ g, fun V => ?_⟩
  rw [hq, hq', Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, ← Preadditive.comp_add,
    ← MonoidalPreadditive.whiskerLeft_add, h]
  simp

end NaturalDerivation

end Connected

end SatakeTheory.MainEquivalence

end
