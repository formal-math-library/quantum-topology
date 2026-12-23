import Canon.Lemmas.Comodule.Covectors
import Canon.Lemmas.MainEquivalence.ConstantRank.TensorOperators
import Canon.Lemmas.MainEquivalence.Deformations.NaturalDerivation
import Canon.Lemmas.SemisimpleAbelian.Fusion

/-!
# Natural derivations of representations

Let `G` be a linearly reductive group.  The natural derivations of the representations of `G` with
coefficients in a representation `S` are the tensors of `S` with the Lie algebra.  One natural
derivation whose tensor reaches all of the Lie algebra gives all the others by composition.

## Main results

* `SatakeTheory.MainEquivalence.exists_lieOrbit_eq`: natural derivations are tensors with the Lie
  algebra.
* `SatakeTheory.MainEquivalence.NaturalDerivation.exists_eq_comp_contract`: all natural derivations
  come from one.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory FDComod HopfAlgebra MonoidalCategory

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakeTheory.MainEquivalence

section Derivations

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [HopfAlgebra k A]

/-- A map with coefficients on the first factor of a tensor product of representations. -/
theorem leibnizLeft_apply {V M S : FDComod k A} (x : V ⟶ V ⊗ S) (v : V) (m : M) :
    TensorProduct.comm k (V ⊗[k] M) S (Hom.toLinearMap (leibnizLeft x (𝟙 M)) (v ⊗ₜ[k] m)) =
      TensorProduct.assoc k S V M
        (TensorProduct.comm k V S (Hom.toLinearMap x v) ⊗ₜ[k] m) := by
  have key (z : V ⊗[k] S) : TensorProduct.comm k (V ⊗[k] M) S (Hom.toLinearMap
      (tensorμ V S M (𝟙_ (FDComod k A)) ≫ (V ⊗ M) ◁ (ρ_ S).hom) (z ⊗ₜ[k] (m ⊗ₜ[k] (1 : k)))) =
        TensorProduct.assoc k S V M (TensorProduct.comm k V S z ⊗ₜ[k] m) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | tmul v s =>
      change (((1 : k) • s) ⊗ₜ[k] (v ⊗ₜ[k] m) : S ⊗[k] (V ⊗[k] M)) = _
      rw [one_smul]
      rfl
    | add z w hz hw => simp only [TensorProduct.add_tmul, map_add, hz, hw]
  exact key (Hom.toLinearMap x v)

/-- A map with coefficients on the second factor of a tensor product of representations. -/
theorem leibnizRight_apply {V M S : FDComod k A} (y : M ⟶ M ⊗ S) (v : V) (m : M) :
    TensorProduct.comm k (V ⊗[k] M) S (Hom.toLinearMap (leibnizRight (𝟙 V) y) (v ⊗ₜ[k] m)) =
      TensorProduct.leftComm k V S M
        (v ⊗ₜ[k] TensorProduct.comm k M S (Hom.toLinearMap y m)) := by
  have key (z : M ⊗[k] S) : TensorProduct.comm k (V ⊗[k] M) S (Hom.toLinearMap
      (tensorμ V (𝟙_ (FDComod k A)) M S ≫ (V ⊗ M) ◁ (λ_ S).hom) ((v ⊗ₜ[k] (1 : k)) ⊗ₜ[k] z)) =
        TensorProduct.leftComm k V S M (v ⊗ₜ[k] TensorProduct.comm k M S z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | tmul m s =>
      change (((1 : k) • s) ⊗ₜ[k] (v ⊗ₜ[k] m) : S ⊗[k] (V ⊗[k] M)) = _
      rw [one_smul]
      rfl
    | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
  exact key (Hom.toLinearMap y m)

/-- **Natural derivations are tensors with the Lie algebra.** -/
theorem exists_lieOrbit_eq {S : FDComod k A} (θ : NaturalDerivation (𝟭 (FDComod k A)) S) :
    ∃ z : S ⊗[k] PointDerivation k A, ∀ (V : FDComod k A) (v : V),
      TensorProduct.comm k V S (Hom.toLinearMap (θ.app V) v) = (lieOrbit V v).lTensor S z := by
  refine (existsUnique_lTensor_lieAction_eq (fun V => (TensorProduct.comm k V S).toLinearMap ∘ₗ
    Hom.toLinearMap (θ.app V)) (fun {V M} f => ?_) fun V M v m => ?_).exists
  · refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun (congrArg Hom.toLinearMap (θ.naturality f)) v
    have h' := congrArg (TensorProduct.comm k M S) h
    refine Eq.trans ?_ h'.symm
    exact (TensorProduct.map_comm _ _ _)
  · refine (congrArg (fun f => TensorProduct.comm k (V ⊗[k] M) S
      (Hom.toLinearMap f (v ⊗ₜ[k] m))) (θ.app_tensor V M)).trans ?_
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (leibnizLeft_apply (θ.app V) v m)
      (leibnizRight_apply (θ.app M) v m))

/-- A tensor with the Lie algebra as a map from the linear forms on the Lie algebra. -/
def formMap {S : FDComod k A} (z : S ⊗[k] PointDerivation k A) :
    Module.Dual k (PointDerivation k A) →ₗ[k] S :=
  (TensorProduct.rid k S).toLinearMap ∘ₗ LinearMap.applyₗ z ∘ₗ
    LinearMap.lTensorHom (R := k) S

/-- The value at a linear form. -/
theorem formMap_apply {S : FDComod k A} (z : S ⊗[k] PointDerivation k A)
    (l : Module.Dual k (PointDerivation k A)) :
    formMap z l = TensorProduct.rid k S (l.lTensor S z) := rfl

/-- The values of a tensor are natural in the representation. -/
theorem formMap_rTensor {S S' : FDComod k A} (r : S →ₗ[k] S') (z : S ⊗[k] PointDerivation k A)
    (l : Module.Dual k (PointDerivation k A)) :
    formMap (r.rTensor (PointDerivation k A) z) l = r (formMap z l) := by
  rw [formMap_apply, formMap_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s ξ => exact (map_smul r _ _).symm
  | add z w hz hw => simp only [map_add, hz, hw]

/-- A tensor is known from its values at linear forms. -/
theorem formMap_injective {S : FDComod k A} {z z' : S ⊗[k] PointDerivation k A}
    (h : formMap z = formMap z') : z = z' := by
  have key (i : Fin (Module.finrank k S)) (l : Module.Dual k (PointDerivation k A))
      (z : S ⊗[k] PointDerivation k A) : (Module.finBasis k S).coord i (formMap z l) =
        l (tensorCoord (Module.finBasis k S) i _ z) := by
    rw [formMap_apply]
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s ξ => simp [tensorCoord, mul_comm]
    | add z w hz hw => simp only [map_add, hz, hw]
  rw [← sum_tmul_tensorCoord (Module.finBasis k S) z,
    ← sum_tmul_tensorCoord (Module.finBasis k S) z']
  refine Finset.sum_congr rfl fun i _ => congrArg (_ ⊗ₜ[k] ·) ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro l
  rw [map_sub, ← key, ← key, h, sub_self]

/-- Moving a representation to the other side, in terms of the pairing with its dual. -/
theorem tensorLeftHomEquiv_symm_apply {V V' S : FDComod k A} [ExactPairing V V'] (x : V ⟶ V ⊗ S)
    (ζ : V') (v : V) : Hom.toLinearMap ((tensorLeftHomEquiv V V V' S).symm x) (ζ ⊗ₜ[k] v) =
      TensorProduct.lid k S ((evalForm V V' ζ).rTensor S (Hom.toLinearMap x v)) := by
  have key (z : V ⊗[k] S) : Hom.toLinearMap ((α_ V' V S).inv ≫ (ε_ V V') ▷ S ≫ (λ_ S).hom)
      (ζ ⊗ₜ[k] z) = TensorProduct.lid k S ((evalForm V V' ζ).rTensor S z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | tmul v s => rfl
    | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
  exact key (Hom.toLinearMap x v)

/-- The matrix coefficients of the action of the Lie algebra. -/
def lieCoefficients (V V' : FDComod k A) [ExactPairing V V'] :
    PointDerivation k A →ₗ[k] Module.Dual k (V' ⊗[k] V) :=
  LinearMap.compRight k (Hom.toLinearMap (ε_ V V')) ∘ₗ LinearMap.lTensorHom V' ∘ₗ
    V.lieAction.toLinearMap

/-- Faithful representations have all matrix coefficients. -/
theorem lieCoefficients_injective {V V' : FDComod k A} [ExactPairing V V']
    (hV : Function.Injective V.lieAction) : Function.Injective (lieCoefficients V V') := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => hV ?_
  rw [map_zero]
  refine LinearMap.ext fun v => (LinearMap.IsPerfPair.bijective_right (evalForm V V')).1 ?_
  refine LinearMap.ext fun ζ => (LinearMap.congr_fun hξ (ζ ⊗ₜ[k] v)).trans ?_
  change (0 : k) = (evalForm V V').flip 0 ζ
  rw [map_zero, LinearMap.zero_apply]

/-- A natural derivation in terms of its tensor. -/
theorem tensorLeftHomEquiv_symm_eq_formMap {V V' S : FDComod k A} [ExactPairing V V']
    {x : V ⟶ V ⊗ S} {z : S ⊗[k] PointDerivation k A}
    (hz : ∀ v : V, TensorProduct.comm k V S (Hom.toLinearMap x v) = (lieOrbit V v).lTensor S z)
    (e : V' ⊗[k] V) : Hom.toLinearMap ((tensorLeftHomEquiv V V V' S).symm x) e =
      formMap z ((lieCoefficients V V').flip e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul ζ v =>
    rw [tensorLeftHomEquiv_symm_apply]
    have key (y : V ⊗[k] S) : TensorProduct.lid k S ((evalForm V V' ζ).rTensor S y) =
        TensorProduct.rid k S ((evalForm V V' ζ).lTensor S (TensorProduct.comm k V S y)) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul v s => rfl
      | add z w hz hw => simp only [map_add, hz, hw]
    rw [key, hz, ← LinearMap.comp_apply (LinearMap.lTensor S _), ← LinearMap.lTensor_comp]
    rfl
  | add z w hz hw => simp only [map_add, hz, hw]

/-- A tensor that reaches every vector of the Lie algebra has no linear form in its kernel. -/
theorem eq_zero_of_formMap_eq_zero {V Q : FDComod k A} (hV : Function.Injective V.lieAction)
    {w : V ⟶ V ⊗ Q} {q : Q ⊗[k] PointDerivation k A}
    (hq : ∀ v : V, TensorProduct.comm k V Q (Hom.toLinearMap w v) = (lieOrbit V v).lTensor Q q)
    (hw : ∀ ξ : PointDerivation k A, ∃ φ : Module.Dual k Q, ∀ v : V,
      TensorProduct.rid k V (φ.lTensor V (Hom.toLinearMap w v)) = V.lieAction ξ v)
    {l : Module.Dual k (PointDerivation k A)} (hl : formMap q l = 0) : l = 0 := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨φ, hφ⟩ := hw ξ
  have h₁ (y : V ⊗[k] Q) : TensorProduct.rid k V (φ.lTensor V y) =
      TensorProduct.lid k V (φ.rTensor V (TensorProduct.comm k V Q y)) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul v s => rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  have h₂ (v : V) (z : Q ⊗[k] PointDerivation k A) :
      TensorProduct.lid k V (φ.rTensor V ((lieOrbit V v).lTensor Q z)) =
        V.lieAction (TensorProduct.lid k _ (φ.rTensor _ z)) v := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul s η => simp [lieOrbit]
    | add z w hz hw => simp only [map_add, hz, hw, LinearMap.add_apply]
  have h₃ : TensorProduct.lid k _ (φ.rTensor _ q) = ξ := hV (LinearMap.ext fun v => by
    rw [← h₂, ← hq, ← h₁, hφ])
  have h₄ (z : Q ⊗[k] PointDerivation k A) :
      l (TensorProduct.lid k _ (φ.rTensor _ z)) = φ (formMap z l) := by
    rw [formMap_apply]
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s η => simp [mul_comm]
    | add z w hz hw => simp only [map_add, hz, hw]
  rw [← h₃, h₄, hl, map_zero, LinearMap.zero_apply]

end Derivations

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [TensorCat.IsSemisimple (FDComod.{u, u} k A)]

/-- **All natural derivations of representations come from one**, as soon as this one reaches every
vector of the Lie algebra. -/
theorem NaturalDerivation.exists_eq_comp_contract {V₀ V₀' Q : FDComod.{u, u} k A}
    [ExactPairing V₀ V₀'] (hV₀ : Function.Injective V₀.lieAction)
    (w : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) Q)
    (hw : ∀ ξ : PointDerivation k A, ∃ φ : Module.Dual k Q, ∀ v : V₀,
      TensorProduct.rid k V₀ (φ.lTensor V₀ (Hom.toLinearMap (w.app V₀) v)) = V₀.lieAction ξ v) :
    ∃ j : Q ⟶ V₀' ⊗ V₀, ∀ (S : FDComod.{u, u} k A)
      (θ : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) S) (V : FDComod.{u, u} k A),
        θ.app V = w.app V ≫ V ◁ (j ≫ (tensorLeftHomEquiv V₀ V₀ V₀' S).symm (θ.app V₀)) := by
  have : TensorCat.IsLocallyFinite k (FDComod k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  obtain ⟨q, hq⟩ := exists_lieOrbit_eq w
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k
    ((tensorLeftHomEquiv V₀ V₀ V₀' Q).symm (w.app V₀))
  have hs : Function.Surjective (lieCoefficients V₀ V₀').flip :=
    have : Module.Finite k (PointDerivation k A) := (adjointComodule k A).isFinite
    LinearMap.flip_surjective_iff₁.2 (lieCoefficients_injective hV₀)
  refine ⟨g, fun S θ V => ?_⟩
  obtain ⟨z, hz⟩ := exists_lieOrbit_eq θ
  have hr : (Hom.toLinearMap (g ≫ (tensorLeftHomEquiv V₀ V₀ V₀' S).symm (θ.app V₀))).rTensor _ q =
      z := by
    refine formMap_injective (LinearMap.ext fun l => ?_)
    obtain ⟨e, rfl⟩ := hs l
    rw [formMap_rTensor, ← tensorLeftHomEquiv_symm_eq_formMap (hq V₀)]
    refine (tensorLeftHomEquiv_symm_eq_formMap (hz V₀) _).trans (congrArg (formMap z) ?_)
    rw [← sub_eq_zero, ← map_sub]
    refine eq_zero_of_formMap_eq_zero hV₀ (hq V₀) hw ?_
    rw [← tensorLeftHomEquiv_symm_eq_formMap (hq V₀), map_sub, sub_eq_zero]
    exact LinearMap.congr_fun (congrArg Hom.toLinearMap hg) e
  generalize g ≫ (tensorLeftHomEquiv V₀ V₀ V₀' S).symm (θ.app V₀) = r at hr ⊢
  refine hom_ext (LinearMap.ext fun v => (TensorProduct.comm k V S).injective ?_)
  rw [hz, ← hr, ← LinearMap.comp_apply (LinearMap.lTensor S _), LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, ← hq]
  exact TensorProduct.map_comm _ _ _

end SatakeTheory.MainEquivalence
