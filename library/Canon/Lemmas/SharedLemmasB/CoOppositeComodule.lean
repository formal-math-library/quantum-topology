import Canon.Comodule.Category
import Canon.Lemmas.Hopf.Cop
import Canon.RingTheory.Coalgebra.ComoduleCategory.Monoidal

/-!
# Right comodules and left comodules over the co-opposite bialgebra

A right comodule over a bialgebra over a field is a left comodule over the co-opposite bialgebra,
by the flip of the factors of the coaction. This is an equivalence of the categories `Comod k A`
and `ComodCat k (Hopf.Cop k A)`, and it is monoidal: the tensor product of spaces, the unit and
all the structure maps are the same.

## Main definitions

* `SharedLemmasB.leftComoduleFunctor`: the functor from right comodules to left comodules.
* `SharedLemmasB.leftComoduleMonoidal`: its monoidal structure.

## Main results

* `SharedLemmasB.isEquivalence_leftComoduleFunctor`: the functor is an equivalence.
-/

noncomputable section

namespace SharedLemmasB

open CategoryTheory MonoidalCategory TensorProduct

section Flip

variable {k A M N : Type*} [CommRing k] [AddCommGroup A] [Module k A] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

/-- Two flips cancel. -/
theorem flip_flip_coaction (ρ : N →ₗ[k] M ⊗[k] A) :
    (TensorProduct.comm k A M).toLinearMap ∘ₗ (TensorProduct.comm k M A).toLinearMap ∘ₗ ρ = ρ :=
  LinearMap.ext fun _ => (TensorProduct.comm k M A).symm_apply_apply _

/-- A comultiplication with its legs exchanged, after the flip of the factors. -/
theorem assoc_flip_comm (δ : A →ₗ[k] A ⊗[k] A) (z : M ⊗[k] A) :
    TensorProduct.assoc k A A M (((TensorProduct.comm k A A).toLinearMap ∘ₗ δ).rTensor M
        (TensorProduct.comm k M A z)) =
      (TensorProduct.comm k M A).toLinearMap.lTensor A (TensorProduct.comm k (M ⊗[k] A) A
        ((TensorProduct.assoc k M A A).symm (δ.lTensor M z))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m a =>
    simp only [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    induction δ a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_tmul, tmul_add, hx, hy]
    | tmul a b => simp

/-- A coaction applied twice, with the factors flipped. -/
theorem lTensor_flip_comm (ρ : M →ₗ[k] M ⊗[k] A) (z : M ⊗[k] A) :
    ((TensorProduct.comm k M A).toLinearMap ∘ₗ ρ).lTensor A (TensorProduct.comm k M A z) =
      (TensorProduct.comm k M A).toLinearMap.lTensor A
        (TensorProduct.comm k (M ⊗[k] A) A (ρ.rTensor A z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m a => simp

/-- A right coaction is coassociative exactly if the flipped coaction is coassociative for the
comultiplication with exchanged legs. -/
theorem flip_coassoc_iff (δ : A →ₗ[k] A ⊗[k] A) {ρ : M →ₗ[k] M ⊗[k] A} {σ : M →ₗ[k] A ⊗[k] M}
    (h : (TensorProduct.comm k M A).toLinearMap ∘ₗ ρ = σ) :
    TensorProduct.assoc k A A M ∘ₗ ((TensorProduct.comm k A A).toLinearMap ∘ₗ δ).rTensor M ∘ₗ σ =
        σ.lTensor A ∘ₗ σ ↔
      (TensorProduct.assoc k M A A).toLinearMap ∘ₗ ρ.rTensor A ∘ₗ ρ = δ.lTensor M ∘ₗ ρ := by
  subst h
  simp only [LinearMap.ext_iff, LinearMap.comp_apply (M₂ := M ⊗[k] A), LinearMap.comp_apply,
    LinearEquiv.coe_coe, assoc_flip_comm, lTensor_flip_comm]
  exact forall_congr' fun x => ((TensorProduct.comm k M A).lTensor A).injective.eq_iff.trans
    ((TensorProduct.comm k _ A).injective.eq_iff.trans
      ((LinearEquiv.symm_apply_eq _).trans eq_comm))

/-- A right coaction is counital exactly if the flipped coaction is. -/
theorem flip_counit_iff (ε : A →ₗ[k] k) {ρ : M →ₗ[k] M ⊗[k] A} {σ : M →ₗ[k] A ⊗[k] M}
    (h : (TensorProduct.comm k M A).toLinearMap ∘ₗ ρ = σ) :
    TensorProduct.lid k M ∘ₗ ε.rTensor M ∘ₗ σ = LinearMap.id ↔
      ε.lTensor M ∘ₗ ρ = (TensorProduct.mk k M k).flip 1 := by
  subst h
  have h (z : M ⊗[k] A) : TensorProduct.lid k M (ε.rTensor M (TensorProduct.comm k M A z)) =
      TensorProduct.rid k M (ε.lTensor M z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m a => simp
  simp only [LinearMap.ext_iff, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  exact forall_congr' fun x => (LinearEquiv.eq_symm_apply _).symm

/-- A linear map commutes with two right coactions exactly if it commutes with the flipped
coactions. -/
theorem flip_comp_iff {ρ : M →ₗ[k] M ⊗[k] A} {σ : M →ₗ[k] A ⊗[k] M}
    (h : (TensorProduct.comm k M A).toLinearMap ∘ₗ ρ = σ) {ρ' : N →ₗ[k] N ⊗[k] A}
    {σ' : N →ₗ[k] A ⊗[k] N} (h' : (TensorProduct.comm k N A).toLinearMap ∘ₗ ρ' = σ')
    (f : M →ₗ[k] N) : σ' ∘ₗ f = f.lTensor A ∘ₗ σ ↔ ρ' ∘ₗ f = f.rTensor A ∘ₗ ρ := by
  subst h h'
  have h (z : M ⊗[k] A) : f.lTensor A (TensorProduct.comm k M A z) =
      TensorProduct.comm k N A (f.rTensor A z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m a => simp
  simp only [LinearMap.ext_iff, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  exact forall_congr' fun x => (TensorProduct.comm k N A).injective.eq_iff

end Flip

universe u

variable {k A : Type u} [Field k] [Ring A] [Bialgebra k A]

/-- A right comodule as a left comodule over the co-opposite bialgebra. -/
def toLeftComodule (M : Comod.{u, u, u} k A) : ComodCat.{u} k (Hopf.Cop k A) where
  carrier := ModuleCat.of k M.carrier
  comodule :=
    { coact := (TensorProduct.comm k M.carrier A).toLinearMap ∘ₗ M.coact
      coassoc := (flip_coassoc_iff _ rfl).2 M.coassoc
      counit_coact := (flip_counit_iff _ rfl).2 M.counit }

/-- A left comodule over the co-opposite bialgebra as a right comodule. -/
def toRightComodule (P : ComodCat.{u} k (Hopf.Cop k A)) : Comod.{u, u, u} k A where
  carrier := P.carrier
  coact := (TensorProduct.comm k A P.carrier).toLinearMap ∘ₗ P.comodule.coact
  coassoc := (flip_coassoc_iff _ (flip_flip_coaction _)).1 P.comodule.coassoc
  counit := (flip_counit_iff _ (flip_flip_coaction _)).1 P.comodule.counit_coact

/-- A left comodule, flipped twice. -/
def flipFlipIso (P : ComodCat.{u} k (Hopf.Cop k A)) : toLeftComodule (toRightComodule P) ≅ P :=
  have h : P.comodule.coact ∘ₗ (LinearEquiv.refl k P.carrier).toLinearMap =
      (LinearEquiv.refl k P.carrier).toLinearMap.lTensor (Hopf.Cop k A) ∘ₗ
        (TensorProduct.comm k P.carrier (Hopf.Cop k A)).toLinearMap ∘ₗ
          (TensorProduct.comm k (Hopf.Cop k A) P.carrier).toLinearMap ∘ₗ P.comodule.coact := by
    rw [flip_flip_coaction, LinearEquiv.refl_toLinearMap, LinearMap.lTensor_id]
    rfl
  ComodCat.isoOfLinearEquiv (P := toLeftComodule (toRightComodule P))
    (LinearEquiv.refl k P.carrier) h

variable (k A) in
/-- The functor from right comodules to left comodules over the co-opposite bialgebra. The spaces
and the linear maps are unchanged. -/
def leftComoduleFunctor : Comod.{u, u, u} k A ⥤ ComodCat.{u} k (Hopf.Cop k A) where
  obj := toLeftComodule
  map f := ⟨f.1, (flip_comp_iff rfl rfl _).2 f.2⟩

/-- The right comodules over a bialgebra and the left comodules over its co-opposite are equivalent
categories. -/
theorem isEquivalence_leftComoduleFunctor : (leftComoduleFunctor k A).IsEquivalence where
  faithful := ⟨fun {M N _ _} h => Comod.hom_ext
    (congrArg (fun t : toLeftComodule M ⟶ toLeftComodule N => t.1) h)⟩
  full := ⟨fun g => ⟨⟨g.1, (flip_comp_iff rfl rfl _).1 g.2⟩, rfl⟩⟩
  essSurj := ⟨fun P => ⟨toRightComodule P, ⟨flipFlipIso P⟩⟩⟩

/-- The coaction on a tensor product, flipped, is the coaction on the tensor product of the
flipped comodules. -/
theorem mulTensor_flip (M N : Comod.{u, u, u} k A) (z : M ⊗[k] A) (w : N ⊗[k] A) :
    ComoduleBraiding.mulTensor (TensorProduct.comm k M A z ⊗ₜ[k] TensorProduct.comm k N A w) =
      TensorProduct.comm k (M ⊗[k] N) A (Comod.mulTensor k M N A (z ⊗ₜ w)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul m a =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
    | tmul n b => simp

/-- The tensor product of two comodules, before and after the flip. -/
def flipTensorIso (M N : Comod.{u, u, u} k A) :
    toLeftComodule M ⊗ toLeftComodule N ≅ toLeftComodule (M ⊗ N) :=
  ComodCat.isoOfLinearEquiv (P := toLeftComodule M ⊗ toLeftComodule N)
    (Q := toLeftComodule (M ⊗ N)) (LinearEquiv.refl k (M.carrier ⊗[k] N.carrier)) <|
      TensorProduct.ext' fun x y => (mulTensor_flip M N (M.coact x) (N.coact y)).symm.trans
        (LinearMap.congr_fun (LinearMap.lTensor_id A (M.carrier ⊗[k] N.carrier)) _).symm

/-- The unit comodule, before and after the flip. -/
def flipUnitIso : 𝟙_ (ComodCat.{u} k (Hopf.Cop k A)) ≅ toLeftComodule (𝟙_ (Comod.{u, u, u} k A)) :=
  ComodCat.isoOfLinearEquiv (P := ComodCat.unitObj) (Q := toLeftComodule (Comod.unitObj k A))
    (LinearEquiv.refl k k) (LinearMap.ext_ring rfl)

variable (k A) in
/-- The functor from right comodules to left comodules over the co-opposite bialgebra is monoidal,
with identities as structure maps. -/
def leftComoduleMonoidal : (leftComoduleFunctor k A).CoreMonoidal where
  εIso := flipUnitIso
  μIso := flipTensorIso
  μIso_hom_natural_left _ _ := Subtype.ext (TensorProduct.ext' fun _ _ => rfl)
  μIso_hom_natural_right _ _ := Subtype.ext (TensorProduct.ext' fun _ _ => rfl)
  associativity M N P := Subtype.ext (TensorProduct.ext_threefold fun x y z =>
    Eq.trans (b := (x ⊗ₜ[k] (y ⊗ₜ[k] z) : M ⊗[k] (N ⊗[k] P))) rfl rfl)
  left_unitality _ := Subtype.ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := Subtype.ext (TensorProduct.ext' fun _ _ => rfl)

end SharedLemmasB
