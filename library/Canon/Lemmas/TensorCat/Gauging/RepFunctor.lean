/-
The embedding of the representations into an equivariantization, as a braided tensor functor.
-/
import Canon.Lemmas.CategoryTheory.DeEquivariantization.RepExample
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.EquivariantFusion.Fusion
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.Gauging.EquivariantBraiding
import Canon.Lemmas.TensorCat.Gauging.RepEmbedding
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapRep
import Canon.TensorCat.Gauging.EquivariantBraiding

/-!
# The embedding of the representations is a braided tensor functor

The functor `V ↦ V ⊗ 𝟙` to the equivariantization of a braided `G`-crossed category is braided
for the induced braiding, because the exchange behind a morphism from the unit object is given by
the unitors; on a fusion category it is a tensor functor.

* `TensorCat.repFunctorBraided`, `TensorCat.isTensorFunctor_repFunctor`.
* `TensorCat.isRepEmbeddingVia_repFunctor`: its vectors.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe w v u

/-- An additive functor from a semisimple locally finite category to a locally finite category is
exact. -/
theorem preservesFiniteLimits_and_colimits_of_isSemisimple (k : Type w) [Field k] {A : Type*}
    [Category A] [Preadditive A] [Linear k A] [IsLocallyFinite k A] [IsSemisimple A] {B : Type*}
    [Category B] [Preadditive B] [Linear k B] [IsLocallyFinite k B] (F : A ⥤ B) [F.Additive] :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := B)
  subst ha
  exact ⟨preservesFiniteLimits_of_isSemisimple k F,
    preservesFiniteColimits_of_isSemisimple k F⟩

section

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [HasFiniteBiproducts C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (S : BraidedGCrossed k G C)

open Gauging in
/-- The functor `V ↦ V ⊗ 𝟙` is compatible with the braidings. -/
theorem repμIso_braiding (V W : Rep.FinDim k G) :
    (repμIso (C := C) V W).hom ≫ repMap (β_ V W).hom =
      (S.flipIso (repObjCarrier V) (repObj S.action W)).hom ≫ (repμIso W V).hom := by
  have key : ∀ φ : repObjCarrier (C := C) V ⊗ repObjCarrier W ⟶
      repObjCarrier W ⊗ repObjCarrier V,
      (∀ j : 𝟙_ C ⟶ repObjCarrier V, j ▷ repObjCarrier W ≫ φ =
        (λ_ (repObjCarrier W)).hom ≫ (ρ_ (repObjCarrier W)).inv ≫ repObjCarrier W ◁ j) →
      (repμIso (C := C) V W).hom ≫ repMap (β_ V W).hom = φ ≫ (repμIso W V).hom := by
    intro φ hφ
    refine repCarrier_tensor_hom_ext fun x y => ?_
    rw [repVec_tensor_comp_repμIso_assoc, repVec_comp_repMap,
      Rep.FinDim.braiding_hom_hom_tmul, MonoidalCategory.tensorHom_def' (repVec C V x),
      Category.assoc, reassoc_of% hφ (repVec C V x), leftUnitor_naturality_assoc,
      Iso.inv_hom_id_assoc, rightUnitor_inv_naturality_assoc, ← unitors_inv_equal,
      ← repVec_tensor_comp_repμIso, MonoidalCategory.tensorHom_def (repVec C W y),
      Category.assoc]
  exact key _ fun j => S.whiskerRight_comp_flipIso_unit j (repObj S.action W)

open Gauging in
/-- The vectors of the multiples of the unit object exhibit the functor as the embedding of the
representations. -/
theorem isRepEmbeddingVia_repFunctor :
    Equivariant.IsRepEmbeddingVia (repFunctor (k := k) S.action) fun V => repVec C V := by
  refine ⟨fun V V' f x => (repVec_comp_repMap f x).symm, fun V X => ?_,
    fun V g x => ?_, ?_, fun V V' x x' => ?_⟩
  · refine ⟨fun h h' e => (isUnitMultiple_repVec V).hom_ext fun x => LinearMap.congr_fun e x,
      fun L => ⟨(isUnitMultiple_repVec V).desc L,
        LinearMap.ext fun x => (isUnitMultiple_repVec V).fac L x⟩⟩
  · calc ε (S.action.F g) ≫ (S.action.F g).map (repVec C V x) ≫ (repU S.action V g).hom
        = ε (S.action.F g) ≫ η (S.action.F g) ≫ repVec C V (V.obj.ρ g x) := by
          rw [map_repVec_comp_repU]
      _ = repVec C V (V.obj.ρ g x) := by rw [Functor.Monoidal.ε_η_assoc]
  · change repVec C (𝟙_ (Rep.FinDim k G)) (1 : k) = (repεIso (C := C) (k := k) (G := G)).hom
    rw [← smul_comp_repεIso (C := C) (1 : k), one_smul, Category.id_comp]
  · exact (repVec_tensor_comp_repμIso V V' x x').symm

/-- The functor `V ↦ V ⊗ 𝟙`, braided for the induced braiding. -/
@[instance_reducible]
noncomputable def repFunctorBraided :
    letI := S.equivariantBraidedCategory
    (Gauging.repFunctor (k := k) S.action).Braided :=
  letI := S.equivariantBraidedCategory
  { (Gauging.repFunctorMonoidal S.action : (Gauging.repFunctor (k := k) S.action).Monoidal) with
    braided := fun V W => Equivariant.hom_ext (repμIso_braiding S V W) }

/-- The functor `V ↦ V ⊗ 𝟙` into the equivariantization of a fusion category is a tensor
functor. -/
theorem isTensorFunctor_repFunctor [CharZero k] [Finite G] [IsFusion k C] :
    IsTensorFunctor k (Gauging.repFunctor (k := k) S.action) := by
  have hfus : IsFusion k (Equivariant S.action) := Equivariant.isFusion k S.action
  have hfaith := (Gauging.repFunctor_fullyFaithful (k := k) S.action IsFusion.unit_end).2
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have hfd : IsFusion k (FDRep k G) := fdRep_isFusion k G
  let J := Rep.FinDim.ofFDRep k G
  have : J.IsEquivalence := { }
  have : J.Additive := { }
  let F := Gauging.repFunctor (k := k) S.action
  have : F.Additive := Gauging.repFunctor_additive S.action
  obtain ⟨hlim, hcolim⟩ := preservesFiniteLimits_and_colimits_of_isSemisimple k (J ⋙ F)
  have e : J.inv ⋙ J ⋙ F ≅ F := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight J.asEquivalence.counitIso F ≪≫ F.leftUnitor
  have := comp_preservesFiniteLimits J.inv (J ⋙ F)
  have := comp_preservesFiniteColimits J.inv (J ⋙ F)
  exact ⟨inferInstance, Gauging.repFunctor_linear S.action, hfaith,
    ⟨fun J' _ _ => preservesLimitsOfShape_of_natIso e⟩,
    ⟨fun J' _ _ => preservesColimitsOfShape_of_natIso e⟩⟩

end

end TensorCat
