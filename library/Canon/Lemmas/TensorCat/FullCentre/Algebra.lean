/-
Commutativity and uniqueness of the full centre of a module category.
-/
import Canon.Lemmas.TensorCat.FullCentre.Basic
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# The full centre is commutative and unique

* `TensorCat.FullCentre.IsCounit.hom_ext`: morphisms into a full centre are determined by the
  action.
* `TensorCat.FullCentre.IsCounit.isCommMonObj`: a full centre is commutative: the braiding of the
  centre is the half-braiding, and the action commutes with the module structures.
* `TensorCat.FullCentre.IsCounit.exists_isMonHom`: every multiplicative unital action factors
  through the full centre by a morphism of algebras.
* `TensorCat.FullCentre.IsCounit.exists_iso`: two full centres of one module category are
  isomorphic algebras.
-/

universe w v u v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

noncomputable section

namespace TensorCat.FullCentre

open DrinfeldCenter (forget)
open ModFunctor (toCenter)
open KongZheng (pullNat mulNat natApp natApp_ext natApp_pullNat natApp_mulNat natApp_naturality)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- An action of an algebra commutes with the half-braiding of the algebra at itself. -/
theorem pullNat_halfBraiding_mulNat {L : DrinfeldCenter C}
    (e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)) :
    pullNat (DrinfeldCenter.halfBraiding L ((forget C).obj L)).hom (mulNat (toNat e) (toNat e)) =
      mulNat (toNat e) (toNat e) := by
  refine natApp_ext fun p => ?_
  rw [natApp_pullNat, natApp_mulNat]
  have h : (centerAction (toCenter L) ((forget C).obj L) p).inv ≫
      (forget C).obj L ⊴ₗ natApp (toNat e) p =
        natApp (toNat e) ((forget C).obj L ⊙ₗ p) :=
    (ModuleEnd.δₗ_natTrans e ((forget C).obj L) p).trans (Category.comp_id _)
  have h' := (congrArg (· ≫ natApp (toNat e) p) h).trans
    (natApp_naturality (toNat e) (natApp (toNat e) p)).symm
  simp only [centerAction_inv, Category.assoc] at h'
  rw [← cancel_epi (αₗ ((forget C).obj L) ((forget C).obj L) p).inv, Iso.inv_hom_id_assoc]
  exact h'

namespace IsCounit

variable {L : DrinfeldCenter C} [MonObj L]
  {e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)}

/-- Morphisms into a full centre agree when their restrictions of the action agree. -/
theorem hom_ext (he : IsCounit L e) {Z : DrinfeldCenter C} {g g' : Z ⟶ L}
    (h : pullNat ((forget C).map g) (toNat e) = pullNat ((forget C).map g') (toNat e)) :
    g = g' :=
  (he.bijective Z).1 (ModuleEnd.hom_ext fun p => congrArg (natApp · p) h)

/-- **A full centre is commutative.** -/
theorem isCommMonObj (he : IsCounit L e) : IsCommMonObj L where
  mul_comm := he.hom_ext (by
    rw [Functor.map_comp]
    refine (KongZheng.pullNat_comp _ _ _).trans ?_
    rw [he.map_mul]
    exact pullNat_halfBraiding_mulNat e)

/-- **The universal property of the full centre among acting algebras.** -/
theorem exists_isMonHom (he : IsCounit L e) {L' : DrinfeldCenter C} [MonObj L']
    (e' : centerObj k M (toCenter L') ⟶ 𝟙_ (ModuleEnd k C M))
    (hmul : pullNat ((forget C).map μ[L']) (toNat e') = mulNat (toNat e') (toNat e'))
    (hone : ∀ p : M, (forget C).map η[L'] ⊵ₗ p ≫ natApp (toNat e') p = (λₗ p).hom) :
    ∃ g : L' ⟶ L, IsMonHom g ∧ pullNat ((forget C).map g) (toNat e) = toNat e' := by
  obtain ⟨g, hg⟩ := (he.bijective L').2 e'
  have hg' : pullNat ((forget C).map g) (toNat e) = toNat e' := congrArg ModuleEnd.natTrans hg
  refine ⟨g, ⟨he.hom_ext ?_, he.hom_ext ?_⟩, hg'⟩
  · rw [Functor.map_comp, KongZheng.pullNat_comp, hg']
    refine natApp_ext fun p => ?_
    exact (hone p).trans (he.map_one p).symm
  · rw [Functor.map_comp, Functor.map_comp, KongZheng.pullNat_comp, hg', hmul,
      KongZheng.pullNat_comp, he.map_mul]
    refine Eq.trans ?_ (KongZheng.mulNat_pullNat ((forget C).map g) ((forget C).map g)
      (toNat e) (toNat e))
    rw [hg']

/-- **Two full centres of one module category are isomorphic algebras.** -/
theorem exists_iso (he : IsCounit L e) {L' : DrinfeldCenter C} [MonObj L']
    {e' : centerObj k M (toCenter L') ⟶ 𝟙_ (ModuleEnd k C M)} (he' : IsCounit L' e') :
    ∃ f : L ≅ L', IsMonHom f.hom ∧ pullNat ((forget C).map f.hom) (toNat e') = toNat e := by
  obtain ⟨g, hgm, hg⟩ := he'.exists_isMonHom e he.map_mul he.map_one
  obtain ⟨g', -, hg'⟩ := he.exists_isMonHom e' he'.map_mul he'.map_one
  refine ⟨⟨g, g', he.hom_ext ?_, he'.hom_ext ?_⟩, hgm, hg⟩
  · rw [Functor.map_comp, KongZheng.pullNat_comp, hg', hg, CategoryTheory.Functor.map_id]
    exact natApp_ext fun p => by simp [natApp_pullNat]
  · rw [Functor.map_comp, KongZheng.pullNat_comp, hg, hg', CategoryTheory.Functor.map_id]
    exact natApp_ext fun p => by simp [natApp_pullNat]

end IsCounit

end TensorCat.FullCentre
