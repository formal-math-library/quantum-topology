import Canon.Lemmas.AlgebraicGeometry.QuotientStack.BaseChange
import Canon.Lemmas.AlgebraicGeometry.QuotientStack.PointsOver
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.SchemesBaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.SchemesSmooth
import Canon.StatementNotions.WebsterWilliamson.WeilSystem

/-!
# From the charts of a quotient stack to its lisse-étale site

Let the quotient stack `S` be the quotient of a scheme `X` by a group scheme `G`. The smooth maps to
`S` from affine schemes over `F` that lift to the space belong to the lisse-étale site of the base
change to `F` of the quotient stack of `G` acting on `X`.

## Main definitions

* `WebsterWilliamson.QuotientStack.SchemeAction.toSmoothOver`: the functor, fully faithful.
* `WebsterWilliamson.QuotientStack.SchemeAction.toSmoothOverConj`: it commutes with the
  automorphisms of `F`, for example with the Frobenius automorphism.
-/

open AlgebraicGeometry CategoryTheory Bicategory MonoidalCategory CartesianMonoidalCategory Opposite
open Pseudofunctor.CoGrothendieck ActionPoint

open scoped MonObj

noncomputable section

universe w

namespace WebsterWilliamson

variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F]

/-- The automorphism of the spectrum of `F` that an automorphism of `F` gives. -/
@[simps]
def specAut (σ : F ≃ₐ[k] F) : spec k F ≅ spec k F where
  hom := specMap σ.toAlgHom
  inv := specMap σ.symm.toAlgHom
  hom_inv_id := (specMap_comp ..).symm.trans ((congrArg specMap
    (AlgHom.ext σ.apply_symm_apply)).trans ((algSpec (.of k)).map_id _))
  inv_hom_id := (specMap_comp ..).symm.trans ((congrArg specMap
    (AlgHom.ext σ.symm_apply_apply)).trans ((algSpec (.of k)).map_id _))

namespace QuotientStack.SchemeAction

variable {S : QuotientStack k} {G X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  (P : S.SchemeAction G X) [Algebra.IsSeparable k F]

/-- A morphism between smooth maps to a quotient stack that lift to the space, as a morphism between
points of the space. -/
def totalMap {p q : LisseEtale S F} (f : p ⟶ q) :
    total.{w} (G := G) (P.pointEquiv p.ring p.point) ⟶ total (P.pointEquiv q.ring q.point) where
  base := specMap f.algHom
  fiber := ⟨P.groupEquiv p.ring f.translation, by
    refine (P.pointEquiv_smul ..).symm.trans ?_
    rw [f.translation_smul]
    exact P.pointEquiv_mapPoint ..⟩

theorem totalMap_id (p : LisseEtale S F) : totalMap.{w} P (𝟙 p) = 𝟙 _ :=
  total_hom_ext ((algSpec (.of k)).map_id _) (map_one (P.groupEquiv p.ring))

theorem totalMap_comp {p q r : LisseEtale S F} (f : p ⟶ q) (g : q ⟶ r) :
    totalMap.{w} P (f ≫ g) = totalMap P f ≫ totalMap P g := by
  refine total_hom_ext (specMap_comp g.algHom f.algHom) ?_
  rw [comp_val]
  refine (map_mul (P.groupEquiv p.ring) _ _).trans ?_
  rw [P.groupEquiv_mapGroup]
  rfl

theorem totalMap_base_comp {p q : LisseEtale S F} (f : p ⟶ q) :
    (totalMap.{w} P f).base ≫ specMap q.structureMap = specMap p.structureMap :=
  (specMap_comp q.structureMap f.algHom).symm.trans (congrArg specMap f.comp_structureMap)

theorem totalMap_injective (p q : LisseEtale S F) :
    Function.Injective (totalMap.{w} P : (p ⟶ q) → _) := fun _ _ h ↦
  LisseEtale.Hom.ext (specMap_injective congr(($h).base))
    ((P.groupEquiv p.ring).injective congr(($h).fiber.1))

theorem exists_totalMap_eq {p q : LisseEtale S F}
    (f : total.{w} (G := G) (P.pointEquiv p.ring p.point) ⟶ total (P.pointEquiv q.ring q.point))
    (hf : f.base ≫ specMap q.structureMap = specMap p.structureMap) :
    ∃ g : p ⟶ q, totalMap P g = f := by
  obtain ⟨a, ha⟩ := specMap_surjective f.base
  obtain ⟨b, hb⟩ := (P.groupEquiv p.ring).surjective f.fiber.1
  refine ⟨.mk a (specMap_injective ?_) b ((P.pointEquiv p.ring).injective ?_),
    total_hom_ext ha hb⟩
  · rw [specMap_comp, ha, hf]
  · rw [P.pointEquiv_smul, P.pointEquiv_mapPoint, ha, hb]
    exact f.fiber.2

theorem totalMap_conj (σ : F ≃ₐ[k] F) {p q : LisseEtale S F} (f : p ⟶ q) :
    totalMap.{w} P ((LisseEtale.conj σ).map f) = totalMap.{w} P f := by
  apply total_hom_ext
  · exact congrArg specMap (LisseEtale.algHom_conj_map σ f)
  · exact congrArg (P.groupEquiv p.ring) (LisseEtale.translation_conj_map σ f)

variable {M : LocallyDiscrete (Over (Spec (.of k)))ᵒᵖ ⥤ᵖ Cat.{0, w}}
  {φ : Pseudofunctor.StrongTrans (actionPrestack.{w} G X) M} (hφ : IsQuotientStack φ)
  [IsAffineHom G.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]

variable (F) in
/-- The smooth maps to a quotient stack from affine schemes over `F` that lift to the space belong
to the lisse-étale site of the base change to `F` of the stack. -/
def toSmoothOver : LisseEtale S F ⥤ SmoothOver ((forget M).baseProjection (spec k F)) where
  obj p := ⟨totalOver φ (P.pointEquiv p.ring p.point) (specMap p.structureMap),
    have := hφ.smooth
    (hφ.isSchematicAt_baseProjection_iff _ _).2
      ((P.isSmooth_iff p.structureMap p.finiteType p.point).1 p.isSmooth)⟩
  map f := ⟨totalOverMap φ (totalMap.{w} P f) (totalMap_base_comp.{w} P f)⟩
  map_id p := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
    ((congrArg (map φ).map (totalMap_id.{w} P p)).trans ((map φ).map_id _)))
  map_comp f g := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
    ((congrArg (map φ).map (totalMap_comp.{w} P f g)).trans ((map φ).map_comp _ _)))

instance : (P.toSmoothOver F hφ).Faithful where
  map_injective h :=
    have := hφ.faithful_map
    P.totalMap_injective _ _ ((map φ).map_injective congr(($h).hom.left))

instance : (P.toSmoothOver F hφ).Full where
  map_surjective f := by
    have := hφ.full_map
    obtain ⟨m, hm⟩ := (map φ).map_surjective f.hom.left
    obtain ⟨g, hg⟩ := P.exists_totalMap_eq m (by
      have := CostructuredArrow.w f.hom
      rw [← hm] at this
      exact this)
    exact ⟨g, ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
      ((congrArg (map φ).map hg).trans hm))⟩

/-- The functor to the lisse-étale site of the base change commutes with the automorphisms of `F`.
-/
def toSmoothOverConj (σ : F ≃ₐ[k] F) :
    P.toSmoothOver F hφ ⋙ SmoothOver.map _ (specAut σ) ≅
      LisseEtale.conj σ ⋙ P.toSmoothOver F hφ :=
  NatIso.ofComponents
    (fun p ↦ ObjectProperty.isoMk _ (mapTotalOver φ (P.pointEquiv p.ring p.point)
      (specMap p.structureMap) (specMap σ.toAlgHom) (specMap_comp σ.toAlgHom p.structureMap)))
    fun f ↦ ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ ((Category.comp_id _).trans
      ((congrArg (map φ).map (P.totalMap_conj σ f).symm).trans (Category.id_comp _).symm)))

end QuotientStack.SchemeAction

end WebsterWilliamson
