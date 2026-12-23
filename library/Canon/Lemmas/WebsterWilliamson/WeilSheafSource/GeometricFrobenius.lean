import Canon.Lemmas.EtaleDuality.EtaleBaseChange
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.BaseChangeAut
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.FrobeniusPairs
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.PushFrobenius
import Canon.StatementNotions.WebsterWilliamson.Charts.Site

/-!
# The Frobenius morphism and the Frobenius automorphism

Let `X₀` be a scheme over a finite field `k`, and let `X` be its base change to an algebraic
extension `F` of `k`. The Frobenius morphism `Fr : X ⟶ X` is linear over `F`. Its composition with
the automorphism of `X` that belongs to the Frobenius automorphism of `F` is the Frobenius morphism
of `X` as a scheme over `k`, which does not change étale sheaves. So the inverse image under `Fr` is
the direct image under this automorphism.

## Main definitions

* `WebsterWilliamson.SmallSite.pullGeometricFrobeniusIso p X F R`: the isomorphism.

## Main results

* `WebsterWilliamson.SmallSite.unit_pullGeometricFrobeniusIso`: the adjoint of the isomorphism.
* `WebsterWilliamson.SmallSite.unit_pullGeometricFrobeniusIso_app`: its value on an étale scheme.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry EtaleDuality ComplementaryLemmas.EtaleFrobenius

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack

variable {k : Type} [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (X : Over (Spec (.of k))) (F : Type) [Field F] [Algebra k F]

theorem geometricFrobenius_fst : geometricFrobenius p X F ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ Scheme.frobeniusOver p X.hom :=
  pullback.lift_fst _ _ _

theorem geometricFrobenius_snd : geometricFrobenius p X F ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

variable [Algebra.IsAlgebraic k F]

/-- The Frobenius morphism of an algebraic extension of a finite field is its Frobenius
automorphism. -/
theorem frobeniusOver_algebraMap :
    Scheme.frobeniusOver p (Spec.map (CommRingCat.ofHom (algebraMap k F))) =
      Spec.map (CommRingCat.ofHom (Chart.frobenius k F).toAlgHom.toRingHom) := by
  refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
  obtain ⟨c, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of F)).inv).surjective a
  rw [frobeniusOver_appTop]
  refine (map_pow (Scheme.ΓSpecIso (.of F)).inv.hom c _).symm.trans ?_
  exact congr(($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
    (Chart.frobenius k F).toAlgHom.toRingHom))).hom c)

/-- The Frobenius morphism over `k` of the base change is the composition of the Frobenius
morphism, which is linear over `F`, and of the Frobenius automorphism of `F`. -/
theorem baseChangeAut_comp_geometricFrobenius :
    baseChangeAut X F (Chart.frobenius k F) ≫ geometricFrobenius p X F =
      Scheme.frobeniusOver p (pullback.fst X.hom _ ≫ X.hom) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, geometricFrobenius_fst, ← Category.assoc, baseChangeAut_fst,
      frobeniusOver_comp]
  · have h : pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k F))) ≫ X.hom =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k F)) := pullback.condition
    rw [Category.assoc, geometricFrobenius_snd, baseChangeAut_snd, h, frobeniusOver_comp,
      frobeniusOver_algebraMap]

/-- The Frobenius morphism and the Frobenius automorphism commute. -/
theorem geometricFrobenius_comp_baseChangeAut :
    geometricFrobenius p X F ≫ baseChangeAut X F (Chart.frobenius k F) =
      Scheme.frobeniusOver p (pullback.fst X.hom _ ≫ X.hom) := by
  rw [← baseChangeAut_comp_geometricFrobenius]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, geometricFrobenius_fst, baseChangeAut_fst, ← Category.assoc,
      baseChangeAut_fst, geometricFrobenius_fst]
  · rw [Category.assoc, Category.assoc, geometricFrobenius_snd, baseChangeAut_snd, ← Category.assoc,
      geometricFrobenius_snd]

variable (R : Type) [CommRing R]

/-- The direct images along the Frobenius automorphism of `F` and along the Frobenius morphism are
inverse to each other. -/
def pushFrobeniusEquivalence : EtaleSheaf R (baseChange X F) ≌ EtaleSheaf R (baseChange X F) :=
  (CategoryTheory.Equivalence.mk (EtaleSheaf.push R (geometricFrobenius p X F))
    (EtaleSheaf.push R (baseChangeAut X F (Chart.frobenius k F)))
    (pushFrobeniusOverIso p (pullback.fst X.hom _ ≫ X.hom) R ≪≫
      (EtaleSheaf.pushComp (geometricFrobenius_comp_baseChangeAut p X F)).symm)
    (EtaleSheaf.pushComp (baseChangeAut_comp_geometricFrobenius p X F) ≪≫
      (pushFrobeniusOverIso p (pullback.fst X.hom _ ≫ X.hom) R).symm)).symm

/-- The inverse image under the Frobenius morphism, which is linear over `F`, is the direct image
under the Frobenius automorphism of `F`. -/
def pullGeometricFrobeniusIso : EtaleSheaf.pull R (geometricFrobenius p X F) ≅
    EtaleSheaf.push R (baseChangeAut X F (Chart.frobenius k F)) :=
  (EtaleSheaf.pullPushAdj R _).leftAdjointUniq (pushFrobeniusEquivalence p X F R).toAdjunction

/-- The adjoint of the isomorphism. -/
theorem unit_pullGeometricFrobeniusIso (M : EtaleSheaf R (baseChange X F)) :
    (EtaleSheaf.pullPushAdj R _).unit.app M ≫ (EtaleSheaf.push R (geometricFrobenius p X F)).map
        ((pullGeometricFrobeniusIso p X F R).hom.app M) =
      (pushFrobeniusOverIso p (pullback.fst X.hom _ ≫ X.hom) R).hom.app M ≫
        (EtaleSheaf.pushComp (baseChangeAut_comp_geometricFrobenius p X F)).inv.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ M

/-- On an étale scheme `U`, the adjoint of the isomorphism is the inverse of the restriction along
the Frobenius morphism of `U`. -/
theorem unit_pullGeometricFrobeniusIso_app (M : EtaleSheaf R (baseChange X F))
    (U : (baseChange X F).Etale)
    (a : U ⟶ (baseChangeAut X F (Chart.frobenius k F)).etaleBaseChange.obj
      ((geometricFrobenius p X F).etaleBaseChange.obj U))
    (ha : (a.left ≫ pullback.fst _ _) ≫ pullback.fst _ _ =
      Scheme.frobeniusOver p (U.hom ≫ pullback.fst X.hom _ ≫ X.hom)) :
    ((EtaleSheaf.pullPushAdj R _).unit.app M ≫ (EtaleSheaf.push R (geometricFrobenius p X F)).map
        ((pullGeometricFrobeniusIso p X F R).hom.app M)).hom.app (op U) ≫ M.obj.map a.op = 𝟙 _ := by
  rw [unit_pullGeometricFrobeniusIso]
  let t := pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k F))) ≫ X.hom
  let c := (ComplementaryLemmas.etaleBaseChangeComp _ _ _
    (baseChangeAut_comp_geometricFrobenius p X F)).hom.app U
  have h : a ≫ c = (frobeniusBaseChange p t U).hom := by
    refine eq_frobeniusBaseChange p t (Eq.trans ?_ ha)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (a.left ≫ ·) (etaleBaseChangeComp_hom_app_left _ U)
  change (M.obj.map (frobeniusBaseChange p t U).inv.op ≫ M.obj.map c.op) ≫ M.obj.map a.op = _
  rw [← M.obj.map_comp, ← M.obj.map_comp, ← op_comp, ← op_comp, ← Category.assoc, h,
    Iso.hom_inv_id]
  exact M.obj.map_id _

end WebsterWilliamson.SmallSite
