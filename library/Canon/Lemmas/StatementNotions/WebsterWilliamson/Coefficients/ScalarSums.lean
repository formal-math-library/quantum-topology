import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Casimir
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.DerivedSums

/-!
# Weil sheaves after an extension of scalars

Let `O` be an algebra over `A` that is finite and free as a module, with a Frobenius form. An object
of the derived category of Weil sheaves over `A`, extended to `O` and restricted again, is a sum of
copies of the object. Every object over `O` is a direct summand of an extension of scalars, up to a
scalar.

## Main results

* `WebsterWilliamson.QuotientStack.isSum_scalarExtension`
* `WebsterWilliamson.QuotientStack.exists_comp_eq_smul_scalarExtension`
-/

open CategoryTheory Limits ModuleCat StatementNotions.WebsterWilliamson Opposite

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] (J : GrothendieckTopology C)
  {G : E ⥤ D} {H : D ⥤ E} (adj : G ⊣ H) [J.HasSheafCompose G] [J.HasSheafCompose H]

theorem sheafComposeAdjunction_counit_app (X : Sheaf J D) (p : Cᵒᵖ) :
    ((sheafComposeAdjunction J adj).counit.app X).hom.app p = adj.counit.app (X.obj.obj p) := by
  have h := Adjunction.map_restrictFullyFaithful_counit_app (adj.whiskerRight Cᵒᵖ)
    (fullyFaithfulSheafToPresheaf J E) (fullyFaithfulSheafToPresheaf J D)
    (L := sheafCompose J G) (R := sheafCompose J H) (Iso.refl _) (Iso.refl _) X
  refine congr(NatTrans.app $h p).trans ?_
  exact (Category.id_comp _).trans ((congrArg (· ≫ _) (G.map_id _)).trans
    ((Category.id_comp _).trans (by simp; rfl)))

theorem sheafComposeAdjunction_unit_app (X : Sheaf J E) (p : Cᵒᵖ) :
    ((sheafComposeAdjunction J adj).unit.app X).hom.app p = adj.unit.app (X.obj.obj p) := by
  have h := Adjunction.map_restrictFullyFaithful_unit_app (adj.whiskerRight Cᵒᵖ)
    (fullyFaithfulSheafToPresheaf J E) (fullyFaithfulSheafToPresheaf J D)
    (L := sheafCompose J G) (R := sheafCompose J H) (Iso.refl _) (Iso.refl _) X
  refine congr(NatTrans.app $h p).trans (Eq.trans ?_ (Category.comp_id _))
  exact congrArg₂ (· ≫ ·) (by simp) ((Category.comp_id _).trans (H.map_id _))

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {A O : Type} [CommRing A] [CommRing O] [Algebra A O]

/-- A linear form on an algebra gives maps from Weil sheaves to their extensions of scalars. -/
def extensionMap (t : O →ₗ[A] A) :
    𝟭 (WeilSheaf S F A) ⟶ scalarExtension S F A O ⋙ scalarRestriction S F A O where
  app M := ObjectProperty.homMk (Functor.whiskerLeft M.obj (coextendNat t))
  naturality _ _ f := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
    (coextendNat t).naturality (f.hom.app p)))

variable {S F} in
/-- The map that belongs to a scalar is the value at the scalar. -/
theorem scalarCounit_app (M : WeilSheaf S F A) (x : O) (p : (Chart S F)ᵒᵖ)
    (φ : ((scalarExtension S F A O).obj M).obj.obj p) :
    (Adjunction.scalarCounit (restrictionExtensionAdjunction S F A O) M x).hom.app p φ =
      CoextendScalars.equiv (algebraMap A O) (M.obj.obj p) φ x := by
  have h := congr($(sheafComposeAdjunction_counit_app (etaleTopology S F)
    (restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap A O)) M p) (x • φ))
  exact h.trans (congrArg (CoextendScalars.equiv (algebraMap A O) (M.obj.obj p) φ) (one_mul x))

instance : PreservesColimits (scalarRestriction S F A O) :=
  (restrictionExtensionAdjunction S F A O).leftAdjoint_preservesColimits

variable [Module.Free A O] [Module.Finite A O] [HasFrobeniusForm A O]

instance : PreservesLimits (scalarRestriction S F A O) :=
  (extensionRestrictionAdjunction S F A O).rightAdjoint_preservesLimits

variable {S F} in
/-- An object that is extended and restricted again is a sum of copies of the object. -/
theorem isSum_scalarExtension (X : DerivedCategory (WeilSheaf S F A)) :
    Adjunction.IsSum (restrictionExtensionAdjunction S F A O).mapDerived
      (Module.Free.chooseBasis A O) X := by
  classical
  let b := Module.Free.chooseBasis A O
  refine Adjunction.isSum_mapDerived _ (fun i ↦ extensionMap S F (b.coord i)) (fun M i j ↦ ?_)
    (fun M ↦ ?_) X
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
      (LinearMap.ext fun m ↦ ?_)))
    refine (scalarCounit_app M (b j) p _).trans ((congrArg (· • (m : M.obj.obj p))
      (show b.coord i (b j) = if i = j then 1 else 0 by
        rw [b.coord_apply, b.repr_self, Finsupp.single_apply]
        simp only [eq_comm])).trans ?_)
    split_ifs
    · exact one_smul ..
    · exact zero_smul ..
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_))
    let G : WeilSheaf S F A ⥤ ModuleCat.{0} A :=
      sheafToPresheaf _ _ ⋙ (evaluation (Chart S F)ᵒᵖ (ModuleCat.{0} A)).obj p
    refine (G.map_sum _ _).trans (ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_))
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    refine (Finset.sum_congr rfl fun i _ ↦ congrArg
      (((extensionMap S F (b.coord i)).app M).hom.app p) (scalarCounit_app M (b i) p φ)).trans
        (LinearMap.ext fun (y : O) ↦ ?_)
    let e := CoextendScalars.equiv (algebraMap A O) (M.obj.obj p)
    let ev : (coextendScalars (algebraMap A O)).obj (M.obj.obj p) →+ M.obj.obj p :=
      { toFun ψ := e ψ y
        map_zero' := rfl
        map_add' _ _ := rfl }
    refine (map_sum ev _ _).trans ?_
    have h := congrArg (e φ ∘ₗ (scalarModuleEquiv A O).symm.toLinearMap) (b.sum_repr y)
    rw [map_sum] at h
    exact (Finset.sum_congr rfl fun i _ ↦ (map_smul
      (e φ ∘ₗ (scalarModuleEquiv A O).symm.toLinearMap) (b.coord i y) (b i)).symm).trans h

variable (A O) in
/-- Every object is a summand of an extension of scalars, up to a scalar. -/
theorem exists_comp_eq_smul_scalarExtension [CharZero A] [Nontrivial O] :
    ∃ d : O, d ≠ 0 ∧ ∀ Y : DerivedCategory (WeilSheaf S F O),
      ∃ (i : Y ⟶ (scalarExtension S F A O).mapDerivedCategory.obj
        ((scalarRestriction S F A O).mapDerivedCategory.obj Y)) (r : _ ⟶ Y), i ≫ r = d • 𝟙 Y := by
  obtain ⟨β, hβ, h⟩ := exists_casimir A O
  let r : scalarRestriction S F A O ⋙ scalarExtension S F A O ⟶ 𝟭 _ :=
    { app M := ObjectProperty.homMk (Functor.whiskerLeft M.obj (casimirNat A β _ h))
      naturality _ _ f := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
        (casimirNat A β _ h).naturality (f.hom.app p))) }
  refine ⟨_, hβ, Adjunction.exists_comp_eq_smul_mapDerived
    (restrictionExtensionAdjunction S F A O).unit r fun M ↦ ?_⟩
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
    (LinearMap.ext fun m ↦ ?_)))
  have h := congr(r.app M |>.hom.app p |>.hom ($(sheafComposeAdjunction_unit_app (etaleTopology S F)
    (restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap A O)) M p) m))
  refine h.trans ((Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.sum_smul (f := fun i ↦ β i *
    Module.Free.chooseBasis A O i) (s := .univ) (x := (m : M.obj.obj p))).symm)
  exact (mul_smul _ _ _).symm

end WebsterWilliamson.QuotientStack
