import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Purity
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Adjoint functors and equivalences of categories

Functors between equivalent categories that correspond to each other have adjoints that correspond
to each other, with units and counits that correspond.

## Main definitions

* `StatementNotions.WebsterWilliamson.unitSquare`, `counitSquare`: the composites with the adjoints.
* `StatementNotions.WebsterWilliamson.kernelUnitSquare`, `cokernelCounitSquare`: the kernels of the
  units and the cokernels of the counits.
-/

open CategoryTheory Functor Limits

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] {T : A ⥤ B}
  {U : A' ⥤ B'} {L : A ⥤ A'} {L' : B ⥤ B'} (α : L ⋙ U ≅ T ⋙ L')

section Right

variable {R : A' ⥤ A} {R' : B' ⥤ B} (adj : L ⊣ R) (adj' : L' ⊣ R')

theorem map_comp_mateEquiv {X : A} {Y : A'} (f : X ⟶ R.obj Y) :
    T.map f ≫ (mateEquiv adj adj' (.mk _ _ _ _ α.inv)).natTrans.app Y =
      adj'.homEquiv _ _ (α.inv.app X ≫ U.map ((adj.homEquiv _ _).symm f)) := by
  apply (adj'.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, map_comp,
    Category.assoc]
  refine (congrArg (_ ≫ ·) (mateEquiv_counit adj adj' (.mk _ _ _ _ α.inv) Y)).trans ?_
  refine (α.inv.naturality_assoc f _).trans ?_
  simp

variable [T.IsEquivalence] [U.Full] [U.Faithful]

instance : IsIso (mateEquiv adj adj' (.mk _ _ _ _ α.inv)).natTrans := by
  have (Y : A') : IsIso ((mateEquiv adj adj' (.mk _ _ _ _ α.inv)).natTrans.app Y) := by
    refine isIso_of_yoneda_map_bijective _ fun Z ↦ ?_
    let e := T.objObjPreimageIso Z
    let E₁ : (Z ⟶ T.obj (R.obj Y)) ≃ (_ ⟶ R.obj Y) :=
      e.homFromEquiv.symm.trans (FullyFaithful.ofFullyFaithful T).homEquiv.symm
    let E₂ : (T.objPreimage Z ⟶ R.obj Y) ≃ (Z ⟶ R'.obj (U.obj Y)) :=
      ((adj.homEquiv _ _).symm.trans (FullyFaithful.ofFullyFaithful U).homEquiv).trans
        ((α.app _).homFromEquiv.trans ((adj'.homEquiv _ _).trans e.homFromEquiv))
    have hE : (fun f ↦ f ≫ (mateEquiv adj adj' (.mk _ _ _ _ α.inv)).natTrans.app Y) =
        E₁.trans E₂ := by
      funext f
      obtain ⟨g, rfl⟩ := E₁.symm.surjective f
      exact ((Category.assoc _ _ _).trans (congrArg (e.inv ≫ ·)
        (map_comp_mateEquiv α adj adj' g))).trans (congrArg E₂ (E₁.apply_symm_apply g)).symm
    exact hE ▸ (E₁.trans E₂).bijective
  exact NatIso.isIso_of_isIso_app _

/-- A functor followed by its right adjoint, for functors that correspond under equivalences. -/
def unitSquare : (L ⋙ R) ⋙ T ≅ T ⋙ L' ⋙ R' :=
  isoWhiskerLeft L (asIso (mateEquiv adj adj' (.mk _ _ _ _ α.inv)).natTrans) ≪≫ isoWhiskerRight α R'

theorem unitSquare_hom_app (X : A) :
    T.map (adj.unit.app X) ≫ (unitSquare α adj adj').hom.app X = adj'.unit.app (T.obj X) := by
  have h := unit_mateEquiv adj adj' (.mk _ _ _ _ α.inv) X
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R'.map (α.hom.app X)) h).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  rw [← R'.map_comp]
  simp

end Right

section Left

variable {E : A' ⥤ A} {E' : B' ⥤ B} (adj : E ⊣ L) (adj' : E' ⊣ L')

theorem mateEquiv_symm_comp_map {X : A} {Y : A'} (f : E.obj Y ⟶ X) :
    ((mateEquiv adj adj').symm (.mk _ _ _ _ α.hom)).natTrans.app Y ≫ T.map f =
      (adj'.homEquiv _ _).symm (U.map (adj.homEquiv _ _ f) ≫ α.hom.app X) := by
  apply (adj'.homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, map_comp,
    ← Category.assoc]
  refine (congrArg (· ≫ _) (unit_mateEquiv_symm adj adj' (.mk _ _ _ _ α.hom) Y)).symm.trans ?_
  have := α.hom.naturality f
  simp_all

variable [T.IsEquivalence] [U.Full] [U.Faithful]

instance : IsIso ((mateEquiv adj adj').symm (.mk _ _ _ _ α.hom)).natTrans := by
  have (Y : A') : IsIso (((mateEquiv adj adj').symm (.mk _ _ _ _ α.hom)).natTrans.app Y) := by
    refine isIso_of_coyoneda_map_bijective _ fun Z ↦ ?_
    let e := T.objObjPreimageIso Z
    let E₁ : (T.obj (E.obj Y) ⟶ Z) ≃ (E.obj Y ⟶ _) :=
      e.homToEquiv.symm.trans (FullyFaithful.ofFullyFaithful T).homEquiv.symm
    let E₂ : (E.obj Y ⟶ T.objPreimage Z) ≃ (E'.obj (U.obj Y) ⟶ Z) :=
      ((adj.homEquiv _ _).trans (FullyFaithful.ofFullyFaithful U).homEquiv).trans
        ((α.app _).homToEquiv.trans ((adj'.homEquiv _ _).symm.trans e.homToEquiv))
    have hE : (fun f ↦ ((mateEquiv adj adj').symm (.mk _ _ _ _ α.hom)).natTrans.app Y ≫ f) =
        E₁.trans E₂ := by
      funext f
      obtain ⟨g, rfl⟩ := E₁.symm.surjective f
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.hom)
        (mateEquiv_symm_comp_map α adj adj' g))).trans (congrArg E₂ (E₁.apply_symm_apply g)).symm
    exact hE ▸ (E₁.trans E₂).bijective
  exact NatIso.isIso_of_isIso_app _

/-- A functor followed by its left adjoint, for functors that correspond under equivalences. -/
def counitSquare : (L ⋙ E) ⋙ T ≅ T ⋙ L' ⋙ E' :=
  isoWhiskerLeft L (asIso ((mateEquiv adj adj').symm (.mk _ _ _ _ α.hom)).natTrans).symm ≪≫
    isoWhiskerRight α E'

theorem counitSquare_hom_app (X : A) :
    (counitSquare α adj adj').hom.app X ≫ adj'.counit.app (T.obj X) = T.map (adj.counit.app X) := by
  have h := mateEquiv_counit_symm adj adj' (.mk _ _ _ _ α.hom) X
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Iso.inv_hom_id_app_assoc
    (asIso ((mateEquiv adj adj').symm (.mk _ _ _ _ α.hom)).natTrans) _ _))

end Left

section Kernel

variable [Abelian A] [Abelian B] [T.Additive] [T.IsEquivalence] [U.Full] [U.Faithful]

/-- The kernels of the units of adjunctions, for functors that correspond under equivalences. -/
def kernelUnitSquare {R : A' ⥤ A} {R' : B' ⥤ B} (adj : L ⊣ R) (adj' : L' ⊣ R') :
    kernel adj.unit ⋙ T ≅ T ⋙ kernel adj'.unit :=
  kernelCompIso (unitSquare α adj adj') (unitSquare_hom_app α adj adj')

/-- The cokernels of the counits of adjunctions, for functors that correspond under equivalences. -/
def cokernelCounitSquare {E : A' ⥤ A} {E' : B' ⥤ B} (adj : E ⊣ L) (adj' : E' ⊣ L') :
    cokernel adj.counit ⋙ T ≅ T ⋙ cokernel adj'.counit :=
  PreservesCokernel.iso ((Functor.whiskeringRight A A B).obj T) adj.counit ≪≫
    cokernel.mapIso (((Functor.whiskeringRight A A B).obj T).map adj.counit)
      (((Functor.whiskeringLeft A B B).obj T).map adj'.counit) (counitSquare α adj adj')
        (Iso.refl T) (NatTrans.ext (funext fun X ↦ (Category.comp_id _).trans
          (counitSquare_hom_app α adj adj' X).symm)) ≪≫
        (PreservesCokernel.iso ((Functor.whiskeringLeft A B B).obj T) adj'.counit).symm

end Kernel

end StatementNotions.WebsterWilliamson
