import Canon.Lemmas.Algebra.Homology.DerivedCategory.KProjectiveDerived
import Canon.Lemmas.CategoryTheory.Localization.LeftDerivedOfResolution

/-!
# Left derived functors from functorial K-projective resolutions

If an abelian category has functorial K-projective resolutions, the derived functor of an additive
functor that is computed by K-projective complexes is its total left derived functor. Such
resolutions pass along equivalences.

## Main results

* `RefinedNotions.KProjective.isLeftDerivedFunctor`
* `RefinedNotions.KProjective.exists_resolution`
-/

universe w w' v v' u u'

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace RefinedNotions.KProjective

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

section Derived

variable [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]
  [(Qh (C := A)).IsRightAdjoint] (F : A ⥤ B) [F.Additive]

/-- The comparison of the derived functor of `F` with `F` on complexes. -/
def counit : Q ⋙ kProjectiveDerived F ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ Q :=
  Functor.whiskerRight (quotientCompQhIso A).inv (kProjectiveDerived F) ≫
    Functor.whiskerLeft (HomotopyCategory.quotient A (.up ℤ)) (Functor.whiskerRight
      (Adjunction.ofIsRightAdjoint (Qh (C := A))).counit (F.mapHomotopyCategory (.up ℤ) ⋙ Qh)) ≫
    (Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)) Qh ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) (quotientCompQhIso B)).hom

instance : (kProjectiveDerived F).Additive := by
  have := (Adjunction.ofIsRightAdjoint (Qh (C := A))).left_adjoint_additive
  infer_instance

/-- With functorial K-projective resolutions the derived functor of `F` is its total left derived
functor. -/
theorem isLeftDerivedFunctor {R : CochainComplex A ℤ ⥤ CochainComplex A ℤ} (ε : R ⟶ 𝟭 _)
    (hε : ∀ K, QuasiIso (ε.app K)) (hR : ∀ K, (R.obj K).IsKProjective) :
    (kProjectiveDerived F).IsLeftDerivedFunctor (counit F) (HomologicalComplex.quasiIso _ _) :=
  Functor.isLeftDerivedFunctor_of_isIso_app Q _ ε hε _ _ fun K => by
    have := hR K
    have := isIso_counit_of_isKProjective (R.obj K)
    have h : IsIso ((F.mapHomotopyCategory (.up ℤ) ⋙ Qh).map
      ((Adjunction.ofIsRightAdjoint (Qh (C := A))).counit.app
        ((HomotopyCategory.quotient A (.up ℤ)).obj (R.obj K)))) := inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@IsIso.comp_isIso _ _ _ _ _ _ _ h inferInstance)

end Derived

section Equivalence

variable (e : A ≌ B) [e.functor.Additive]

/-- Equivalences preserve K-projective complexes. -/
theorem isKProjective_map (P : CochainComplex A ℤ) [P.IsKProjective] :
    CochainComplex.IsKProjective ((e.functor.mapHomologicalComplex (.up ℤ)).obj P) where
  nonempty_homotopy_zero {L} f hL := by
    let adj := (e.mapHomologicalComplex (.up ℤ)).toAdjunction
    have hL' : ((e.inverse.mapHomologicalComplex (.up ℤ)).obj L).Acyclic := fun i =>
      (hL i).map e.inverse
    have h := CochainComplex.IsKProjective.homotopyZero (adj.homEquiv P L f) hL'
    exact ⟨(Homotopy.ofEq (((adj.homEquiv P L).symm_apply_apply f).symm.trans
      (adj.homEquiv_counit P L (adj.homEquiv P L f)))).trans
        (((e.functor.mapHomotopy h).compRight (adj.counit.app L)).trans (.ofEq (by
          rw [Functor.map_zero]
          exact zero_comp)))⟩

include e in
/-- Functorial K-projective resolutions pass along equivalences. -/
theorem exists_resolution {R : CochainComplex A ℤ ⥤ CochainComplex A ℤ} (ε : R ⟶ 𝟭 _)
    (hε : ∀ K, QuasiIso (ε.app K)) (hR : ∀ K, (R.obj K).IsKProjective) :
    ∃ (R' : CochainComplex B ℤ ⥤ CochainComplex B ℤ) (ε' : R' ⟶ 𝟭 _), (∀ K, QuasiIso (ε'.app K)) ∧
      ∀ K, (R'.obj K).IsKProjective := by
  let E := e.mapHomologicalComplex (.up ℤ)
  refine ⟨E.inverse ⋙ R ⋙ E.functor,
    Functor.whiskerLeft E.inverse (Functor.whiskerRight ε E.functor) ≫ E.counit, fun K => ?_,
      fun K => ?_⟩
  · have := hε (E.inverse.obj K)
    have h : QuasiIso (E.functor.map (ε.app (E.inverse.obj K))) :=
      inferInstanceAs (QuasiIso ((e.functor.mapHomologicalComplex (.up ℤ)).map _))
    exact quasiIso_comp (E.functor.map (ε.app (E.inverse.obj K))) (E.counit.app K)
  · have := hR (E.inverse.obj K)
    exact isKProjective_map e (R.obj (E.inverse.obj K))

end Equivalence

end RefinedNotions.KProjective
