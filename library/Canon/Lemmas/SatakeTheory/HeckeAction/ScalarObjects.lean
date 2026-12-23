import Canon.Lemmas.LanglandsTheory.SpectralFibre.SectionsToFibre
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ScalarFibration

/-!
# Scalars over one colour are complexes

The dg points over the identity of one scalar are the dg points of the point, so the objects of the
family of scalars over one colour are the sheaves on the point.

## Main results

* `SatakeTheory.exists_isEquivalence_scalars`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace SatakeTheory

/-- The identity operation of one scalar. -/
abbrev oneScalar : (nerve (Operation (𝟭 FinPtd.{u + 1}))) _⦋0⦌ :=
  nerveEquiv.symm (Operation.identity (π := 𝟭 FinPtd.{u + 1}) (FinPtd.of 1) (0 : Fin 1))

variable (k : Type u) [Field k]

/-- The dg points over the identity of one scalar. -/
abbrev identityScalars : SSet.{u + 1} :=
  pullback (SSet.const oneScalar : Δ[0] ⟶ _) (dgScalarsToOperation k)

/-- Their algebras and dg algebras are dg points of the point. -/
theorem range_identityScalars_le :
    Subcomplex.range (lift (pullback.snd _ _ ≫ pullback.fst _ _ ≫ snd _ _)
      (pullback.snd _ _ ≫ pullback.snd _ _) : identityScalars k ⟶ _) ≤
        Prestack.dgPoints (Prestack.point k) := by
  rintro d _ ⟨x, rfl⟩
  have h : (pullback.snd (SSet.const oneScalar : Δ[0] ⟶ _) (dgScalarsToOperation k) ≫
      pullback.fst _ _ ≫ snd _ _) ≫ 𝟙 _ =
        (pullback.snd _ _ ≫ pullback.snd _ _) ≫ toAnimated k := by
    rw [Category.comp_id, Category.assoc, pullback.condition]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) x

/-- The dg points over the identity of one scalar, as dg points of the point. -/
def identityScalarsToPoint :
    identityScalars k ⟶ (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) :=
  Subcomplex.lift _ (range_identityScalars_le k)

/-- The dg algebra stays the same. -/
theorem identityScalarsToPoint_algebra :
    identityScalarsToPoint k ≫ Prestack.dgPoints.algebra _ =
      pullback.snd _ _ ≫ pullback.snd _ _ :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

/-- The dg points of the point, over the identity of one scalar. -/
def pointToScalars : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) ⟶
    pullback (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k)) (toAnimated k) :=
  pullback.lift (lift (SSet.const oneScalar) ((Prestack.dgPoints _).ι ≫ fst _ _))
    ((Prestack.dgPoints _).ι ≫ snd _ _) ((lift_snd _ _).trans
      (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2)))

/-- Their operation is the identity of one scalar. -/
theorem pointToScalars_toOperation :
    pointToScalars k ≫ dgScalarsToOperation k = SSet.const oneScalar :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)

instance : IsIso (identityScalarsToPoint k) := by
  have h : identityScalarsToPoint k ≫ (Prestack.dgPoints _).ι =
      lift (pullback.snd _ _ ≫ pullback.fst _ _ ≫ snd _ _)
        (pullback.snd _ _ ≫ pullback.snd _ _) := Subcomplex.lift_ι _ _
  have h' : pullback.snd (SSet.const oneScalar : Δ[0] ⟶ _) (dgScalarsToOperation k) ≫
      dgScalarsToOperation k = SSet.const oneScalar :=
    pullback.condition.symm.trans (SSet.comp_const _ _)
  refine ⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (pointToScalars k)
    ((SSet.comp_const _ _).trans (pointToScalars_toOperation k).symm), ?_, ?_⟩
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (Category.id_comp _).symm))
    refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
    · refine Eq.trans ?_ (h'.symm.trans (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (_ ≫ ·) (pointToScalars_toOperation k)).trans (SSet.comp_const _ _)
    · refine Eq.trans (b := identityScalarsToPoint k ≫ (Prestack.dgPoints _).ι ≫ fst _ _) ?_ ?_
      · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
        exact congrArg (_ ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _))
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) h).trans
          ((lift_fst _ _).trans (Category.assoc _ _ _).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) h).trans (lift_snd _ _))
  · refine (cancel_mono (Subcomplex.ι _)).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
      (Eq.trans ?_ (Category.id_comp _).symm))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans ((pullback.lift_fst_assoc _ _ _ _).trans
          (lift_snd _ _))))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)))

/-- **Complexes are the objects over one scalar**: the sheaves on the point are the fibre of the
family of scalars over one colour. -/
theorem exists_isEquivalence_scalars [CharZero k] :
    ∃ F : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ underlying (scalarFamily.proj k),
      InfinityCat.IsEquivalence F := by
  have := quasicategory_dgAlgebra k
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := (isCoCartesianFibration_scalarFamily k).1
  have : Quasicategory (fibre (correspondenceFamily.proj (dgScalarsToOperation k)
      (pullback.snd (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
        (toAnimated k)) (moduleFamilyProj k)) (nerveEquiv.symm (FinPtd.of 1)) : SSet.{u + 1}) :=
    quasicategory_fibre (scalarFamily.proj k) _
  exact ⟨_, LanglandsTheory.SpectralFibre.isEquivalence_sectionsToFibre
    (π := 𝟭 FinPtd.{u + 1}) (X := FinPtd.of 1) (r := (0 : Fin 1))
    (fun s => Subsingleton.elim (α := Fin 1) s 0) _ _ _ _ (identityScalarsToPoint k)
    (identityScalarsToPoint_algebra k) (isCoCartesianFamily_moduleFamilyProj k).1
    fun n => inferInstance⟩

end SatakeTheory

end
