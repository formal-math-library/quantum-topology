import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.UnitScalars

/-!
# Values of constant functions

Multiplication of a quasi-coherent sheaf by a scalar of the ground field acts on its value at a dg
point as multiplication by the scalar.  So the values of functions are linear over the ground field.

## Main results

* `SatakeTheory.CoarseFunctor.valueHomology_map_sectionScalar`: sheaves.
* `SatakeTheory.CoarseFunctor.functionAt_smul`: functions.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet DerivedGeometry InfinityCat
  DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Multiplication by a scalar on a module acts on homology as multiplication by it. -/
theorem homologyMap_scalarHom {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}
    (M : DGModule A.obj) (c : k) (m : M.homology 0) :
    DGModule.homologyMap (scalarHom M c) m = algebraMap k A.zeroHomology c • m := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective m
  rfl

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

section Sheaves

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ v = algebraVertex R)

/-- The value at a dg point as the evaluation of the section there. -/
theorem pointValue_ι : pointValue hR ≫ (underlying (modProj (algebraVertex R))).ι ≫
    (Mod (algebraVertex R)).ι = (underlying _).ι ≫
      coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) v := by
  refine (pointValue_incl hR).trans ?_
  ext d z
  rfl

/-- **Multiples of sheaves** by scalars act on their values as multiplication by the scalar. -/
theorem valueHomology_map_sectionScalar (M : StableHomotopy (isStableCategory_qcoh Y)) (c : k)
    (m : (Prestack.valueHomology hR).obj M) :
    (Prestack.valueHomology hR).map (sectionScalar M c) m =
      algebraMap k R.1.zeroHomology c • m := by
  let x := (pointValue hR).app _ M.as.as
  have key : ∀ {p : ℕ}, p = 1 → ∀ e : Edge M.as.as M.as.as, e =
      ((sectionScaling (dgPoints.algebra Y)).onFibre (NFin.pt 1)).scaleEdge (Edge.id M.as.as)
        (extendScalars fun _ : Fin p => c) →
      (moduleCategoryIncl R).app _ (e.map (pointValue hR)).edge =
        SemifreePair.edge (SemifreePair.ofHom (scalarHom (moduleOf R x).toDGModule c)) := by
    rintro p hp e rfl
    refine (congrArg ((moduleCategoryIncl R).app _) (app_scaleEdge (moduleOf R x) c v
      (pointValue_ι hR) (LanglandsTheory.moduleObject_moduleOf x).symm hp)).trans ?_
    exact (SemifreePair.edge_ofHom _).symm
  have h := valueHomology_map_homMk hR _ _ (key (congrArg (fun f : (QCoh Y : SSet.{u + 1}) ⟶
    NFin.{u + 1} => FinPtd.card (nerveEquiv (f.app (op ⦋0⦌) M.as.as)))
      (fibre_ι_comp (qcohProj Y) _)) _ rfl)
  refine ConcreteCategory.injective_of_mono_of_preservesPullback
    (valueHomologyObjIso hR M.as.as).hom ?_
  exact (ConcreteCategory.congr_hom h m).trans ((homologyMap_scalarHom _ c _).trans
    ((valueHomologyObjIso hR M.as.as).hom.hom.map_smul _ _).symm)

end Sheaves

variable (v) in
/-- The value of a constant function. -/
theorem functionValue_smul_one (c : k) :
    functionValue (unitObject Y) v (c • 1) = algebraMap k (sheafValue (unitObject Y) v).ring c := by
  have hR := algebra_eq_pointAlgebra Y v
  have key : ∀ W, pointHomology Y = W →
      ∀ m : ((W.obj (HomotopyCategory.mk v)).obj (unitObject Y)).module,
        ((W.obj (HomotopyCategory.mk v)).map (c • 𝟙 (unitObject Y))).map m =
          algebraMap k ((W.obj (HomotopyCategory.mk v)).obj (unitObject Y)).ring c • m := by
    rintro _ rfl m
    rw [← sectionScalar_unitObject]
    refine (valueHomology_map_sectionScalar hR (unitObject Y) c m).trans ?_
    exact congrArg (fun r : (((pointHomology Y).obj (HomotopyCategory.mk v)).obj
      (unitObject Y)).ring => r • m)
        ((eqToHom (sheafHomology_ring hR (unitObject Y)).symm).hom.commutes c)
  obtain ⟨r, hr, hr'⟩ := (hasUnit_unitValue v).exists_endValue_eq (c • 1)
  have h := (hasUnit_unitValue v).bijective_smul.1 (hr.trans (key _ (pointHomology_eq Y) _))
  exact (hr' (𝟙 _)).trans ((congrArg (fun f => f.ring.hom r)
    (((sheafValues Y).flip.obj (HomotopyCategory.mk v)).map_id (unitObject Y))).trans h)

/-- **Values of functions are linear** over the ground field. -/
theorem functionAt_smul {A : CommAlgCat.{u} k} (h : IsOverResolution v A) (c : k)
    (a : End (unitObject Y)) : functionAt h (c • a) = c • functionAt h a := by
  have h₁ : functionAt h (c • 1) = algebraMap k A c := by
    refine (congrArg (resolvedRing (unitObject Y) h) (functionValue_smul_one v c)).trans ?_
    rw [resolvedRing_apply, AlgHom.commutes]
    exact (congrArg (CommDGAlgCat.zeroHomologyOfAlgebraEquiv k A) ((CommDGAlgCat.zeroHomologyMap
      (resolutionProj ((degreeZeroAlgebras k).obj A))).commutes c)).trans
        ((CommDGAlgCat.zeroHomologyOfAlgebraEquiv k A).commutes c)
  rw [← one_mul a, ← smul_mul_assoc, map_mul, h₁, one_mul, Algebra.smul_def]

end SatakeTheory.CoarseFunctor

end
