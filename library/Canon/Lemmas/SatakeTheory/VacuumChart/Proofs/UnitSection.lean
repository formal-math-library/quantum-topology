import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToFunctor
import Canon.Lemmas.LanglandsSpectral.HK.CentrePullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.CentralScalars
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.UnitCrystal

/-!
# The centre acts trivially on the unit crystal

An element of the centre of a prestack acts on its crystals.  On the unit crystal, which is pulled
back from the point, it acts by one.  The module of the unit crystal on a chart is the module of
functions.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.centreActsBy_one_hoPull`: crystals which are pulled back.
* `SatakeTheory.CoarseFunctor.Joint.exists_unit_section`: the function one as a section.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)
open InfinityCat (hoFunctor_map_edgeHoClass)
open InfinityCat.MonoidAction (actEdge pushEdge pushEdge_id)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k}

/-- An element of the centre that is the identity on another prestack acts by one on crystals which
are pulled back from there. -/
theorem centreActsBy_one_hoPull {β : X.baseCenter} {G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hG : ∀ x, G.map (β.1.app x) = 𝟙 _) (V : StableHomotopy (isStableCategory_qcoh Y.deRham)) :
    CentreActsBy β ((hoPull (deRhamMap G)).obj V) 1 := by
  have key := hoFunctor_map_edgeHoClass _ _ _
    (LanglandsSpectral.underlyingPullback_actEdge G β 1 hG V.as.as)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at key
  have h : actEdge Y.centreAction Y.lift_basePoint_centreAction 1 V.as.as = SSet.Edge.id _ :=
    (congrArg (pushEdge Y.centreAction Y.lift_basePoint_centreAction _)
      (nerve.edgeMk_id _)).trans (pushEdge_id _ _ _)
  rw [h] at key
  refine Eq.trans (key.symm.trans ?_) (one_smul k (𝟙 ((hoPull (deRhamMap G)).obj V))).symm
  exact (congrArg _ (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
    (CategoryTheory.Functor.map_id _ _)

attribute [local instance] SmoothCrystals.functionsModule

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n))

include c

/-- The module of the unit crystal is the module of functions. -/
theorem nonempty_chartModule_unitObject_iso : Nonempty
    ((chartModule w).obj (unitObject X.deRham) ≅
      Transforms.functionsOf (k := k) (X.p.obj w)) := by
  refine (Transforms.nonempty_specCrystal_functions_iso c).elim fun e => ?_
  let C := ModuleCat.{u} (differentialOperators k (X.p.obj w))
  let E := crystal k (X.p.obj w)
  let M := Transforms.functionsOf (k := k) (X.p.obj w)
  have h : (chartRestriction w).obj (unitObject X.deRham) = unitObject _ :=
    hoPull_obj_unitObject _
  exact ⟨(DerivedCategory.homologyFunctor C 0).mapIso ((toComplex w).mapIso (eqToIso h ≪≫ e.symm) ≪≫
    E.asEquivalence.unitIso.symm.app _) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app M⟩

/-- **The function one as a section**, in a given degree, of a crystal on which the centre acts by
one. -/
theorem exists_unit_section (i : ℤ) :
    ∃ (U : StableHomotopy (isStableCategory_qcoh X.deRham)) (x : (chartCohomology w i).obj U),
      (∀ β : X.baseCenter, CentreActsBy β U 1) ∧
        ∀ D : differentialOperators k (X.p.obj w), D • x = 0 ↔ D.1 1 = 0 := by
  let Y : ClassicalPrestack k := ofFunctor ((Functor.const _).obj PUnit)
  let G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory := toFunctor (fun _ => PUnit.unit) fun _ => rfl
  let P := hoPull (deRhamMap G)
  let V := (unitObject Y.deRham)⟦-i⟧
  have hG (β : X.baseCenter) (x) : G.map (β.1.app x) = 𝟙 _ :=
    CategoryOfElements.ext _ _ _ (β.2 x)
  refine (StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Y.deRham)
    (hD := isStableCategory_qcoh X.deRham)
    (preservesSmallColimits_underlyingPullback_field (deRhamMap G))).elim fun h _ => ?_
  let e : (P.obj V)⟦i⟧ ≅ unitObject X.deRham := (P.commShiftIso i).symm.app V ≪≫
    P.mapIso ((shiftFunctorCompIsoId (StableHomotopy (isStableCategory_qcoh Y.deRham)) (-i) i
      (neg_add_cancel i)).app _) ≪≫ eqToIso (hoPull_obj_unitObject _)
  refine (nonempty_chartModule_shift_iso w (P.obj V) i).elim fun s =>
    (nonempty_chartModule_unitObject_iso c).elim fun m => ?_
  let l := (s.symm ≪≫ (chartModule w).mapIso e ≪≫ m).symm.toLinearEquiv
  exact ⟨P.obj V, l (1 : X.p.obj w), fun β => centreActsBy_one_hoPull (hG β) V, fun D =>
    (iff_of_eq (congrArg (· = 0) (l.map_smul D (1 : X.p.obj w)).symm)).trans l.map_eq_zero_iff⟩

end SatakeTheory.CoarseFunctor.Joint

end
