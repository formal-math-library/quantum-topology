import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductOperators
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.DiagramImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.StructureSheafMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.BundleClasses
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection

/-!

A vector bundle on an affine prestack has no maps to the suspensions of a connective sheaf.  So a
vector bundle on a prestack has no maps of positive degree to the direct images of modules over the
algebra of a point.


* `SatakeTheory.MainEquivalence.subsingleton_tensorClass_hom`,
  `SatakeTheory.MainEquivalence.subsingleton_value_hom`: affine prestacks.
* `SatakeTheory.MainEquivalence.subsingleton_hom_image`: direct images of modules.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory.Tori SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {U : Prestack k} {n : ℤ}

/-- Tensoring with a class carries shifts to shifts. -/
theorem isShift_tensorClass (c : SheafClasses U) {x y : (QCoh U : SSet.{u + 1}) _⦋0⦌}
    (h : IsShift (QCoh U : SSet.{u + 1}) n x y) :
    IsShift (QCoh U : SSet.{u + 1}) n ((tensorClass c).obj (hoObj x)).as.as
      ((tensorClass c).obj (hoObj y)).as.as := by
  have := quasicategory_dgAlgebra k
  have := (isStableCategory_qcoh U).quasicategory
  have hf := (preservesColimitsInEachVariable_qcoh_of_field
    (isCoCartesianFamily_moduleFamilyProj k) U
      (Operators.exists_tensorProduct _).choose_spec).1 (exists_sheafClass_eq c).choose
  exact h.map fun _ _ => isSuspension_map ((preservesSmallColimits_iff _).1 hf _ fun _ =>
    inferInstance) fun _ => isZeroVertex_app_of_preservesSmallColimits hf
      (isStableCategory_qcoh U).exists_zero

/-- The shifts of a sheaf. -/
theorem isShift_shift (N : StableHomotopy (isStableCategory_qcoh U)) (n : ℤ) :
    IsShift (QCoh U : SSet.{u + 1}) n N.as.as (N⟦n⟧).as.as :=
  let := suspensionHasShift (isStableCategory_qcoh U)
  (isShift_iff (suspensionShiftIso _) (isStableCategory_qcoh U) n _ _).2 ⟨Iso.refl _⟩

variable {w : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
  {c : SheafClasses U} (hc : c ∈ bundleClasses U) (hn : 0 < n)

include hw hc hn

/-- **Vector bundles on an affine prestack** have no maps to the suspensions of connective sheaves.
-/
theorem subsingleton_tensorClass_hom {x y : (QCoh U : SSet.{u + 1}) _⦋0⦌}
    (hx : connectiveHo U (hoObj x)) (h : IsShift (QCoh U : SSet.{u + 1}) n x y) :
    Subsingleton ((tensorClass c).obj (Tori.unitSheaf U) ⟶ hoObj y) := by
  obtain ⟨c', hc', ⟨A⟩⟩ := exists_adjunction_bundle hc
  refine (A.homEquiv _ _).subsingleton_congr.2 ((subsingleton_structureSheaf_hom_iff hw _).2 ?_)
  exact (homologyVanishes_valueTuple_iff_of_isShift (isShift_tensorClass c' h) w 0).2 fun a =>
    connectiveHo_tensorClass hc' hx w a _ (by omega)

attribute [local instance] DivisionRing.toRatAlgebra

/-- The value of a vector bundle on an affine prestack has no maps to the suspensions of modules. -/
theorem subsingleton_value_hom {B : CommAlgCat.{u} k}
    (hB : (dgPoints.algebra U).app _ w = algebraVertex (resolvedObj k B)) (M : ModuleCat.{u} B)
    {K : StableHomotopy (isStableCategory_qcoh U)}
    (e : (tensorClass c).obj (Tori.unitSheaf U) ≅ K) :
    Subsingleton ((StableHomotopy.map _ (isStableCategory_moduleCategory _) (pointValue hB)).obj K ⟶
      ((ordinaryModules B).obj M)⟦n⟧) := by
  let V := StableHomotopy.map (isStableCategory_qcoh U) (isStableCategory_moduleCategory _)
    (pointValue hB)
  have : V.IsEquivalence := StableHomotopy.isEquivalence_map
    (isEquivalence_pointValue (isCoCartesianFamily_moduleFamilyProj k).1 hB hw)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh U)
    (hD := isStableCategory_moduleCategory _) (preservesSmallColimits_pointValue hB)
  let N := V.objPreimage ((ordinaryModules B).obj M)
  let i : V.obj N ≅ (ordinaryModules B).obj M := V.objObjPreimageIso _
  let O : StableHomotopy (isStableCategory_qcoh U) := hoObj (structureSheaf U)
  have hN : connectiveHo U N := connectiveHo_of_value hw fun a m hm => by
    refine (subsingleton_hom_iff_homologyVanishes hw (isShift_shift O m)).1 ?_ a
    refine ((Functor.FullyFaithful.ofFullyFaithful V).homEquiv.trans
      (((V.commShiftIso m).app O).homCongr i)).subsingleton_congr.2 ?_
    have hV : V.obj O = freeModule (resolvedObj k B) :=
      congrArg hoObj (pointValue_structureSheaf hB)
    change Subsingleton ((V.obj O)⟦m⟧ ⟶ _)
    rw [hV]
    exact ⟨fun f g => (hom_shift_ordinaryModules_eq_zero hm.ne M f).trans
      (hom_shift_ordinaryModules_eq_zero hm.ne M g).symm⟩
  exact ((e.homCongr (Iso.refl (N⟦n⟧))).trans
    ((Functor.FullyFaithful.ofFullyFaithful V).homEquiv.trans ((Iso.refl _).homCongr
      ((V.commShiftIso n).app N ≪≫ (shiftFunctor _ n).mapIso i)))).subsingleton_congr.1
        (subsingleton_tensorClass_hom hw hc hn hN (isShift_shift N n))

omit hw hc hn

variable {J : Type (u + 1)} [Category.{u} J] {D : J ⥤ CommAlgCat.{u} k} {Y : Prestack k}
  {x : (nerve J : SSet.{u + 1}) ⟶ Y.points}
  {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1})}

/-- **Vector bundles have no higher maps to direct images of modules.** -/
theorem subsingleton_hom_image (h : IsResolvedLift (nerveMap D) x s) {j : J}
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj j))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value j ⊣ G) (M : ModuleCat (D.obj j))
    {n : ℤ} (hn : 0 < n) {K : sheafColours Y} (hK : toSkeleton K ∈ bundleClasses Y) :
    Subsingleton (K ⟶ (toColours Y).obj (G.obj (((ordinaryModules _).obj M)⟦n⟧))) := by
  have : (toColours Y).IsEquivalence := Operators.isEquivalence_underlyingToColours (sheafTensor _)
  obtain ⟨ε, hε⟩ := h.exists_edge j
  obtain ⟨w, hw, hwv⟩ := exists_isStronglyInitial_pointSlice ε hε
  let t := pointSlice.toBase Y (x.app (op ⦋0⦌) (nerveEquiv.symm j))
  have hB : (dgPoints.algebra _).app _ w = algebraVertex (resolvedObj k (D.obj j)) := by
    rw [← h.algebra_app j, ← hwv, ← dgPointsMap_algebra t]
    rfl
  let K' := (toColours Y).objPreimage K
  let e : (toColours Y).obj K' ≅ K := (toColours Y).objObjPreimageIso K
  obtain ⟨e'⟩ := Tori.nonempty_tensorClass_obj_iso (a := structureSheaf _)
    (x := (underlyingPullback t).app _ K'.as.as) (c := pullbackClass t (toSkeleton K)) (by
      rw [sheafClass_structureSheaf, one_mul]
      exact (pullbackClass_sheafClass t _).symm.trans
        (congrArg _ (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨e⟩)))
  refine (((Functor.FullyFaithful.ofFullyFaithful (toColours Y)).homEquiv.trans
    (e.homCongr (Iso.refl _))).symm.trans (adj.homEquiv _ _).symm).subsingleton_congr.2 ?_
  rw [show h.value j = StableHomotopy.map (isStableCategory_qcoh Y) (isStableCategory_qcoh _)
    (underlyingPullback t) ⋙ StableHomotopy.map _ _ (pointValue hB) from (congrArg _
      (underlyingPullback_comp_pointValue _ hB hwv (h.algebra_app j)).symm).trans
        (StableHomotopy.map_comp _ _)]
  exact subsingleton_value_hom hw (pullbackClass_mem_bundleClasses t hK) hn hB M e'

end SatakeTheory.MainEquivalence

end
