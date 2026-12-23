import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Criterion
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ValueClasses
import Canon.Lemmas.SatakeTheory.Existence.Representations.SingleEquivalence
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass

/-!
# Sheaves of representations on the first power of a classifying stack

A sheaf on a classifying stack with the modules of a representation at the trivial torsors, pulled
back to the first power of the stack, is the sheaf of the representation.

## Main results

* `SatakeTheory.isRepresentationSheaf_powerEval`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors LanglandsStatement
  LanglandsTheory SatakeTheory.RepValue
open SSet.Truncated (mapHomotopyCategory)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W : Prestack k}

omit [CharZero k] in
/-- The map of classifying prestacks to the first power. -/
theorem powerClassifyingMap_one (η : classifyingPoints k H ⟶ W.obj) :
    powerClassifyingMap η 1 = powerClassifyingProj 0 ≫ η ≫ powerLift fun _ => 𝟙 _ :=
  powerEval_hom_ext fun i => by
    rw [powerClassifyingMap_powerEval, Category.assoc, Category.assoc, powerLift_powerEval,
      Category.comp_id, Subsingleton.elim i 0]

variable {η : classifyingPoints k H ⟶ W.obj}

/-- **The sheaf of a representation on the first power**: a sheaf with the modules of a
representation at the trivial torsors, pulled back to the first power, is that of the
representation. -/
theorem isRepresentationSheaf_powerEval
    {s : nerve (TrivialTorsors k H) ⟶ (dgPoints W : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) (V : FDComod.{u, u} k H)
    {x : (QCoh W : SSet.{u + 1}) _⦋0⦌} (hx : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (s ≫ sectionMap W x) (torsorModules (ComoduleTuple.single (degreeZero V)))) :
    IsRepresentationSheaf (powerClassifyingMap η 1) (PowerRepresentation.ofComodule V)
      ((underlyingPullback (ObjectProperty.homMk (powerEval W 1 0))).app _ x) := by
  have hT := isEquivalence_toAnimated (k := k)
  let j : W ⟶ prestackPower W 1 := ObjectProperty.homMk (powerLift fun _ => 𝟙 _)
  let ev : prestackPower W 1 ⟶ W := ObjectProperty.homMk (powerEval W 1 0)
  have hj : j ≫ ev = 𝟙 W := ObjectProperty.hom_ext _ (powerLift_powerEval _ 0)
  have := quasicategory_singleModules (k := k)
  have := animatedAlgebras.quasicategory k
  have := (prestackPower W 1).property.innerFibration
  have : Quasicategory (prestackPower W 1).points :=
    quasicategory_of_innerFibration (prestackPower W 1).proj
  -- the dg points of the power
  have hs' := (hs.comp_right j).areNaturallyEquivalent
  obtain ⟨β⟩ := hs'.nonempty_iso_hoFunctor
  -- the modules at them
  have hm : (s ≫ dgPointsMap j) ≫ sheafSingle ((underlyingPullback ev).app _ x) =
      s ≫ sheafSingle x := by
    refine (cancel_mono (singleModules k).ι).1 ?_
    rw [Category.assoc, Category.assoc, Category.assoc, sheafSingle, sheafSingle,
      Subcomplex.lift_ι, Subcomplex.lift_ι, sectionMap_pullback, ← Category.assoc (dgPointsMap j),
      ← dgPointsMap_comp, hj, dgPointsMap_id, Category.id_comp]
  have hx' : AreNaturallyEquivalent (s ≫ sheafSingle x) (singleTorsorModules V) :=
    areNaturallyEquivalent_singleModules (by
      rwa [Category.assoc, sheafSingle, Subcomplex.lift_ι, singleTorsorModules, Subcomplex.lift_ι])
  obtain ⟨γ⟩ := hx'.nonempty_iso_hoFunctor
  have hη : (powerClassifyingMap η 1).left =
      nerveMap (oneTorsor k H) ≫ η.left ≫ Hom.points j :=
    congrArg (fun g => g.left) (powerClassifyingMap_one η)
  refine isRepresentationSheaf_of_lifts (S := oneTorsor k H ⋙ nerveToHo ⋙
    mapHomotopyCategory ((truncation 2).map (s ≫ dgPointsMap j))) ?_ hT ?_
  · exact Functor.isoWhiskerLeft (oneTorsor k H) (Functor.isoWhiskerLeft nerveToHo
      (eqToIso (mapHomotopyCategory_comp _ _).symm ≪≫ β.symm)) ≪≫
        eqToIso ((comp_nerveToHo_map (oneTorsor k H) (η.left ≫ Hom.points j)).trans
          (congrArg (fun t => nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map t)) hη.symm))
  · have e := (congrArg (fun t => mapHomotopyCategory ((truncation 2).map t)) hm.symm).trans
      (mapHomotopyCategory_comp (s ≫ dgPointsMap j) (sheafSingle ((underlyingPullback ev).app _ x)))
    exact (hasActionClasses_singleTorsorModules V).of_iso (Functor.isoWhiskerLeft (oneTorsor k H)
      (Functor.isoWhiskerLeft nerveToHo (γ.symm ≪≫ eqToIso e)))

end SatakeTheory

end
