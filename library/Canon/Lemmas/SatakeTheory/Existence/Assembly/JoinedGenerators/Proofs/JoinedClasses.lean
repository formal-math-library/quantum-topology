import Canon.Lemmas.SatakeTheory.Existence.Assembly.HalfTwist.Proofs.StepObjects
import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.FinalJoins
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.JoinClasses

/-!
# Classes of joins of copies

A class of sheaves on `W` gives an object over one step on the spectral space.  The join of copies
of this object, one for each label of a colour, has the product of the copies at the labels as its
class.

## Main definitions and results

* `SatakeTheory.stepLabelEquiv`: the labels of a colour, from the steps that join to it.
* `SatakeTheory.exists_isStronglyCocartesian_joinLabels`: joins from classes.
* `SatakeTheory.IsJoinOf.colourClass_eq`: the classes of joins of copies.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
  LanglandsTheory FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke (colourIdentity)

noncomputable section

namespace SatakeTheory

variable {d : FactorisationColour.{u + 1}}

/-- All steps go to the only colour. -/
theorem joinIndex_single (i : Fin (labelCount (single d))) :
    joinIndex (single d) i = some (0 : Fin 1) :=
  congrArg some (Subsingleton.elim (α := Fin 1) _ _)

variable (hd : d.isHecke = true)

/-- **The labels of a colour** are the steps that join to it. -/
def stepLabelEquiv : Fin (labelCount (single d)) ≃
    labelPresheaf.{u}.obj (op (colourIdentity (single d) (0 : Fin 1))) where
  toFun i := ⟨⟨joinLabel (single d) i (0 : Fin 1) (joinIndex_single i) (0 : Fin 1), hd⟩⟩
  invFun l := numberOf (X := single d) (0 : Fin 1) hd l.down.1
  left_inv i := (eq_numberOf (joinIndex_single i) (0 : Fin 1)).symm
  right_inv l := congrArg ULift.up (Subtype.ext
    (joinLabel_numberOf (X := single d) hd l.down.1 (joinIndex_single _) (0 : Fin 1)))

/-- The only label of one step. -/
def oneLabelEquiv : Unit ≃
    labelPresheaf.{u}.obj (op (colourIdentity (steps.{u + 1} 1) (0 : Fin 1))) where
  toFun _ := stepLabel (U := steps.{u + 1} 1) (a := (0 : Fin 1)) rfl
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := congrArg ULift.up (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _))

/-- The label of one step is separate. -/
theorem cluster_steps_one : ((steps.{u} 1).colour (0 : Fin 1)).cluster = ⊥ :=
  Setoid.ext fun _ _ => ⟨fun _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => trivial⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {W : Prestack k} {R : SheafClasses W}

variable (X R) in
/-- The copy of a class over one step is the product over its labels. -/
theorem firstLabelClass_eq_prod : firstLabelClass X R (U := steps 1) (a := (0 : Fin 1)) rfl =
    ∏ j, pullbackClass (spectralValue X W (oneLabelEquiv j)) R :=
  (Fintype.prod_unique fun j => pullbackClass (spectralValue X W (oneLabelEquiv j)) R).symm

variable
  [InnerFibration (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))]
  (hq : IsCoCartesianFibration
    (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)))

include hq

/-- **Joins of copies of a class** have the product of the copies at the labels. -/
theorem exists_isStronglyCocartesian_joinLabels
    {x : (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
      (nerveEquiv.symm (steps (labelCount (single d)))) : SSet.{u + 1}) _⦋0⦌}
    (hx : ∀ i : Fin (labelCount (single d)), colourClass (leftFibrations_lift_spectralSpace X W) x
      i = firstLabelClass X R (U := steps (labelCount (single d))) (a := i) rfl)
    {y : (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
      (nerveEquiv.symm (single d)) : SSet.{u + 1}) _⦋0⦌}
    (hy : colourClass (leftFibrations_lift_spectralSpace X W) y (0 : Fin 1) =
      ∏ i, pullbackClass (spectralValue X W (stepLabelEquiv hd i)) R) :
    ∃ φ : hoObj x.1 ⟶ hoObj y.1,
      (indexFunctor (sheafFamily.proj _ _)).IsStronglyCocartesian (joinLabels (single d)) φ := by
  choose M hM using exists_outputMaps_spectralSpace (X := X) (W := W) (joinLabels (single d))
  refine exists_isStronglyCocartesian_of_colourClass (Y := steps (labelCount (single d)))
    (Z := single d) (f := joinLabels (single d)) _ M hq hM fun c => ?_
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (congrArg _ hy).trans ((map_prod _ _ _).trans (Eq.symm ?_))
  refine Fintype.prod_bijective (M (0 : Fin 1)).input ⟨(M (0 : Fin 1)).strictMono.injective,
    fun i => ((M (0 : Fin 1)).mem_range i).1 (congrArg some (Subsingleton.elim (α := Fin 1) _ _))⟩
      _ _ fun i => ?_
  refine (congrArg _ (hx _)).trans ((pullbackClass_spectralValue
    ((M (0 : Fin 1)).isOperationMap_toInput i) _ _).trans (Eq.trans ?_ (pullbackClass_spectralValue
      (M (0 : Fin 1)).isOperationMap_toOutput _ _).symm))
  refine congrArg (fun l => pullbackClass (spectralValue X W l) R)
    (congrArg ULift.up (Subtype.ext ?_))
  rfl

/-- **The class of a join of copies** is the product of the copies at the labels. -/
theorem IsJoinOf.colourClass_eq (hP : HasTuples (indexFunctor (sheafFamily.proj
      (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))))
    {v : (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
      (nerveEquiv.symm (steps 1)) : SSet.{u + 1}) _⦋0⦌}
    (hv : colourClass (leftFibrations_lift_spectralSpace X W) v (0 : Fin 1) =
      firstLabelClass X R (U := steps 1) (a := (0 : Fin 1)) rfl)
    {z : (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
      (nerveEquiv.symm (single d)) : SSet.{u + 1}) _⦋0⦌}
    (hz : IsJoinOf (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))) (joinLabels (single d)) (hoObj v.1) (hoObj z.1)) :
    colourClass (leftFibrations_lift_spectralSpace X W) z (0 : Fin 1) =
      ∏ i, pullbackClass (spectralValue X W (stepLabelEquiv hd i)) R := by
  have hV := leftFibrations_lift_spectralSpace X W
  let P := indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W))
  obtain ⟨y, m, φ, hm, hφ⟩ := hz
  obtain ⟨x, hx⟩ := exists_colourClass hV (Y := steps (labelCount (single d))) fun i =>
    firstLabelClass X R (a := i) rfl
  obtain ⟨z', hz'⟩ := exists_colourClass hV (Y := single d) (Function.update (fun _ => 1)
    (0 : Fin 1) (∏ i, pullbackClass (spectralValue X W (stepLabelEquiv hd i)) R))
  have hz₀ := (hz' (0 : Fin 1)).trans (Function.update_self _ _ _)
  have hc {p : ℕ} (i : Fin p) : firstLabelClass X R (U := steps p) (a := i) rfl =
      stepClass hV i R := (classAtLabel_eq_pullbackClass (stepLabel (U := steps p) rfl) R).symm
  choose ψ hψ using fun i => exists_isStronglyCocartesian_singleStep hV hq (u := fun _ => R)
    (fun i => (hx i).trans (hc i)) i (hv.trans (hc _))
  obtain ⟨χ, hχ⟩ := exists_isStronglyCocartesian_joinLabels hd hq hx hz₀
  have hχ' : P.IsHomLift (joinLabels (single d)) χ := hχ.toIsHomLift
  obtain ⟨e, he, -⟩ := hP.hasStepTuples.exists_iso m ψ
    (IsHomLift.domain_eq P (joinLabels (single d)) φ)
    (IsHomLift.domain_eq P (joinLabels (single d)) χ) hm hψ
  have : P.IsStronglyCocartesian (joinLabels (single d)) (e.hom ≫ χ ≫ (Iso.refl _).hom) :=
    isStronglyCocartesian_iso_comp_iso he hχ
      (IsHomLift.id (IsHomLift.codomain_eq P (joinLabels (single d)) χ))
  obtain ⟨j, hj, -⟩ := Functor.exists_iso_of_isStronglyCocartesian (π := P)
    (f := joinLabels (single d)) φ (e.hom ≫ χ ≫ (Iso.refl _).hom)
  obtain ⟨i⟩ := (isFibreModel_fibreHo (single d)).nonempty_iso
    (x := SSet.Truncated.HomotopyCategory.mk z) (y := SSet.Truncated.HomotopyCategory.mk z') j hj
  exact (sheafClass_eq_iff.2 ⟨(hoFunctor.map (colourSheaf hV (single d)
    (0 : Fin 1))).toFunctor.mapIso i⟩).trans hz₀

end SatakeTheory

end
