import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputFibration
import Canon.Lemmas.SatakeTheory.Existence.ChainPointLifts
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantClasses
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantLifts
import Canon.Lemmas.SatakeTheory.Existence.OperatorTuples
import Canon.Lemmas.SatakeTheory.Existence.PositionFibres
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.ColourLifts

/-!
# The sheaves on the tuples with a bundle for each class of labels

The spaces of tuples with a point of a prestack for each class of linked labels form a left
fibration over the operations and the algebras and depend only on the labels of the output.  So the
sheaves on them are a coCartesian fibration over the operators, and those over a tuple of colours
are families of sheaves over the single colours.

## Main results

* `SatakeTheory.leftFibrations_spectralPoints`: the points over the operations and the dg algebras.
* `SatakeTheory.liftsAlongOutputs_spectralPoints`, `SatakeTheory.liftsAlongParts_spectralPoints`:
  backward lifts along maps of operations that keep the labels.
* `SatakeTheory.isCoCartesianFibration_spectralSheaves`: the sheaves over the operators.
* `SatakeTheory.hasProductFibre_spectralSheaves`, `SatakeTheory.hasTuples_spectralSheaves`: the sheaves
  over a tuple of colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement LanglandsTheory
open LanglandsSpectral (LiftsAlongOutputs leftFibrations_lift_dgPoints tuple_homotopy_const
  isDiscreteLeftFibration_operationTuples isCoCartesianFibration_proj_of_liftsAlongOutputs
  hasPartitionExtensions_of_isCoCartesianFamily)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The dg points of the spaces form a left fibration over operations and dg algebras. -/
theorem leftFibrations_spectralPoints :
    leftFibrations (lift
      (pullback.fst (spectralSpace.toAlgebras X W) (toAnimated k) ≫ spectralSpace.toOperation X W)
      (pullback.snd (spectralSpace.toAlgebras X W) (toAnimated k))) :=
  leftFibrations_lift_dgPoints ((spectralSpace X W).hom ≫ (operationTuples X).hom) (toAnimated k)
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_spectralSpace X W)
      (isDiscreteLeftFibration_operationTuples X).leftFibrations)

/-- **The spaces lift backwards** along maps of operations that keep the labels of the output. -/
theorem liftsBackwardsAlong_spectralSpace :
    LiftsBackwardsAlong (π := FactorisationOperad.toFinPtd) (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W) fun a => KeepsLabelsAt a.hom.post a.hom.map_root := by
  intro C θ hθ A w hw hA
  let γ : C ⟶ (operationTuples X).left := w ≫ (spectralSpace X W).hom
  have hγ : γ ≫ (operationTuples X).hom ≫ fst _ _ = θ ≫ nerveMap Arrow.rightFunc :=
    (Category.assoc _ _ _).trans hw
  obtain ⟨τ, hτ₁, hτ⟩ := exists_tuple_lift θ hθ γ hγ
  have hτA : A.ι ▷ Δ[1] ≫ τ = fst _ _ ≫ A.ι ≫ γ := by
    refine tuple_homotopy_const ?_ (by rw [ι₁_comp_assoc, hτ₁])
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, hτ, lift_fst]
      exact hA.trans (congrArg (fst _ _ ≫ A.ι ≫ ·) (Category.assoc _ _ _).symm)
    · simp only [Category.assoc, hτ, lift_snd, whiskerRight_fst_assoc]
  have hτo : τ ≫ (operationTuples X).hom ≫ fst _ _ = nerveArrowCylinder θ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) hτ).trans (lift_fst _ _))
  have hτa : τ ≫ operationTuples.toAlgebras X = fst _ _ ≫ γ ≫ operationTuples.toAlgebras X :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hτ).trans (lift_snd _ _))
  have hc : IsConstantAlong (spectralSpace X W).hom τ :=
    isConstantAlong_spectralSpace_of_forall (fun y => by
      rw [hτo]
      refine (congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 1 =>
        KeepsOutput c.hom) (arrowCylinder_component θ y)).mpr ?_
      exact ⟨(hθ y).bijective, (hθ y).isHecke⟩) hτa W
  obtain ⟨l, hl, hl₁, hlA⟩ := hc.exists_lift (leftFibrations_spectralSpace X W) hτ₁.symm A.ι hτA
  refine ⟨l, hl₁, hlA, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans hτo)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans (hτa.trans ?_))
    exact congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _)

/-- The dg points lift backwards along these maps. -/
theorem liftsBackwardsAlong_spectralPoints :
    LiftsBackwardsAlong (π := FactorisationOperad.toFinPtd)
      (pullback.fst (spectralSpace.toAlgebras X W) (toAnimated k) ≫ spectralSpace.toOperation X W)
      (pullback.snd (spectralSpace.toAlgebras X W) (toAnimated k))
      fun a => KeepsLabelsAt a.hom.post a.hom.map_root :=
  LiftsBackwardsAlong.pullback (liftsBackwardsAlong_spectralSpace X W) _

/-- A map that is an equality keeps the labels. -/
theorem keepsLabelsAt_of_eq_eqToHom {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {h : Y = Z}
    (hf : f = eqToHom h) {a : Fin Y.index.card} {b : Fin Z.index.card}
    (hab : f.index a = some b) : KeepsLabelsAt f hab := by
  subst hf h
  exact keepsLabelsAt_id Y hab

/-- **The dg points depend only on the output.** -/
theorem liftsAlongOutputs_spectralPoints :
    LiftsAlongOutputs (π := FactorisationOperad.toFinPtd)
      (pullback.fst (spectralSpace.toAlgebras X W) (toAnimated k) ≫ spectralSpace.toOperation X W)
      (pullback.snd (spectralSpace.toAlgebras X W) (toAnimated k)) :=
  fun _ θ hθ => liftsBackwardsAlong_spectralPoints X W θ fun c =>
    keepsLabelsAt_of_eq_eqToHom (hθ c).choose_spec _

/-- **The dg points lift backwards along the parts** of an operator that forgets positions and keeps
the colours of the others. -/
theorem liftsAlongParts_spectralPoints {S T : FactorisationOperad.{u + 1}} {f : S ⟶ T}
    (hf : KeepsColours f) :
    LiftsAlongParts (π := FactorisationOperad.toFinPtd)
      (pullback.fst (spectralSpace.toAlgebras X W) (toAnimated k) ≫ spectralSpace.toOperation X W)
      (pullback.snd (spectralSpace.toAlgebras X W) (toAnimated k)) (ComposableArrows.mk₁ f) :=
  (liftsBackwardsAlong_spectralPoints X W).mono fun _ ha =>
    (keepsColours_of_isPartArrow hf ha).2.keepsLabelsAt _

variable [CharZero k]

/-- **The sheaves on the spaces form a coCartesian fibration** over the operators. -/
theorem isCoCartesianFibration_spectralSheaves : IsCoCartesianFibration
    (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianFibration_proj_of_liftsAlongOutputs (leftFibrations_spectralPoints X W)
    (liftsAlongOutputs_spectralPoints X W) hm.1 (hasPartitionExtensions_of_isCoCartesianFamily hm)

/-- So they form an inner fibration. -/
instance innerFibration_spectralSheaves : InnerFibration
    (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)) :=
  (isCoCartesianFibration_spectralSheaves X W).1

/-- **The sheaves over a tuple of colours** are families of sheaves over the single colours. -/
theorem hasProductFibre_spectralSheaves (S : FactorisationOperad.{u + 1}) : HasProductFibre
    (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
    (positionMap S) :=
  hasProductFibre_sheafFamily (leftFibrations_spectralPoints X W)
    (fun b => liftsAlongParts_spectralPoints X W (keepsColours_positionMap S b))
    (isCoCartesianFibration_spectralSheaves X W)

/-- Their homotopy category has tuples. -/
theorem hasTuples_spectralSheaves : HasTuples (indexFunctor
    (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))) :=
  hasTuples_indexFunctor (isCoCartesianFibration_spectralSheaves X W)
    (hasProductFibre_spectralSheaves X W)

end SatakeTheory
