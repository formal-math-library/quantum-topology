import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Labels
import Canon.Lemmas.SatakeTheory.Unique.Representations.OutputSpaces

/-!
# The spaces of tuples with a point at each label

Over a tuple of moving points with values in an animated algebra `A` the space has a point of `W`
over `A` for each label.  A map to `W` from the formal neighbourhood of a tuple has a value at each
label, so these spaces receive those on which representations live.

## Main definitions and results

* `SatakeTheory.valuedTuples X W`: the spaces.
* `SatakeTheory.hasTuples_valuedSheaves`: the sheaves on them.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement LanglandsTheory
open LanglandsSpectral (LiftsAlongOutputs leftFibrations_lift_dgPoints tuple_homotopy_const
  isDiscreteLeftFibration_operationTuples)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Spaces over the tuples lift backwards along maps of operations that keep the labels of the
output if they are constant along them. -/
theorem liftsBackwardsAlong_of_isConstantAlong {M : Over (operationTuples X).left}
    (hM : leftFibrations M.hom)
    (hc : ∀ {K : SSet.{u + 1}} {t : K ⊗ Δ[1] ⟶ (operationTuples X).left}
      {b : K ⟶ animatedAlgebras k}, (∀ y : K _⦋0⦌, KeepsOutput ((homotopyEdge
        (t ≫ (operationTuples X).hom ≫ fst _ _) y).edge :
          ComposableArrows FactorisationOperation.{u + 1} 1).hom) →
      t ≫ operationTuples.toAlgebras X = fst _ _ ≫ b → IsConstantAlong M.hom t) :
    LiftsBackwardsAlong (π := FactorisationOperad.toFinPtd)
      (M.hom ≫ (operationTuples X).hom ≫ fst _ _) (M.hom ≫ operationTuples.toAlgebras X)
      fun a => KeepsLabelsAt a.hom.post a.hom.map_root := by
  intro C θ hθ A w hw hA
  let γ : C ⟶ (operationTuples X).left := w ≫ M.hom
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
  obtain ⟨l, hl, hl₁, hlA⟩ := (hc (fun y => by
      rw [hτo]
      refine (congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 1 =>
        KeepsOutput c.hom) (arrowCylinder_component θ y)).mpr ?_
      exact ⟨(hθ y).bijective, (hθ y).isHecke⟩) hτa).exists_lift hM hτ₁.symm A.ι hτA
  refine ⟨l, hl₁, hlA, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans hτo)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans (hτa.trans ?_))
    exact congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _)

/-- A map of operations that keeps the output keeps the labels of a tuple. -/
theorem bijective_tupleLabels {e e' : (operationTupleFunctor X).Elements} (f : e ⟶ e')
    (hf : KeepsOutput f.1.1) : Function.Bijective ((tupleLabels X).map f.op) := by
  refine ⟨fun v v' h => ?_, fun v => ?_⟩
  · exact ULift.ext _ _ (Subtype.ext (hf.1.1 (congrArg (fun i => i.down.1) h)))
  · obtain ⟨i, hi⟩ := hf.1.2 v.down.1
    exact ⟨⟨⟨i, hf.2 v.down.2⟩⟩, ULift.ext _ _ (Subtype.ext hi)⟩

/-- The labels are constant along homotopies over maps of operations that keep the output. -/
theorem isConstantAlong_labelsOver {K : SSet.{u + 1}} {t : K ⊗ Δ[1] ⟶ (operationTuples X).left}
    (ht : ∀ y : K _⦋0⦌, KeepsOutput ((homotopyEdge (t ≫ (operationTuples X).hom ≫ fst _ _)
      y).edge : ComposableArrows FactorisationOperation.{u + 1} 1).hom) :
    IsConstantAlong (labelsOver X).hom t := by
  refine IsConstantAlong.of_isPullback (IsPullback.of_hasPullback _ _).flip
    (isConstantAlong_nerveMap_proj.{u, u + 1} (tupleLabels X) fun y => bijective_tupleLabels _ ?_)
  let P : ComposableArrows (OperationWithAlgebra k) 1 → Prop := fun d => KeepsOutput d.hom.1
  exact (congrArg P (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedChains (k := k)) (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))))
      _) (homotopyEdge t y).edge)).mp (ht y)

variable (X) (W : Prestack k)

/-- The spaces of tuples with a point of `W` at each label. -/
def valuedTuples : Over (operationTuples X).left :=
  Over.mk (variablePower.hom (labelsOver X).hom (operationTuples.toAlgebras X) W.proj)

/-- The spaces form a left fibration over the tuples. -/
theorem leftFibrations_valuedTuples : leftFibrations (valuedTuples X W).hom :=
  variablePower.leftFibrations_hom (isDiscreteRightFibration_labelsOver X) W.property

/-- The operation of a point. -/
def valuedTuples.toOperation : (valuedTuples X W).left ⟶ nerve FactorisationOperation.{u + 1} :=
  (valuedTuples X W).hom ≫ (operationTuples X).hom ≫ fst _ _

/-- The algebra of a point. -/
def valuedTuples.toAlgebras : (valuedTuples X W).left ⟶ animatedAlgebras k :=
  (valuedTuples X W).hom ≫ operationTuples.toAlgebras X

/-- The point of `W` at a label. -/
def valuedTuples.value : pullback (valuedTuples X W).hom (labelsOver X).hom ⟶ W.points :=
  variablePower.ev (labelsOver X).hom (operationTuples.toAlgebras X) W.proj

/-- The point at a label is over the algebra. -/
theorem valuedTuples.value_proj : valuedTuples.value X W ≫ W.proj =
    pullback.fst _ _ ≫ valuedTuples.toAlgebras X W :=
  variablePower.ev_comp

/-- The spaces form a left fibration over operations and algebras. -/
theorem leftFibrations_lift_valuedTuples :
    leftFibrations (lift (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W)) := by
  have h : lift (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W) =
      (valuedTuples X W).hom ≫ (operationTuples X).hom :=
    CartesianMonoidalCategory.hom_ext _ _
      ((lift_fst _ _).trans (Category.assoc _ _ _).symm)
      ((lift_snd _ _).trans (Category.assoc _ _ _).symm)
  exact h ▸ MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_valuedTuples X W)
    (isDiscreteLeftFibration_operationTuples X).leftFibrations

/-- The dg points of the spaces form a left fibration over operations and dg algebras. -/
theorem leftFibrations_valuedPoints :
    leftFibrations (lift
      (pullback.fst (valuedTuples.toAlgebras X W) (toAnimated k) ≫ valuedTuples.toOperation X W)
      (pullback.snd (valuedTuples.toAlgebras X W) (toAnimated k))) :=
  leftFibrations_lift_dgPoints ((valuedTuples X W).hom ≫ (operationTuples X).hom) (toAnimated k)
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_valuedTuples X W)
      (isDiscreteLeftFibration_operationTuples X).leftFibrations)

/-- **The dg points lift backwards** along maps of operations that keep the labels of the output. -/
theorem liftsBackwardsAlong_valuedPoints :
    LiftsBackwardsAlong (π := FactorisationOperad.toFinPtd)
      (pullback.fst (valuedTuples.toAlgebras X W) (toAnimated k) ≫ valuedTuples.toOperation X W)
      (pullback.snd (valuedTuples.toAlgebras X W) (toAnimated k))
      fun a => KeepsLabelsAt a.hom.post a.hom.map_root :=
  LiftsBackwardsAlong.pullback (liftsBackwardsAlong_of_isConstantAlong
    (leftFibrations_valuedTuples X W) fun ht hb =>
      variablePower.isConstantAlong (isConstantAlong_labelsOver ht) hb) _

/-- The dg points depend only on the output of an operation. -/
theorem liftsAlongOutputs_valuedPoints : LiftsAlongOutputs (π := FactorisationOperad.toFinPtd)
    (pullback.fst (valuedTuples.toAlgebras X W) (toAnimated k) ≫ valuedTuples.toOperation X W)
    (pullback.snd (valuedTuples.toAlgebras X W) (toAnimated k)) :=
  liftsAlongOutputs_of_keepsLabels (liftsBackwardsAlong_valuedPoints X W)

variable [CharZero k]

/-- The sheaves on the spaces form a coCartesian fibration over the operators. -/
theorem isCoCartesianFibration_valuedSheaves : IsCoCartesianFibration
    (sheafFamily.proj (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W)) :=
  isCoCartesianFibration_sheafFamily (leftFibrations_valuedPoints X W)
    (liftsBackwardsAlong_valuedPoints X W)

/-- The sheaves on the spaces form a quasicategory. -/
theorem quasicategory_valuedSheaves :
    Quasicategory (sheafFamily (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W)) :=
  have := (isCoCartesianFibration_valuedSheaves X W).1
  quasicategory_of_innerFibration (sheafFamily.proj _ _)

/-- The homotopy category of the sheaves on the spaces has tuples. -/
theorem hasTuples_valuedSheaves : HasTuples (indexFunctor
    (sheafFamily.proj (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W))) :=
  hasTuples_sheafFamily (leftFibrations_valuedPoints X W) (liftsBackwardsAlong_valuedPoints X W)

end SatakeTheory
