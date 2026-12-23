import Canon.Lemmas.SatakeTheory.Existence.Representations.OneLabelChains
import Canon.Lemmas.SatakeTheory.Existence.Representations.ReverseOneClass
import Canon.Lemmas.SatakeTheory.Unique.Representations.ReverseValued

/-!
# The point at the only label

Over the tuples with one label a point of the spaces of tuples with a point of `W` at each label is
a tuple with one point of `W`.  The points over the parts of a chain of steps with one label are of
this kind, and turning the orders of operations round keeps their point of `W`.

## Main definitions and results

* `SatakeTheory.oneLabelPart X W`: the points over the tuples with one label.
* `SatakeTheory.onlyValue X W`: their points of `W`.
* `SatakeTheory.mem_chainsInto_oneLabelPart`: chains of steps with one label.
* `SatakeTheory.reverseValued_onlyValue`: the points of `W` are kept.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The points over the tuples with one label. -/
@[reducible] def oneLabelPart : (valuedTuples X W).left.Subcomplex :=
  (onePreimage (labelsOver X).hom).preimage (valuedTuples X W).hom

/-- The tuple of a point over one label is that of the label. -/
theorem oneLabelPoint_condition : (oneLabelPart X W).ι ≫ (valuedTuples X W).hom =
    (Subcomplex.fromPreimage _ _ ≫ preimageSection (isDiscreteRightFibration_labelsOver X)) ≫
      (labelsOver X).hom := by
  rw [Category.assoc, preimageSection_comp]
  rfl

/-- The point of `W` at the only label. -/
def onlyValue : (oneLabelPart X W : SSet.{u + 1}) ⟶ W.points :=
  pullback.lift (oneLabelPart X W).ι (Subcomplex.fromPreimage _ _ ≫
    preimageSection (isDiscreteRightFibration_labelsOver X)) (oneLabelPoint_condition X W) ≫
      valuedTuples.value X W

/-- The point is over the algebra. -/
theorem onlyValue_proj : onlyValue X W ≫ W.proj =
    (oneLabelPart X W).ι ≫ valuedTuples.toAlgebras X W := by
  rw [onlyValue, Category.assoc, valuedTuples.value_proj, pullback.lift_fst_assoc]

/-- Turning the orders round keeps the points over the tuples with one label. -/
theorem range_reverseValued_le :
    Subcomplex.range ((oneLabelPart X W).ι ≫ reverseValued X W) ≤ oneLabelPart X W := by
  rintro d _ ⟨x, rfl⟩
  exact app_mem_onePreimage (reverseLabelsOver_hom X) (reverseTuples_comp_self X)
    (reverseLabelsOver_comp_self X) x.2

/-- **The point at the only label is kept.** -/
theorem reverseValued_onlyValue :
    Subcomplex.lift _ (range_reverseValued_le X W) ≫ onlyValue X W =
      onlyValue X W := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h₁ := fun y => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _
    (oneLabelPoint_condition X W)) d) y
  have h₂ := fun y => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _
    (oneLabelPoint_condition X W)) d) y
  refine variablePower.ev_twist (reverseLabelsOver_hom X) (reverseTuples_comp_self X)
    (reverseTuples_hom_assoc X _) (reverseLabelsOver_comp_self X) ?_ ?_
  · exact (h₁ _).trans (congrArg ((reverseValued X W).app d) (h₁ x)).symm
  · refine (h₂ _).trans (Eq.trans ?_ (congrArg ((reverseLabelsOver X).app d) (h₂ x)).symm)
    have h := fun y => ConcreteCategory.congr_hom (NatTrans.congr_app
      (preimageSection_comp (isDiscreteRightFibration_labelsOver X)) d) y
    let f := Subcomplex.fromPreimage (onePreimage (labelsOver X).hom) (valuedTuples X W).hom
    let y := f.app d x
    let y' := f.app d ((Subcomplex.lift _ (range_reverseValued_le X W)).app d x)
    refine (existsUnique_preimage (isDiscreteRightFibration_labelsOver X) y'.2).unique (h y') ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (reverseLabelsOver_hom X) d) _).trans
      (congrArg ((reverseTuples X).app d) (h y))

variable {X W}

/-- A tuple over an operation with one label has one label, as a vertex. -/
theorem existsUnique_label {t : (operationTuples X).left _⦋0⦌}
    (h : FactorisationOperation.colour ((((operationTuples X).hom ≫ fst _ _).app _ t).obj 0) =
      FactorisationColour.whole 0 true) :
    ∃! y : (labelsOver X).left _⦋0⦌, (labelsOver X).hom.app _ y = t := by
  rw [obj_toOperation] at h
  obtain ⟨c, hc⟩ : ∃ c : LabelOverTuple X (((tupleNerve X).app _ t).obj 0), ∀ c', c' = c := by
    have hl : Subsingleton (TupleLabel X (((tupleNerve X).app _ t).obj 0)) := by
      rw [TupleLabel, FactorisationColour.Label, h]
      exact inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨⟨0, congrArg FactorisationColour.isHecke h⟩, fun c' => Subtype.ext (hl.elim _ _)⟩
  let z : nerve (PresheafElements (tupleLabels X)) _⦋0⦌ :=
    ComposableArrows.mk₀ ⟨((tupleNerve X).app _ t).obj 0, ⟨c⟩⟩
  have hz : (nerveMap (PresheafElements.proj (tupleLabels X))).app _ z = (tupleNerve X).app _ t :=
    ComposableArrows.ext₀ rfl
  refine ⟨variablePower.pullbackPoint (tupleNerve X) _ t z hz,
    variablePower.fst_pullbackPoint _ _ _ _ _, fun y hy => ?_⟩
  subst hy
  refine variablePower.pullbackPoint_ext _ _ (variablePower.fst_pullbackPoint _ _ _ _ _).symm
    (Eq.trans ?_ (variablePower.snd_pullbackPoint _ _ _ _ _).symm)
  have hy := variablePower.app_snd_pullback (tupleNerve X)
    (nerveMap (PresheafElements.proj (tupleLabels X))) y
  have key : ∀ a : PresheafElements (tupleLabels X),
      a.base = (z.obj 0).base → a = z.obj 0 := by
    rintro ⟨d, ⟨b⟩⟩ rfl
    exact congrArg (PresheafElements.mk (P := tupleLabels X) _) (congrArg ULift.up (hc b))
  exact ComposableArrows.ext₀ (key _ (congrArg (fun s : ComposableArrows _ 0 => s.obj 0) hy))

/-- **The points over a chain of steps with one label** have one label. -/
theorem mem_chainsInto_oneLabelPart {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n}
    (hσ : ∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) :
    σ ∈ (chainsInto (pullback.fst _ (toAnimated k) ≫ valuedTuples.toOperation X W)
      (dgPart (valuedTuples.toAlgebras X W) (oneLabelPart X W))).obj (op ⦋n⦌) := by
  rintro d _ ⟨x, rfl⟩ θ
  refine existsUnique_label ?_
  let ω : dgPointsOver (valuedTuples.toAlgebras X W) ⟶ nerve FactorisationOperation.{u + 1} :=
    pullback.fst _ (toAnimated k) ≫ valuedTuples.toOperation X W
  have h₁ := NatTrans.naturality_apply (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω ≫
    pullback.fst _ (toAnimated k) ≫ (valuedTuples X W).hom) θ x
  have h₂ := variablePower.app_snd_pullback (nerveMap (SubOperation.toOperation σ)) ω
    ((partPoints ω σ).map θ x)
  exact (congrArg (fun t => FactorisationOperation.colour
    ((((operationTuples X).hom ≫ fst _ _).app _ t).obj 0)) h₁.symm).trans
      ((congrArg (fun s : ComposableArrows FactorisationOperation.{u + 1} 0 =>
        FactorisationOperation.colour (s.obj 0)) h₂).trans (hσ _ _))

end SatakeTheory
