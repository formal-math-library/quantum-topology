import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepOperations
import Canon.Lemmas.SatakeTheory.Existence.Representations.EvaluatedFamily
import Canon.Lemmas.SatakeTheory.Existence.Representations.OneClass

/-!
# Chains of steps with one label

All points of the spectral space over the parts of a chain of steps with one label have one class
of labels.

## Main result

* `SatakeTheory.mem_chainsInto_of_oneLabel`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A tuple with one label has one class. -/
theorem exists_labelClass_eq {e : (operationTupleFunctor X).Elements}
    (h : FactorisationOperation.colour e.1.1 = FactorisationColour.whole 0 true) :
    ∃ c : LabelClass X e, ∀ c', c' = c := by
  have hl : Subsingleton (TupleLabel X e) := by
    rw [TupleLabel, FactorisationColour.Label, h]
    exact inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨⟨Quotient.mk _ 0, congrArg FactorisationColour.isHecke h⟩, fun ⟨c, _⟩ => ?_⟩
  refine Subtype.ext ?_
  induction c using Quotient.inductionOn with | h i =>
  exact congrArg (Quotient.mk _) (Subsingleton.elim i 0)

/-- The operation of a tuple. -/
theorem obj_toOperation (t : (operationTuples X).left _⦋0⦌) :
    (((operationTuples X).hom ≫ fst _ _).app _ t).obj 0 =
      (((tupleNerve X).app _ t).obj 0).1.1 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedChains (k := k)) (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))))
      (op ⦋0⦌)) t
  exact congrArg (fun s : ComposableArrows (OperationWithAlgebra k) 0 => (s.obj 0).1) h

/-- A tuple with one label has one class, as a vertex. -/
theorem existsUnique_class {t : (operationTuples X).left _⦋0⦌}
    (h : FactorisationOperation.colour ((((operationTuples X).hom ≫ fst _ _).app _ t).obj 0) =
      FactorisationColour.whole 0 true) :
    ∃! y : (classesOver X).left _⦋0⦌, (classesOver X).hom.app _ y = t := by
  rw [obj_toOperation] at h
  obtain ⟨c, hc⟩ := exists_labelClass_eq h
  let z : nerve (PresheafElements (labelClasses X)) _⦋0⦌ :=
    ComposableArrows.mk₀ ⟨((tupleNerve X).app _ t).obj 0, ⟨c⟩⟩
  have hz : (nerveMap (PresheafElements.proj (labelClasses X))).app _ z = (tupleNerve X).app _ t :=
    ComposableArrows.ext₀ rfl
  refine ⟨variablePower.pullbackPoint (tupleNerve X) _ t z hz,
    variablePower.fst_pullbackPoint _ _ _ _ _, fun y hy => ?_⟩
  subst hy
  refine variablePower.pullbackPoint_ext _ _ (variablePower.fst_pullbackPoint _ _ _ _ _).symm
    (Eq.trans ?_ (variablePower.snd_pullbackPoint _ _ _ _ _).symm)
  have hy := variablePower.app_snd_pullback (tupleNerve X)
    (nerveMap (PresheafElements.proj (labelClasses X))) y
  have key : ∀ a : PresheafElements (labelClasses X),
      a.base = (z.obj 0).base → a = z.obj 0 := by
    rintro ⟨d, ⟨b⟩⟩ rfl
    exact congrArg (PresheafElements.mk (P := labelClasses X) _) (congrArg ULift.up (hc b))
  exact ComposableArrows.ext₀ (key _ (congrArg (fun s : ComposableArrows _ 0 => s.obj 0) hy))

variable {W : Prestack k} {n : ℕ}

/-- **The points over a chain of steps with one label** have one class of labels. -/
theorem mem_chainsInto_of_oneLabel {σ : ComposableArrows FactorisationOperad.{u + 1} n}
    (hσ : ∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) :
    σ ∈ (chainsInto (pullback.fst _ (toAnimated k) ≫ spectralSpace.toOperation X W)
      (dgPart (spectralSpace.toAlgebras X W) (oneClassPoints X W))).obj (op ⦋n⦌) := by
  rintro d _ ⟨x, rfl⟩ θ
  refine existsUnique_class ?_
  let ω : dgPointsOver (spectralSpace.toAlgebras X W) ⟶ nerve FactorisationOperation.{u + 1} :=
    pullback.fst _ (toAnimated k) ≫ spectralSpace.toOperation X W
  have h₁ := NatTrans.naturality_apply (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω ≫
    pullback.fst _ (toAnimated k) ≫ (spectralSpace X W).hom) θ x
  have h₂ := variablePower.app_snd_pullback (nerveMap (SubOperation.toOperation σ)) ω
    ((partPoints ω σ).map θ x)
  exact (congrArg (fun t => FactorisationOperation.colour
    ((((operationTuples X).hom ≫ fst _ _).app _ t).obj 0)) h₁.symm).trans
      ((congrArg (fun s : ComposableArrows FactorisationOperation.{u + 1} 0 =>
        FactorisationOperation.colour (s.obj 0)) h₂).trans (hσ _ _))

end SatakeTheory
