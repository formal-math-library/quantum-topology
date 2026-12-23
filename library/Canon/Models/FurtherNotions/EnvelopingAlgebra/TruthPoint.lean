import Canon.InfinityCat.Models.MonoidLittleCubes
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Models.FurtherNotions.EnvelopingAlgebra.TruthPairing

/-!
# The truth values when all sets become points

The families of points are the only ones in the bar construction of the trivial monoid.  So its
pairing with itself does not change if every set is replaced by a point before its subsets are
taken.  This functor to `Pr^L` forgets all sets.

## Main results

* `FurtherNotions.TruthPairing.exists_isConeFunctor_toPoint`
* `FurtherNotions.TruthPairing.isModuleCategory_toPoint`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat FurtherTheory MonoidBar MonoidTrace FoundationalLemmas.MonoidAction
open FurtherTheory.StableRelativeTensor.OrderedBar FurtherTheory.OrderedTwoSided
open scoped Pointwise

noncomputable section

namespace FurtherNotions.TruthPairing

/-- All sets become a point. -/
def toPoint : 𝟭 TypeProd ⟶ TypeProd.index ⋙ TypeProd.commMonoidFunctor PUnit where
  app _ := ⟨some, fun _ _ => PUnit.unit⟩
  naturality _ _ _ := TypeProd.hom_ext (funext fun _ => Option.bind_fun_some _) fun _ _ => rfl

/-- Families of sets with one element each. -/
def IsThin (X : TypeProd) : Prop := ∀ c, Nonempty (Unique (X.mem c))

theorem isIso_toPoint {X : TypeProd} (hX : IsThin X) : IsIso (toPoint.app X) := by
  have h : ∀ c, Unique (X.mem c) := fun c => (hX c).some
  exact ⟨(⟨some, fun _ _ => default⟩ :
      (TypeProd.index ⋙ TypeProd.commMonoidFunctor PUnit).obj X ⟶ X),
    TypeProd.hom_ext rfl fun c _ => Subsingleton.elim (α := X.mem c) _ _,
    TypeProd.hom_ext rfl fun _ _ => rfl⟩

/-- Families of points do not change if all sets become points. -/
theorem areNaturallyEquivalent_toPoint {K : SSet.{1}} (k : K ⟶ nerve TypeProd)
    (hk : ∀ v : K _⦋0⦌, IsThin (nerveEquiv (k.app (op ⦋0⦌) v))) :
    AreNaturallyEquivalent k
      (k ≫ TypeProd.proj ≫ nerveMap (TypeProd.commMonoidFunctor PUnit)) := by
  refine ⟨k ▷ Δ[1] ≫ InfinityCat.nerveHomotopy toPoint, ?_, ?_, fun v => ?_⟩
  · rw [ι₀_comp_assoc, ι₀_nerveHomotopy]
    rfl
  · rw [ι₁_comp_assoc, ι₁_nerveHomotopy]
    rfl
  · rw [lift_whiskerRight_assoc, const_comp]
    obtain ⟨X, hX⟩ := nerveEquiv.symm.surjective (k.app _ v)
    have := isIso_toPoint (X := X) (by simpa [← hX] using hk v)
    rw [← hX, component_nerveHomotopy]
    obtain ⟨I⟩ := SSet.isInvertibleEdge_nerve_mk₁ (toPoint.app X)
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
/-- Equivalent cones are functors out of the same bar constructions. -/
theorem exists_isConeFunctor_of_areNaturallyEquivalent
    {C C' : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u}}
    (h : AreNaturallyEquivalent C C') {A M N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    {l : N ⟶ A} {P : pullback r l ⟶ T} (hC : IsConeFunctor C p r l P) :
    ∃ (T' : SSet.{u}) (P' : pullback r l ⟶ T'), IsConeFunctor C' p r l P' := by
  have := quasicategory_nDelta_one.{u}
  obtain ⟨f, -, hf, -⟩ := hC
  obtain ⟨g, hg⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent
    (((h.comp_right (PrLTensor.inclusion ≫ CatInftyTimes.product)).comp_left
      (liftedNerveMap (Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1))))).comp_left
        (SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Join.inclLeft _ _))))
  exact exists_isConeFunctor_of_isClassifyingEquivalence
    ⟨hf.1, hg.comp hf.2 (isCoCartesianFibration_catElementsProj _)⟩

/-- The diagram of the module of an action, through any functor to `Pr^L`. -/
theorem moduleDiagram_actionModule (U : nerve TypeProd ⟶ PrLTensor.{0, 0}) (P X : Type) [Monoid P]
    [MulAction P X] : moduleDiagram TypeProd.proj U (actionModule P X) =
      (LeftStraighten.Family.uliftTensorIso (NDelta.{0} 1) ⦋1⦌).inv ≫
        liftedNerveMap (DeltaN.changeUniverse 1) ▷ Δ[1] ≫ InfinityCat.nerveHomotopy (forgetX P X) ≫
          U ≫ PrLTensor.inclusion ≫ CatInftyTimes.product := by
  have h : (β_ _ _).hom ≫ MonoidalClosed.uncurry (actionModule P X ≫ Subcomplex.ι _) =
      forgetHomotopy P X := by
    rw [actionModule, Subcomplex.lift_ι, edgesMap, MonoidalClosed.uncurry_curry]
    rfl
  refine congrArg (fun φ => _ ≫ _ ≫ φ) ?_
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((congrArg (· ≫ pullback.fst _ _) h).trans (forgetHomotopy_fst P X))))

/-- The families of elements of the pairs and of the point are families of points. -/
theorem isThin_forgetX (v : (nerve (DeltaN.{1} 1)ᵒᵖ ⊗ Δ[1] : SSet.{1}) _⦋0⦌) : IsThin (nerveEquiv
    ((InfinityCat.nerveHomotopy (forgetX Pair PUnit.{1})).app (op ⦋0⦌) v)) := by
  obtain ⟨x, t⟩ := v
  obtain ⟨b, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases b
  · have h := congrArg (fun φ : nerve (DeltaN.{1} 1)ᵒᵖ ⟶ nerve TypeProd => φ.app (op ⦋0⦌) x)
      (ι₀_nerveHomotopy (forgetX Pair PUnit.{1}))
    exact (congrArg (fun y => IsThin (nerveEquiv y)) h).mpr fun c =>
      ⟨⟨⟨(fun _ => 1, fun _ => PUnit.unit)⟩, fun _ => rfl⟩⟩
  · have h := congrArg (fun φ : nerve (DeltaN.{1} 1)ᵒᵖ ⟶ nerve TypeProd => φ.app (op ⦋0⦌) x)
      (ι₁_nerveHomotopy (forgetX Pair PUnit.{1}))
    exact (congrArg (fun y => IsThin (nerveEquiv y)) h).mpr fun c => ⟨⟨⟨(1 : Pair)⟩, fun _ => rfl⟩⟩

/-- The functor to `Pr^L` that takes a family of sets to a family of truth values. -/
abbrev truthMap : nerve TypeProd ⟶ PrLTensor.{0, 0} :=
  TypeProd.proj ≫ nerveMap (TypeProd.commMonoidFunctor PUnit) ≫ PowerSets.map

attribute [local instance] linearOrderSet isOrderedSMul_self in
/-- If all sets become points, the trace of the trivial monoid is still a functor of two truth
values. -/
theorem exists_isConeFunctor_toPoint : ∃ (T : SSet.{0})
    (P : pullback (rightProj (Set Pair)) (OrderedAction.proj (Set Pair) (Set Pair)) ⟶ T),
      IsConeFunctor (nerveMap (MonoidTrace.cone PUnit) ≫ truthMap) (orderedBarProj (Set Pair))
        (rightProj (Set Pair)) (OrderedAction.proj (Set Pair) (Set Pair)) P := by
  obtain ⟨_, _, h⟩ := exists_isConeFunctor (G := (Functor.const _).obj (classes PUnit))
    { app := fun p ↦ leg PUnit p.1
      naturality := fun _ _ f ↦ (map_comp_leg PUnit f.1).trans (Category.comp_id _).symm }
  refine exists_isConeFunctor_of_areNaturallyEquivalent
    ((areNaturallyEquivalent_toPoint (nerveMap (MonoidTrace.cone PUnit)) fun v => ?_).comp_right
      PowerSets.map) h
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
  rcases x with y | i
  · exact fun c => ⟨⟨⟨fun _ _ => PUnit.unit⟩, fun _ => rfl⟩⟩
  · exact fun c => ⟨⟨⟨Quot.mk _ PUnit.unit⟩, fun x => Subsingleton.elim (α := Quot _) x _⟩⟩

attribute [local instance] linearOrderSet isOrderedSMul_self in
/-- If all sets become points, the truth values still act on themselves from both sides. -/
theorem isModuleCategory_toPoint : IsModuleCategory
    (moduleDiagram TypeProd.proj truthMap (actionModule Pair PUnit.{1}))
    (orderedBarProj (Set Pair)) (OrderedAction.proj (Set Pair) (Set Pair)) := by
  refine isModuleCategory_self.of_areNaturallyEquivalent ?_
  rw [moduleDiagram_actionModule, moduleDiagram_actionModule]
  exact (((areNaturallyEquivalent_toPoint _ isThin_forgetX).comp_right
    (PowerSets.map ≫ PrLTensor.inclusion ≫ CatInftyTimes.product)).comp_left _).comp_left _

end FurtherNotions.TruthPairing
