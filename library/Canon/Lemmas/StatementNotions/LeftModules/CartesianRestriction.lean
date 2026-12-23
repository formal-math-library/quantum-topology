import Canon.InfinityCat.LeftModules.CartesianAssociatedFunctor
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.StatementNotions.ModulesPresentable.CartesianEdges

/-!
# Cartesian edges of left modules and restriction of scalars

For a left-tensored infinity-category the Cartesian edges of the forgetful map from modules to
algebras are exactly the edges with invertible image among underlying objects (Lurie, *Higher
algebra*, Corollary 4.2.3.2).  So the functors associated to this Cartesian fibration are the
restrictions of scalars, which do not change underlying objects up to equivalence.

## Main results

* `InfinityCat.StatementNotions.isCartesianEdge_leftModulesToAlgebras_iff`: the criterion.
* `InfinityCat.StatementNotions.isCartesianFibration_leftModulesToAlgebras`: the forgetful map to
  the algebras is a Cartesian fibration.
* `InfinityCat.StatementNotions.quasicategory_leftModulesOver`: the modules over one algebra.
* `InfinityCat.StatementNotions.isCartesianAssociatedFunctor_iff`: restriction of scalars.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.StatementNotions

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- **The criterion**: an edge of modules is Cartesian over the algebras exactly when its image
among underlying objects is invertible. -/
theorem isCartesianEdge_leftModulesToAlgebras_iff (hE : IsLeftTensored p r)
    (e : (leftModules p r : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (opFunctor.map (leftModulesToAlgebras p r)) (opObjEquiv.symm e) ↔
      (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
        ((leftModulesUnderlyingMap p r).app _ e) := by
  rw [← isCartesianEdge_iff_isCoCartesianEdge_op]
  exact ModulesPresentable.isCartesianEdge_iff hE e

/-- **The forgetful map from modules to algebras is a Cartesian fibration.** -/
theorem isCartesianFibration_leftModulesToAlgebras (hE : IsLeftTensored p r) :
    IsCartesianFibration (leftModulesToAlgebras p r) := by
  have := hE.isIsofibration.1
  have : InnerFibration r := hE.isIsofibration.2.2.1
  refine ⟨innerFibration_leftModulesToAlgebras, fun z g hz => ?_⟩
  obtain ⟨e, he₀, heg, hei, -⟩ := ModulesPresentable.exists_isCartesianEdge_lift hE z g hz
  exact ⟨e, he₀, heg, (isCartesianEdge_leftModulesToAlgebras_iff hE e).2 hei⟩

/-- The left modules over one algebra form an infinity-category: a fibre of the forgetful map to
the algebras. -/
theorem quasicategory_leftModulesOver (hE : IsLeftTensored p r) (c : (algebraObjects p) _⦋0⦌) :
    Quasicategory (leftModulesOver p r c : SSet.{u}) :=
  have : InnerFibration (leftModulesToAlgebras p r) :=
    (isCartesianFibration_leftModulesToAlgebras hE).1
  quasicategory_fibre (leftModulesToAlgebras p r) c

variable {a b : (algebraObjects p) _⦋0⦌} {f : Edge a b}
  {G : leftModulesOver p r b ⟶ leftModulesOver p r a}

/-- **Restriction of scalars** is the same as a functor associated to the forgetful map and the
morphism of algebras. -/
theorem isCartesianAssociatedFunctor_iff (hE : IsLeftTensored p r) :
    IsCartesianAssociatedFunctor (leftModulesToAlgebras p r) f G ↔
      IsRestrictionOfScalars f G := by
  have ha := quasicategory_leftModulesOver hE a
  have hb := quasicategory_leftModulesOver hE b
  rw [IsCartesianAssociatedFunctor,
    and_iff_right ⟨ha, ha, 𝟙 _, areNaturallyEquivalent_refl _, areNaturallyEquivalent_refl _⟩,
    and_iff_right ⟨hb, hb, 𝟙 _, areNaturallyEquivalent_refl _, areNaturallyEquivalent_refl _⟩]
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have : InnerFibration π := hE.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre π _
  refine exists_congr fun h => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun x =>
      (isCartesianEdge_leftModulesToAlgebras_iff hE _).trans
        (Iff.trans ?_ (isInvertibleEdge_iff_edge _).symm)
  rw [← SSet.yonedaEquiv_comp, Category.assoc]
  rfl

end InfinityCat.StatementNotions
