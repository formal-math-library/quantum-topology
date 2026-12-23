/-
The trace of a pivotal category, the quantum trace and the trace of a ribbon category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.CategoryTheory.Monoidal.Rigid.QuantumTrace
import Canon.Lemmas.TensorCat.EndScalar
import Canon.TensorCat.TwistPivotal

/-!
# The right trace of a pivotal category

In a pivotal category the right trace of an endomorphism is the quantum trace of a morphism to the
double dual. A ribbon category over the complex numbers is pivotal in exactly one way with the
canonical isomorphisms to the double duals, and its trace is the right trace, read as a number.

## Main results

* `SharedLemmasB.PivotalTraces.rightTrace_eq_quantumTrace`: the quantum trace.
* `SharedLemmasB.PivotalTraces.existsUnique_pivotalCategory`: the pivotal structure of a ribbon
  category.
* `SharedLemmasB.PivotalTraces.qtrace_smul_id`: the trace of a ribbon category.
-/

namespace SharedLemmasB.PivotalTraces

open CategoryTheory MonoidalCategory PivotalCategoryB

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The right trace of an endomorphism `f` of a pivotal category is the quantum trace of `f`
followed by the pivotal isomorphism. -/
theorem rightTrace_eq_quantumTrace [PivotalCategoryB C] {X : C} (f : X ⟶ X) :
    rightTrace f = quantumTrace (f ≫ (pivotalIso X).hom) :=
  rfl

variable [BraidedCategory C] [RibbonCategory C]

/-- A ribbon category has exactly one pivotal structure with the canonical maps to the double duals
as isomorphisms. -/
theorem existsUnique_pivotalCategory :
    ∃! P : PivotalCategoryB C, ∀ X : C,
      (@pivotalIso C _ _ _ P X).hom = RibbonCategory.canonicalPivotal X := by
  refine ⟨TensorCat.twistPivotal
    (NatIso.ofComponents BalancedCategory.twist BalancedCategory.twist_naturality)
    BalancedCategory.twist_tensor, fun X => rfl, fun P hP => ?_⟩
  obtain ⟨p, _, _⟩ := P
  obtain rfl : p = fun X => BalancedCategory.twist X ≪≫ TensorCat.drinfeldIso X :=
    funext fun X => Iso.ext (hP X)
  rfl

/-- In a ribbon category over the complex numbers the trace of an endomorphism, times the identity
of the unit object, is the right trace for the canonical maps to the double duals. -/
theorem qtrace_smul_id [Preadditive C] [Linear ℂ C] [IsAbsolutelySimple ℂ (𝟙_ C)]
    [PivotalCategoryB C] (h : ∀ X : C, (pivotalIso X).hom = RibbonCategory.canonicalPivotal X)
    {X : C} (f : X ⟶ X) : RibbonCategory.qtrace f • 𝟙 (𝟙_ C) = rightTrace f := by
  rw [rightTrace, h]
  exact (TensorCat.algebraMap_end_apply _ _).symm.trans (Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ C) _))

end SharedLemmasB.PivotalTraces
