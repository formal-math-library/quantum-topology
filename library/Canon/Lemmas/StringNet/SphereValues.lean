import Canon.Lemmas.StringNet.SphereLoop

/-!
# Two values of the evaluation on the sphere

The loop coloured by the sum of the simple objects, each weighted by its dimension, evaluates to
the sum of the squares of the dimensions, relation (3.5) of Kirillov; and a vertex at which all
the strands but one are absent kills a graph when that strand is simple and not the unit object,
which with the composition of vertices is relation (3.3).

## Main results

* `StringNet.finsum_scalarDim_mul_graphEvaluation_loop`: the value of the weighted loop.
* `StringNet.graphEvaluation_eq_zero_of_iso_simple`: the vanishing at such a vertex.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F)

/-- The loop around a vertex coloured by all simple objects, weighted by their dimensions,
evaluates to the sum of the squares of the dimensions. -/
theorem finsum_scalarDim_mul_graphEvaluation_loop (hM : M.HasGenus 0) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (p : V) :
    let G : Graph C M o base.1 :=
      ⟨fun _ => 𝟙_ C, fun f => (unitWordIso o.1 (walk M (base.1 f))).inv⟩
    (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out *
        graphEvaluation k M hM o base (graphWithLoops C o base.1 (loopAt p i.out) G).1
          (graphWithLoops C o base.1 (loopAt p i.out) G).2) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 :=
  finsum_congr fun i => by rw [graphEvaluation_loop k M hM o base p i.out, sq]

/-- A graph with a vertex whose legs have for product a simple object that is not the unit object
evaluates to zero. -/
theorem graphEvaluation_eq_zero_of_iso_simple (hM : M.HasGenus 0) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (X : E → C)
    (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) (f : F) {S : C} [Simple S]
    (e : boundaryWord M o base.1 X f ≅ S) (hS : IsEmpty (𝟙_ C ≅ S)) :
    graphEvaluation k M hM o base X φ = 0 := by
  have := IsFusion.simple_unit k C
  have := IsLocallyFinite.hasKernels k C
  refine MultilinearMap.map_coord_zero _ f ?_
  by_contra h
  have hne : φ f ≫ e.hom ≠ 0 := fun h0 =>
    h ((cancel_mono e.hom).1 (h0.trans Limits.zero_comp.symm))
  have := isIso_of_hom_simple hne
  exact hS.false (asIso (φ f ≫ e.hom))

end StringNet
