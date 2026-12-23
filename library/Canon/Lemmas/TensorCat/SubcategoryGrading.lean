import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.ThickMonoidal

/-!
# The trivial component of a grading is a fusion subcategory

For a grading of a monoidal preadditive category by a group, the component of degree `1`
contains the unit object and is closed under tensor products, direct sums and direct
summands, so it is a fusion subcategory.  A component of another degree is not one, unless
the unit object is zero.
-/

namespace TensorCat.Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C)

/-- Each component of a grading contains every direct sum of two of its objects. -/
theorem binaryBicone_mem (g : G) {X Y : C} (b : BinaryBicone X Y) (hb : b.IsBilimit)
    (hX : γ.component g X) (hY : γ.component g Y) : γ.component g b.pt := by
  let e : Fin 2 ≃ WalkingPair := finTwoEquiv.trans WalkingPair.equivBool.symm
  refine γ.biproduct_mem g (b.toBicone.whisker e)
    ((b.toBicone.whiskerIsBilimitIff e).symm (b.toBiconeIsBilimit.symm hb))
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact hY
  · exact hX

/-- The component of degree `1` of a grading is a fusion subcategory. -/
instance isThickMonoidal_component_one : IsThickMonoidal (γ.component 1) where
  of_retract r h := γ.of_retract r.i r.r r.retract h
  prop_biprod b hb hX hY := γ.binaryBicone_mem 1 b hb hX hY

/-- A component of degree other than `1` is not a fusion subcategory, unless the unit object
is zero: the unit object has degree `1`. -/
theorem not_isThickMonoidal_component {g : G} (hg : g ≠ 1) (h1 : ¬ IsZero (𝟙_ C)) :
    ¬ IsThickMonoidal (γ.component g) := fun h =>
  h1 (γ.isZero_of_mem_of_mem hg h.prop_unit γ.unit_mem)

end TensorCat.Grading
