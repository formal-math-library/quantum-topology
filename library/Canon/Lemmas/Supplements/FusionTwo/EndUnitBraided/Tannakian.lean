/-
Tannakian point particles through the interchange in either direction.
-/
import Canon.HigherFusion.FusionTwo.PointParticles
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided.Choice

/-!
# Tannakian point particles and the direction of the braiding

A Tannakian category is symmetric, so it is its own mirror image.  Hence the endomorphisms of the
unit of a monoidal 2-category are Tannakian exactly if they are with the reverse braiding.

* `AdditionalLemmas.EndUnit.isTannakian_reverseBraiding_iff`
* `AdditionalLemmas.EndUnit.hasTannakianPointParticles_iff`
-/

universe w w' v u

open CategoryTheory MonoidalCategory Bicategory HigherFusion

namespace AdditionalLemmas.EndUnit

/-- A category is Tannakian with the reverse braiding exactly if it is Tannakian. -/
theorem isTannakian_reverseBraiding_iff (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    @IsTannakian k _ C _ _ _ _ (reverseBraiding C) ↔ IsTannakian k C := by
  have key (b : BraidedCategory C) (h : @IsTannakian k _ C _ _ _ _ b) :
      @IsTannakian k _ C _ _ _ _ (reverseBraiding C) := by
    obtain ⟨_, _, _, e, _, _⟩ := id h
    rwa [@SymmetricCategory.reverseBraiding_eq C _ _ (.ofFaithful e.functor)]
  exact ⟨key (reverseBraiding C), key _⟩

/-- The point particles are Tannakian exactly if the endomorphisms of the unit are with the
interchange `f ≫ g ≅ g ≫ f` of `f` and `g` as braiding, whose direction does not matter here. -/
theorem hasTannakianPointParticles_iff {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {MB : MonoidalBicategory B}
    (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit) :
    HasTannakianPointParticles k MB ↔
      @IsTannakian k _ (EndMonoidal MB.tensorUnit.unit) _
        (inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit)))
        (inferInstanceAs (Linear k (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))) _
        (UnitBraiding.endSwapBraided MB.tensorUnit θ) := by
  let _ := UnitBraiding.endSwapBraided MB.tensorUnit θ
  refine Iff.trans ?_ (isTannakian_reverseBraiding_iff k (EndMonoidal MB.tensorUnit.unit))
  rw [reverseBraiding_endSwapBraided MB θ]
  rfl

end AdditionalLemmas.EndUnit
