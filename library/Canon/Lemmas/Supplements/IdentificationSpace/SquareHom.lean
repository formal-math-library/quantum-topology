import Canon.Lemmas.Supplements.IdentificationSpace.LiftHom
import Canon.Lemmas.Supplements.IdentificationSpace.SquareFunctor

/-!
# Squares of equivalences in identified multifusion 2-categories

A compatible monoidal equivalence to the squares of equivalences of an identified multifusion
2-category is given by its four sides and its image under any compatible monoidal equivalence.

## Main results

* `Supplements.IdentificationSpace.existsUnique_square`
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory HigherFusion TensorCat

namespace Supplements.IdentificationSpace

open FurtherNotions.PathGray

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F]
  [Linear k F] [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {Y Z Z' : StrictIdentified.{w, u} (k := k) π}

/-- Squares of equivalences lift uniquely along compatible monoidal equivalences, with given
sides. -/
theorem existsUnique_square (f : Z ⟶ Z') (x : Y ⟶ pathObject (pathObject Z'))
    (a b c d : Y ⟶ pathObject Z) (hac : a ≫ pathObjectSource Z = c ≫ pathObjectSource Z)
    (had : a ≫ pathObjectTarget Z = d ≫ pathObjectSource Z)
    (hbc : b ≫ pathObjectSource Z = c ≫ pathObjectTarget Z)
    (hbd : b ≫ pathObjectTarget Z = d ≫ pathObjectTarget Z)
    (ha : a ≫ pathObjectMap f = x ≫ pathObjectSource _)
    (hb : b ≫ pathObjectMap f = x ≫ pathObjectTarget _)
    (hc : c ≫ pathObjectMap f = x ≫ pathObjectMap (pathObjectSource _))
    (hd : d ≫ pathObjectMap f = x ≫ pathObjectMap (pathObjectTarget _)) :
    ∃! y : Y ⟶ pathObject (pathObject Z), y ≫ pathObjectSource _ = a ∧
      y ≫ pathObjectTarget _ = b ∧ y ≫ pathObjectMap (pathObjectSource _) = c ∧
      y ≫ pathObjectMap (pathObjectTarget _) = d ∧
      y ≫ pathObjectMap (pathObjectMap f) = x := by
  have hf := fun i j => (isEquivalence_fn f i j).1
  have e {Z : StrictIdentified.{w, u} (k := k) π} {g g' : Y ⟶ Z} (h : g = g') :
      g.toHom.functor = g'.toHom.functor := by rw [h]
  obtain ⟨V, h₁, h₂, h₃, h₄, h₅⟩ := exists_square_functor hf (e hac) (e had) (e hbc) (e hbd) (e ha)
    (e hb) (e hc) (e hd)
  obtain ⟨y, rfl, hy⟩ := exists_lift_hom (pathObjectSource (pathObject Z)) a V h₁.symm
  have hyc : y ≫ pathObjectMap (pathObjectSource Z) = c := hom_ext (pathObjectSource Z) h₃ (by
    rw [Category.assoc, pathObjectMap_source, ← Category.assoc, hy, hac])
  refine ⟨y, ⟨hy, hom_ext (pathObjectSource Z) h₂ ?_, hyc, hom_ext (pathObjectSource Z) h₄ ?_,
    hom_ext (pathObjectSource _) h₅ ?_⟩, fun y' ⟨h₁', h₂', h₃', h₄', h₅'⟩ => ?_⟩
  · rw [Category.assoc, ← pathObjectMap_target, ← Category.assoc, hyc, hbc]
  · rw [Category.assoc, pathObjectMap_source, ← Category.assoc, hy, had]
  · rw [Category.assoc, pathObjectMap_source, ← Category.assoc, hy, ha]
  · exact hom_ext (pathObjectSource _) (square_functor_ext hf (e (h₁'.trans hy.symm))
      ((e h₂').trans h₂.symm) ((e h₃').trans h₃.symm) ((e h₄').trans h₄.symm)
        ((e h₅').trans h₅.symm)) (h₁'.trans hy.symm)

end Supplements.IdentificationSpace
