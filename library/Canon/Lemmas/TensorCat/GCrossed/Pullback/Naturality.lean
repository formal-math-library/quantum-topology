/-
The crossed braiding pulled back along a monoidal equivalence is natural.
-/
import Canon.Lemmas.TensorCat.GCrossed.Pullback.Defs

/-!
# Pulling back along a monoidal equivalence: naturality of the crossed braiding

Let `e : C₀ ≌ D` be a monoidal equivalence and `S` a braided `G`-crossed structure on `D`.  The
crossed braiding of `S` pulled back to `C₀`
(`TensorCat.BraidedGCrossed.pullbackBraiding`) is natural in both arguments.  Both statements
are checked after applying the faithful functor `e.functor`: the image of the pulled back
braiding is the braiding of the images between the comparison maps of `e.functor` and the
counit of `e`, which are natural, and the braiding of `S` is natural.

## Main results

* `TensorCat.BraidedGCrossed.pullbackBraiding_naturality_left`: naturality in the first
  argument.
* `TensorCat.BraidedGCrossed.pullbackBraiding_naturality_right`: naturality in the second
  argument.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v₀ u₀ v u

namespace TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C₀ : Type u₀} [Category.{v₀} C₀] [MonoidalCategory C₀]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (e : C₀ ≌ D) [e.functor.Monoidal] (S : BraidedGCrossed k G D)

/-- The pulled back crossed braiding is natural in its first argument. -/
theorem BraidedGCrossed.pullbackBraiding_naturality_left (g : G) {X X' : C₀}
    (hX : S.grading.component g (e.functor.obj X))
    (hX' : S.grading.component g (e.functor.obj X')) (f : X ⟶ X') (Y : C₀) :
    f ▷ Y ≫ (BraidedGCrossed.pullbackBraiding e S g X' hX' Y).hom =
      (BraidedGCrossed.pullbackBraiding e S g X hX Y).hom ≫
        (e.functor ⋙ S.action.F g ⋙ e.inverse).obj Y ◁ f := by
  apply e.functor.map_injective
  rw [Functor.map_comp, Functor.map_comp, BraidedGCrossed.map_pullbackBraiding_hom,
    BraidedGCrossed.map_pullbackBraiding_hom, ← δ_natural_left_assoc,
    reassoc_of% S.braiding_naturality_left g hX hX' (e.functor.map f) (e.functor.obj Y),
    whisker_exchange_assoc]
  simp only [Category.assoc]
  rw [← μ_natural_right]
  rfl

/-- The pulled back crossed braiding is natural in its second argument. -/
theorem BraidedGCrossed.pullbackBraiding_naturality_right (g : G) (X : C₀)
    (hX : S.grading.component g (e.functor.obj X)) {Y Y' : C₀} (f : Y ⟶ Y') :
    X ◁ f ≫ (BraidedGCrossed.pullbackBraiding e S g X hX Y').hom =
      (BraidedGCrossed.pullbackBraiding e S g X hX Y).hom ≫
        (e.functor ⋙ S.action.F g ⋙ e.inverse).map f ▷ X := by
  apply e.functor.map_injective
  rw [Functor.map_comp, Functor.map_comp, BraidedGCrossed.map_pullbackBraiding_hom,
    BraidedGCrossed.map_pullbackBraiding_hom, ← δ_natural_right_assoc,
    reassoc_of% S.braiding_naturality_right g (e.functor.obj X) hX (e.functor.map f),
    ← comp_whiskerRight_assoc, ← e.counitInv_naturality, comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [← μ_natural_left]
  rfl

end TensorCat
