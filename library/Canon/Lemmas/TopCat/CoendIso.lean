import Canon.Lemmas.TopCat.CoendTopology
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# Recognising a coend of topological spaces

For a small category `J` and a functor `F : Jᵒᵖ ⥤ J ⥤ TopCat`, a space `Z` which receives
compatible maps from the spaces `F(j, j)` and has a map to one of them which is a section up to
the identifications of the coend is the coend of `F`.  A coend of compactly generated spaces is
compactly generated.

## Main results

* `TopCat.Coend.exists_iso`: the recognition criterion.
* `TopCat.Coend.compactlyGeneratedSpace`: a coend of compactly generated spaces is compactly
  generated.
-/

universe u

open CategoryTheory Limits Opposite

namespace TopCat.Coend

variable {J : Type} [SmallCategory J]

/-- Recognition of a coend of spaces.  Let `b j : F(j, j) → Z` be continuous maps compatible with
the identifications of the coend, and `a : Z → F(j₀, j₀)` a continuous map with `b j₀ ∘ a = id`,
such that every point `y` of every `F(j, j)` has the same class in the coend as `a (b j y)`.
Then the map from the coend to `Z` induced by the maps `b j` is an isomorphism, with inverse the
class of `a`. -/
theorem exists_iso (F : Jᵒᵖ ⥤ J ⥤ TopCat.{u}) (Z : TopCat.{u}) (j₀ : J)
    (a : Z ⟶ (F.obj (op j₀)).obj j₀) (b : ∀ j, (F.obj (op j)).obj j ⟶ Z)
    (hb : ∀ ⦃i j : J⦄ (g : i ⟶ j), (F.map g.op).app i ≫ b i = (F.obj (op j)).map g ≫ b j)
    (hab : a ≫ b j₀ = 𝟙 Z)
    (hba : ∀ (j : J) (y : (F.obj (op j)).obj j), coend.ι F j₀ (a (b j y)) = coend.ι F j y) :
    ∃ e : coend F ≅ Z, (∀ j, coend.ι F j ≫ e.hom = b j) ∧ e.inv = a ≫ coend.ι F j₀ :=
  ⟨{ hom := coend.desc b hb
     inv := a ≫ coend.ι F j₀
     hom_inv_id := coend.hom_ext fun j => by
       rw [coend.ι_desc_assoc, Category.comp_id]
       ext y
       exact hba j y
     inv_hom_id := by rw [Category.assoc, coend.ι_desc, hab] },
    fun j => coend.ι_desc b hb j, rfl⟩

/-- A coend of compactly generated spaces is compactly generated: a map out of the coend is
continuous as soon as its composites with the maps from compact Hausdorff spaces are. -/
theorem compactlyGeneratedSpace (F : Jᵒᵖ ⥤ J ⥤ TopCat.{u})
    (h : ∀ j : J, CompactlyGeneratedSpace ((F.obj (op j)).obj j)) :
    CompactlyGeneratedSpace (coend F : TopCat.{u}) := by
  refine compactlyGeneratedSpace_of_continuous_maps fun {Y} _ f hf => ?_
  refine (continuous_iff F f).2 fun j => ?_
  exact continuous_from_compactlyGeneratedSpace _ fun K _ _ _ g hg =>
    hf K _ ((ContinuousMap.continuous _).comp hg)

end TopCat.Coend
