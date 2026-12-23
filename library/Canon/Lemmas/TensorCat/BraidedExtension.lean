/-
Extension of braided functors along an equivalence.
-/
import Canon.Lemmas.TensorCat.Functor

/-!
# Extension along a braided equivalence

A braided functor on the source of a braided equivalence is, up to a monoidal isomorphism, the
restriction of a braided functor on its target.

## Main results

* `TensorCat.exists_iso_comp_braided`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory

namespace TensorCat

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [BraidedCategory C]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]

/-- Every braided functor `G` on the source of a braided equivalence `P` is isomorphic to the
composite of `P` with a braided functor. -/
theorem exists_iso_comp_braided (P : B ⥤ C) [P.IsEquivalence] [P.Braided] (G : B ⥤ E) [G.Braided] :
    ∃ (F : C ⥤ E) (_ : F.Braided) (i : G ≅ P ⋙ F), NatTrans.IsMonoidal i.hom := by
  let e := P.asEquivalence
  let : e.functor.Braided := ‹P.Braided›
  let := inverseBraided e
  have := isMonoidal_inverseMonoidal e
  have : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  exact ⟨e.inverse ⋙ G, inferInstance, G.leftUnitor.symm ≪≫ Functor.isoWhiskerRight e.unitIso G ≪≫
    Functor.associator _ _ _, inferInstanceAs (NatTrans.IsMonoidal
      (G.leftUnitor.inv ≫ Functor.whiskerRight e.unitIso.hom G ≫ (Functor.associator _ _ _).hom))⟩

end TensorCat
